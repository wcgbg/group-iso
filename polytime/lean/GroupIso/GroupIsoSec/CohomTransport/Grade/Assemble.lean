import GroupIso.GroupIsoSec.CohomTransport.Grade.Alg

/-!
# The grade instance: validity, transporter and trivial coefficients

`group:reduction-to-trivial-coefficients`. For an instance `J = mkJ I es …` built from `I` (`Grade/Transfer.lean`), with a
coordinate map `π` on `B_i` and listed data decoding correctly (`GradeSem`, `GradeCh`):

* `mkJ_valid`: `J` is a valid instance of `group:cohomology-problem`;
* `mkJ_spec`: every complete answer of `J` describes `{h ∈ ⟨hs⟩ : a h ∈ T_{i-1}}`;
* `mkJ_trivialCoeff`: `Q` acts trivially on the coefficients `D_i = B_i / B_{i-1}` of `J`
  (`group:reduction-to-trivial-coefficients`: the grades are trivial as `S`-modules).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

section Assemble

variable {I : CohomTransInst} (hI : I.Valid) {es : List EData} {dims : List ℕ}
  {rhoQ alphaΓ : List (List FMat)} {shape : TensorShape} {PB NB : List FVec}
  {N P c : List (List FVec)} {x y : List FVec} {i : ℕ}

set_option quotPrecheck false in
local notation "J" => mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y

/-- The semantic hypotheses on the coefficient data of the grade instance, for the action data
`ρ, α, β` of `I`: the coordinate map `π` on `B_i`, the action data `ρJ, αJ` of `J`, and the
spans of the listed numerator and denominator. -/
structure GradeSem (I : CohomTransInst) (hI : I.Valid) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
    (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ) (es : List EData) (dims : List ℕ)
    (rhoQ alphaΓ : List (List FMat)) (shape : TensorShape) (PB NB : List FVec)
    (N P c : List (List FVec)) (x y : List FVec) (i : ℕ)
    (π : I.Vec →ₗ[ZMod I.base.p] (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec)
    (ρJ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k))
        (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p)))
    (αJ : (k : ℕ) → (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ →*
      Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k))
        (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p))
    (hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ) : Prop where
  hπN : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).NBsp = (NBi I hQ ρ i).map π
  hπP : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).PBsp = (NBi I hQ ρ (i - 1)).map π
  hπker : ∀ v ∈ NBi I hQ ρ i, π v ∈ (NBi I hQ ρ (i - 1)).map π → v ∈ NBi I hQ ρ (i - 1)
  hρJ : ∀ q, ∀ v ∈ NBi I hQ ρ i,
    π (I.LQ hQ ρ q *ᵥ v) = (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).LQ hQ ρJ q *ᵥ π v
  hαJ : ∀ (g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ), ∀ v ∈ NBi I hQ ρ i,
    π (I.LΓ α (Subgroup.inclusion hle g) *ᵥ v) =
      (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).LΓ αJ g *ᵥ π v
  hN : Submodule.span (ZMod I.base.p)
      {f | ∃ g ∈ N, (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ g = f} =
    (Zi I hQ ρ i ⊓ I.Nsp hQ ρ).map (πC π)
  hP : Submodule.span (ZMod I.base.p)
      {f | ∃ g ∈ P, (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ g = f} =
    (Zi I hQ ρ i ⊓ I.Psp hQ ρ).map (πC π)
  hJA : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).ActionsOK hQ ρJ αJ (βJ β hle)

/-- The hypotheses on the listed translations and points of the grade instance, for a lift `ĉ`
of the translations of `I` and an element `a` of the transporter modulo `W_i` whose coset is the
group of `J`. -/
structure GradeCh (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
    (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ) (es : List EData) (dims : List ℕ)
    (rhoQ alphaΓ : List (List FMat)) (shape : TensorShape) (PB NB : List FVec)
    (N P c : List (List FVec)) (x y : List FVec) (i : ℕ)
    (π : I.Vec →ₗ[ZMod I.base.p] (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec)
    (hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ)
    (ch : I.base.Γ → I.Cochain hQ) (a : I.base.Γ) : Prop where
  hc : ∀ (r : ℕ) (hr : r < es.length), ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ,
    (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ (c.getD r []) = πC π z ∧
      ∀ g : I.base.Γ, PermRep I.base.m es[r].1 g.1 →
        z - (I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.x) ∈ I.Psp hQ ρ
  hx : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ x = 0
  hy : ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ,
    (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ y = πC π z ∧
      z - (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹ - I.decCochain hQ I.x) ∈ I.Psp hQ ρ
  ha : a.1 ∈ TransLevel I hQ ρ α β ch i
  hcos : ∀ g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ,
    (a * Subgroup.inclusion hle g).1 ∈ TransLevel I hQ ρ α β ch i

variable {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}
  {π : I.Vec →ₗ[ZMod I.base.p] (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec}
  {ρJ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k))
      (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p))}
  {αJ : (k : ℕ) → (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ →*
    Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k))
      (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p)}
  {hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ}

include hI in
/-- **The transporter of the grade instance.** -/
theorem mkJ_spec (hi : 0 < i) (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) {a : I.base.Γ}
    (hS : GradeSem I hI hQ ρ α β es dims rhoQ alphaΓ shape PB NB N P c x y i π ρJ αJ hle)
    (hG : GradeCh I hQ ρ α β es dims rhoQ alphaΓ shape PB NB N P c x y i π hle ch a)
    (out : TransOut) (hout : (J).Spec out) :
    TransOutSpec (J).base.Γ {σ | a.1 * σ ∈ TransLevel I hQ ρ α β ch (i - 1)} out := by
  have hz := exists_z hI hA hle hch hG.ha hG.hcos
  have hcoc := chJ_cocycleOK hI hA π hS.hπN hS.hπP hS.hρJ hle hS.hαJ hS.hN hS.hP hch hz hG.hc
  have h := hout hQ ρJ αJ (βJ β hle) hS.hJA _ hcoc
  refine (transOutSpec_congr (fun σ hσ => ?_) out).1 h
  exact trans_J_iff hI hA hi π hS.hπN hS.hπP hS.hπker hS.hρJ hle hS.hP hch hz hG.hx hG.hy σ hσ

omit hI in
theorem NBi_pred_succ (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (hi : 0 < i) :
    NBi I hQ ρ (i - 1) ≤ NBi I hQ ρ i := by
  have e : i = i - 1 + 1 := by omega
  intro v hv
  rw [e]
  exact NBi_mono hI hA (i - 1) hv

omit hI in
theorem mem_NBi_succ {v : I.Vec} (hi : 0 < i) (hv : v ∈ NBi I hQ ρ i) (q : TableGroup I.base.Q) :
    I.LQ hQ ρ q *ᵥ v - v ∈ NBi I hQ ρ (i - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  exact hv.2 q

/-- The action data of the grade instance are those of `GradeSem`. -/
theorem actionsOK_J_unique (hI : I.Valid) {ρ' : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((J).d k)) (Fin ((J).d k)) (ZMod I.base.p))}
    {α' : (k : ℕ) → (J).base.Γ →* Matrix (Fin ((J).d k)) (Fin ((J).d k)) (ZMod I.base.p)}
    {β' : (J).base.Γ →* TableAut hQ} (h' : (J).ActionsOK hQ ρ' α' β')
    (h : (J).ActionsOK hQ ρJ αJ (βJ β hle)) : ρ' = ρJ ∧ α' = αJ ∧ β' = βJ β hle :=
  actionsOK_unique (I := J) hI.base.gens h' h

include hI in
/-- **The coefficients of the grade instance are trivial** (`group:reduction-to-trivial-coefficients`). -/
theorem mkJ_trivialCoeff (hi : 0 < i)
    (hsem : ∀ ρ α β, I.ActionsOK hI.base.table ρ α β → ∃ π ρJ αJ hle,
      GradeSem I hI hI.base.table ρ α β es dims rhoQ alphaΓ shape PB NB N P c x y i π ρJ αJ hle) :
    (J).TrivialCoeff := by
  intro hQ' ρ' α' β' hA' q v hv
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
  obtain ⟨π₀, ρJ₀, αJ₀, hle₀, hS⟩ := hsem ρ₀ α₀ β₀ hA₀
  obtain ⟨rfl, -, -⟩ := actionsOK_J_unique hI hA' hS.hJA
  rw [hS.hπN] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← hS.hρJ q w hw, ← map_sub, hS.hπP]
  exact Submodule.mem_map_of_mem (mem_NBi_succ hi hw q)

include hI in
/-- **The grade instance is valid.** -/
theorem mkJ_valid (hi : 0 < i) (hes : DataOK I es) (hclen : c.length = es.length)
    (hfac : ∀ c' ∈ shape, ∀ f ∈ c', f.idx < dims.length ∧ f.twist = 0)
    (hdeg : I.j = 1 → shape.degree ≤ 2)
    (hsingle : I.j = 2 → shape = [[⟨0, false, 0⟩]] ∧ dims.length = 1 ∧ PB = [] ∧ (J).NBsp = ⊤)
    (hwf : ∀ v ∈ PB ++ NB, WellFormedVec I.base.p 1 (J).D v)
    (hcwf : ∀ f ∈ N ++ P ++ c ++ [x, y], f.length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ f, WellFormedVec I.base.p 1 (J).D v)
    (hbud : I.base.p ^ dims.sum ≤ I.budget)
    (hsem : ∀ ρ α β, I.ActionsOK hI.base.table ρ α β → ∃ π ρJ αJ hle,
      GradeSem I hI hI.base.table ρ α β es dims rhoQ alphaΓ shape PB NB N P c x y i π ρJ αJ hle ∧
      ∀ ch, I.CocycleOK hI.base.table ρ α β ch → ∃ a,
        GradeCh I hI.base.table ρ α β es dims rhoQ alphaΓ shape PB NB N P c x y i π hle ch a) :
    (J).Valid := by
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
  obtain ⟨π, ρJ, αJ, hle, hS, hCh⟩ := hsem ρ₀ α₀ β₀ hA₀
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
  obtain ⟨a, hG⟩ := hCh ch₀ hch₀
  have hbase : (J).base.Valid := (restrictInst_valid hI hes).base
  obtain ⟨-, hPN, hNinv, hPinv, -⟩ := hI.subquotient ρ₀ α₀ β₀ hA₀
  have hNsp := Nsp_J hI π hS.hπN hS.hπP hS.hρJ hS.hN
  have hPsp := Psp_J hI π hS.hπN hS.hπP hS.hρJ hS.hP
  refine
    { base := hbase
      degree_mem := hI.degree_mem
      factors := hfac
      degree := hdeg
      single := hsingle
      actions := ⟨ρJ, αJ, βJ β₀ hle, hS.hJA⟩
      wf := hwf
      cochains_wf := hcwf
      coeff := ⟨?_, fun ρ' α' β' hA' => ?_⟩
      subquotient := fun ρ' α' β' hA' => ?_
      budget := hbud }
  · rw [hS.hπN, hS.hπP]
    exact Submodule.map_mono (NBi_pred_succ hI hA₀ hi)
  · obtain ⟨e1, e2, e3⟩ := actionsOK_J_unique hI hA' hS.hJA
    subst ρ' α' β'
    refine ⟨fun q => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩⟩
    · rw [hS.hπN]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, ← hS.hρJ q w hw]
      exact Submodule.mem_map_of_mem (LQ_NBi hI hA₀ i q hw)
    · rw [hS.hπP]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, ← hS.hρJ q w (NBi_pred_succ hI hA₀ hi hw)]
      exact Submodule.mem_map_of_mem (LQ_NBi hI hA₀ (i - 1) q hw)
    · rw [hS.hπN]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, ← hS.hαJ g w hw]
      exact Submodule.mem_map_of_mem (NBi_LΓ hI hA₀ _ i hw)
    · rw [hS.hπP]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, ← hS.hαJ g w (NBi_pred_succ hI hA₀ hi hw)]
      exact Submodule.mem_map_of_mem (NBi_LΓ hI hA₀ _ (i - 1) hw)
  · obtain ⟨e1, e2, e3⟩ := actionsOK_J_unique hI hA' hS.hJA
    subst ρ' α' β'
    have hcoc : ∀ z ∈ Zi I hI.base.table ρ₀ i, (J).IsCocycle hI.base.table ρJ (πC π z) :=
      fun z hz => isCocycle_J hI hA₀ π hS.hπN hS.hπP hS.hρJ hz
    obtain ⟨zy, hzy, hydec, -⟩ := hG.hy
    have hTN : I.Trivial hI.base.table ρ₀ ≤ I.Nsp hI.base.table ρ₀ := trivial_le_Nsp
    have hTP : I.Trivial hI.base.table ρ₀ ≤ I.Psp hI.base.table ρ₀ := trivial_le_Psp
    refine ⟨fun f hf => ?_, ?_, fun g f hf => ?_, fun g f hf => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with ((hfN | hfP) | hfc) | hfx | hfy
      · have hmem : (J).decCochain hI.base.table f ∈
            (Zi I hI.base.table ρ₀ i ⊓ I.Nsp hI.base.table ρ₀).map (πC π) := by
          rw [← hS.hN]
          exact Submodule.subset_span ⟨f, hfN, rfl⟩
        obtain ⟨z, hz, he⟩ := hmem
        rw [← he]
        exact hcoc z hz.1
      · have hmem : (J).decCochain hI.base.table f ∈
            (Zi I hI.base.table ρ₀ i ⊓ I.Psp hI.base.table ρ₀).map (πC π) := by
          rw [← hS.hP]
          exact Submodule.subset_span ⟨f, hfP, rfl⟩
        obtain ⟨z, hz, he⟩ := hmem
        rw [← he]
        exact hcoc z hz.1
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hfc
        obtain ⟨z, hz, hdec, -⟩ := hG.hc r (hclen ▸ hr)
        rw [← List.getD_eq_getElem _ [] hr, hdec]
        exact hcoc z hz.1
      · subst hfx
        rw [hG.hx]
        exact isCocycle_zero
      · subst hfy
        rw [hydec]
        exact hcoc zy hzy.1
    · rw [hNsp, hPsp]
      exact Submodule.map_mono (sup_le_sup_right (inf_le_inf_left _ hPN) _)
    · rw [hNsp] at hf ⊢
      exact act_map_mem hI hA₀ hi π hle hS.hαJ hTN hNinv g hf
    · rw [hPsp] at hf ⊢
      exact act_map_mem hI hA₀ hi π hle hS.hαJ hTP hPinv g hf
    · exact ⟨_, chJ_cocycleOK hI hA₀ π hS.hπN hS.hπP hS.hρJ hle hS.hαJ hS.hN hS.hP hch₀
        (exists_z hI hA₀ hle hch₀ hG.ha hG.hcos) hG.hc⟩
    · rw [hG.hx]
      exact zero_mem _
    · rw [hydec, hNsp]
      exact Submodule.mem_map_of_mem (Submodule.mem_sup_left hzy)

end Assemble

end GroupIso.GroupIsoSec.CohomAlg3
