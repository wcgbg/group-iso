import GroupIso.GroupIsoSec.CohomTransport.Restrict.Main

/-!
# Moving the target along a coset

`group:restriction-sylow-subgroup` ("In the coset `tK`, the equation is `ψ_k(x) = ψ_{t⁻¹}(y)` for `k ∈ K`") and
`transport:fiber`: the coset pieces of a transporter are transporters of the
restricted action with a moved target.

* `psiC`: the affine action `ψ_g(f) = g f + ĉ_g` on listed cochains, from the action data of `g`;
  `decCochain_psiC` identifies it modulo `P`.
* `withY J y'`: the instance `J` with the target replaced by `y'`.
* `restrict_withY_spec`: for the restriction to `K = ⟨es⟩` and a target `y' ≡ ψ_{t⁻¹}(y)` modulo
  `P`, the new instance is valid and its complete answers describe `{k ∈ K : t k ∈ Trans_Γ(x, y)}`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

/-- The affine action `ψ_g(f) = g f + ĉ_g` on a listed cochain, from the action data `e` of `g`. -/
def psiC (par : EPar) (e : EData) (f : List FVec) : List FVec :=
  cochAddP par.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2
    (actC par.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2 par.2.2.2.2.1
      par.2.2.2.2.2.1 e.2.1 e.2.2.1 e.2.2.2.1 f) e.2.2.2.2

/-- The instance `J` with the target replaced by `y'`. -/
def withY (J : CohomTransInst) (y' : List FVec) : CohomTransInst := { J with y := y' }

theorem psiC_polyTime : ComputableInPolyTime (fun x : EPar × EData × List FVec => psiC x.1 x.2.1 x.2.2)
    (encPair encEPar (encPair encEData (encList encFVec))) (encList encFVec) := by
  unfold psiC
  polytime

theorem withY_polyTime : ComputableInPolyTime (fun x : CohomTransInst × List FVec => withY x.1 x.2)
    (encPair CohomTransInst.enc (encList encFVec)) CohomTransInst.enc := by
  have h : ComputableInPolyTime (fun x : CohomTransInst.Tuple × List FVec =>
      ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2.2.2.2.2.1, x.2,
        x.1.2.2.2.2.2.2.2.2.2.2.2.2.2) : CohomTransInst.Tuple))
      (encPair encCohomT (encList encFVec)) encCohomT := by polytime
  have h' := cohomOfTuple_polyTime.comp (h.comp
    (g := fun x : CohomTransInst × List FVec => (CohomTransInst.equivTuple x.1, x.2))
    ((cohomTuple_polyTime.comp (fst _ _)).prod (snd _ _)))
  convert h' using 1
  funext x
  rcases x with ⟨⟨⟨⟩, j, dims, rhoQ, alphaΓ, shape, PB, NB, N, P, c, x, y, budget⟩, y'⟩
  simp [withY, CohomTransInst.equivTuple, Function.comp_def]

section Spec

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
include hI

/-- The listed affine action decodes to `ψ_g(f) = g f + ĉ_g`, modulo `P`. -/
theorem decCochain_psiC {e : EData} {g : I.base.Γ} (he : ERel I hQ ρ α β ch e g) (f : List FVec) :
    I.decCochain hQ (psiC (parOf I) e f) - (I.act hQ α β g (I.decCochain hQ f) + ch g) ∈
      I.Psp hQ ρ := by
  rw [parOf_eq hI]
  show I.decCochain hQ (cochAddP I.base.p I.D (I.base.Q.length ^ I.j)
    (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
      e.2.1 e.2.2.1 e.2.2.2.1 f) e.2.2.2.2) - _ ∈ _
  rw [decCochain_cochAddP hI, decCochain_actC hI he.2.1 he.2.2.1]
  have h := he.2.2.2.2.2
  convert h using 1
  abel

theorem psiC_wf {e : EData} (f : List FVec) :
    (psiC (parOf I) e f).length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ psiC (parOf I) e f, WellFormedVec I.base.p 1 I.D v := by
  rw [parOf_eq hI]
  exact wf_cochAddP hI _ _

theorem psiC_isCocycle (hA : I.ActionsOK hQ ρ α β) {e : EData} {g : I.base.Γ}
    (he : ERel I hQ ρ α β ch e g) {f : List FVec} (hf : I.IsCocycle hQ ρ (I.decCochain hQ f)) :
    I.IsCocycle hQ ρ (I.decCochain hQ (psiC (parOf I) e f)) := by
  rw [parOf_eq hI]
  show I.IsCocycle hQ ρ (I.decCochain hQ (cochAddP I.base.p I.D (I.base.Q.length ^ I.j)
    (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
      e.2.1 e.2.2.1 e.2.2.2.1 f) e.2.2.2.2))
  rw [decCochain_cochAddP hI, decCochain_actC hI he.2.1 he.2.2.1]
  exact isCocycle_add (isCocycle_act hI hA g hf) he.2.2.2.2.1

/-- **The coset equation** (`group:restriction-sylow-subgroup`): for `y' ≡ ψ_{t⁻¹}(y)` modulo `P`,
`ψ_k(x) ≡ y'` exactly when `ψ_{t k}(x) ≡ y`. -/
theorem coset_equation (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch)
    {t : I.base.Γ} {y' : I.Cochain hQ}
    (hy' : y' - (I.act hQ α β t⁻¹ (I.decCochain hQ I.y) + ch t⁻¹) ∈ I.Psp hQ ρ) (k : I.base.Γ) :
    I.act hQ α β k (I.decCochain hQ I.x) + ch k - y' ∈ I.Psp hQ ρ ↔
      I.act hQ α β (t * k) (I.decCochain hQ I.x) + ch (t * k) - I.decCochain hQ I.y ∈
        I.Psp hQ ρ := by
  set P := I.Psp hQ ρ
  set X := I.decCochain hQ I.x
  set Y := I.decCochain hQ I.y
  set u := I.act hQ α β k X + ch k
  -- `ψ_t u ≡ ψ_{tk} x` and `ψ_t y' ≡ y`
  have h1 : I.act hQ α β t u + ch t - (I.act hQ α β (t * k) X + ch (t * k)) ∈ P := by
    have := neg_mem (hch.2.1 t k)
    convert this using 1
    simp only [u, act_add, act_mul hI]
    abel
  have h2 : I.act hQ α β t y' + ch t - Y ∈ P := by
    have hy1 := act_mem_Psp hI hA t hy'
    have hc := ch_inv_mem hI hch t⁻¹
    rw [inv_inv] at hc
    have hc1 := hch.2.1 t t⁻¹
    rw [mul_inv_cancel] at hc1
    have h0 := ch_one_mem hI hch
    rw [act_sub, act_add, ← act_mul hI, mul_inv_cancel, act_one hI] at hy1
    have e : I.act hQ α β t y' + ch t - Y =
        (I.act hQ α β t y' - (Y + I.act hQ α β t (ch t⁻¹))) + ch 1 -
          (ch 1 - (ch t + I.act hQ α β t (ch t⁻¹))) := by abel
    rw [e]
    exact sub_mem (add_mem hy1 h0) hc1
  have hdiff : I.act hQ α β t (u - y') -
      ((I.act hQ α β (t * k) X + ch (t * k)) - Y) ∈ P := by
    rw [act_sub]
    have e : I.act hQ α β t u - I.act hQ α β t y' - (I.act hQ α β (t * k) X + ch (t * k) - Y) =
        (I.act hQ α β t u + ch t - (I.act hQ α β (t * k) X + ch (t * k))) -
          (I.act hQ α β t y' + ch t - Y) := by abel
    rw [e]
    exact sub_mem h1 h2
  constructor
  · intro h
    have := sub_mem (act_mem_Psp hI hA t h) hdiff
    simpa using this
  · intro h
    have h3 := add_mem hdiff h
    simp only [sub_add_cancel] at h3
    have h4 := act_mem_Psp hI hA t⁻¹ h3
    rwa [← act_mul hI, inv_mul_cancel, act_one hI] at h4

end Spec

theorem mem_cochains {J : CohomTransInst} {f : List FVec} (hf : (f ∈ J.N ∨ f ∈ J.P) ∨ f ∈ J.c) :
    f ∈ J.N ++ J.P ++ J.c ++ [J.x, J.y] := by
  rcases hf with (h | h) | h <;> simp [h]

/-- **Validity with a new target.** Replacing the target of a valid instance by a well-formed
cocycle in the numerator keeps the instance valid. -/
theorem withY_valid {J : CohomTransInst} (hJ : J.Valid) {y' : List FVec}
    (hwf : y'.length = J.base.Q.length ^ J.j ∧ ∀ v ∈ y', WellFormedVec J.base.p 1 J.D v)
    (hy : ∀ ρ α β, J.ActionsOK hJ.base.table ρ α β →
      J.IsCocycle hJ.base.table ρ (J.decCochain hJ.base.table y') ∧
        J.decCochain hJ.base.table y' ∈ J.Nsp hJ.base.table ρ) :
    (withY J y').Valid := by
  refine
    { base := hJ.base
      degree_mem := hJ.degree_mem
      factors := hJ.factors
      degree := hJ.degree
      single := hJ.single
      actions := hJ.actions
      wf := hJ.wf
      cochains_wf := ?_
      coeff := hJ.coeff
      subquotient := ?_
      budget := hJ.budget }
  · intro f hf
    simp only [withY, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hJ.cochains_wf f (mem_cochains hf)
    · exact hJ.cochains_wf _ (by simp)
    · exact hwf
  · intro ρ α β hA
    obtain ⟨hcoc, hPN, hN, hP, hch, hx, -⟩ := hJ.subquotient ρ α β hA
    refine ⟨fun f hf => ?_, hPN, hN, hP, hch, hx, (hy ρ α β hA).2⟩
    simp only [withY, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hcoc f (mem_cochains hf)
    · exact hcoc _ (by simp)
    · exact (hy ρ α β hA).1

section Restrict

variable {I : CohomTransInst} (hI : I.Valid) {es : List EData}
include hI

/-- **A coset piece** (`group:restriction-sylow-subgroup`). For data `es` of elements of `Γ`, an element
`t ∈ Γ`, and a target `y'` with `y' ≡ ψ_{t⁻¹}(y)` modulo `P` (a well-formed cocycle), the
instance restricted to `K = ⟨es⟩` with target `y'` is valid, and each of its complete answers
describes `{k ∈ K : t k ∈ Trans_Γ(x, y)}`. -/
theorem restrict_withY_spec (hes : DataOK I es) {t : Equiv.Perm (Fin I.base.m)} (ht : t ∈ I.base.Γ)
    {y' : List FVec}
    (hwf : y'.length = I.base.Q.length ^ I.j ∧ ∀ v ∈ y', WellFormedVec I.base.p 1 I.D v)
    (hcoc : ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β →
      I.IsCocycle hQ ρ (I.decCochain hQ y'))
    (hy' : ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch →
      I.decCochain hQ y' - (I.act hQ α β (⟨t, ht⟩ : I.base.Γ)⁻¹ (I.decCochain hQ I.y) +
        ch (⟨t, ht⟩ : I.base.Γ)⁻¹) ∈ I.Psp hQ ρ) :
    (withY (restrictInst I es) y').Valid ∧ (withY (restrictInst I es) y').j = I.j ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch →
        (restrictInst I es).base.Γ ≤ I.base.Γ ∧
          ∀ out, (withY (restrictInst I es) y').Spec out →
            TransOutSpec (restrictInst I es).base.Γ
              {k : Equiv.Perm (Fin I.base.m) | t * k ∈ I.Trans hQ ρ α β ch} out := by
  have hJ := restrictInst_valid hI hes
  refine ⟨withY_valid hJ hwf fun ρ₁ α₁ β₁ h₁ => ?_, rfl, fun hQ ρ α β hA ch hch => ?_⟩
  · obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
    obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
    obtain ⟨gs, hgs⟩ := hes hI.base.table ρ₀ α₀ β₀ hA₀ ch₀ hch₀
    have hA' := restrict_actionsOK hA₀ hgs
    obtain ⟨e1, -, -⟩ := actionsOK_unique (I := restrictInst I es) hI.base.gens h₁ hA'
    rw [e1]
    refine ⟨hcoc _ _ _ _ hA₀, ?_⟩
    have h := hy' _ _ _ _ hA₀ _ hch₀
    obtain ⟨-, hPN, hN, -, -, -, hy⟩ := hI.subquotient _ _ _ hA₀
    have hψ : I.act hI.base.table α₀ β₀ (⟨t, ht⟩ : I.base.Γ)⁻¹ (I.decCochain hI.base.table I.y) +
        ch₀ (⟨t, ht⟩ : I.base.Γ)⁻¹ ∈ I.Nsp hI.base.table ρ₀ :=
      add_mem (hN _ _ hy) (hch₀.1 _)
    have := add_mem (hPN h) hψ
    rwa [sub_add_cancel] at this
  · obtain ⟨gs, hgs⟩ := hes hQ ρ α β hA ch hch
    have hle := restrictInst_le hgs
    refine ⟨hle, fun out hout => ?_⟩
    have h := hout hQ ρ _ _ (restrict_actionsOK hA hgs) _ (restrict_cocycleOK hch hgs)
    refine (transOutSpec_congr (fun σ hσ => ?_) out).1 h
    constructor
    · rintro ⟨g, rfl, hg⟩
      have := (coset_equation hI hA hch (hy' hQ ρ α β hA ch hch) (Subgroup.inclusion hle g)).1 hg
      exact ⟨_, rfl, this⟩
    · rintro ⟨g, hg, hT⟩
      refine ⟨⟨σ, hσ⟩, rfl, ?_⟩
      set k : I.base.Γ := Subgroup.inclusion hle (⟨σ, hσ⟩ : (restrictInst I es).base.Γ)
      have hg' : g = (⟨t, ht⟩ : I.base.Γ) * k := Subtype.ext hg
      rw [hg'] at hT
      exact (coset_equation hI hA hch (hy' hQ ρ α β hA ch hch) k).2 hT

end Restrict

end GroupIso.GroupIsoSec.CohomAlg2
