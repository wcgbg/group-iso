import GroupIso.GroupIsoSec.CohomTransport.Grade.Trans

/-!
# The instance of one grade: transfer of the semantics

`group:reduction-to-trivial-coefficients`. The grade `W_i / W_{i-1}` of the induced filtration is presented as an
instance `J` of `group:cohomology-problem` with coefficients `D_i = B_i / B_{i-1}`, on which `Q`
acts trivially. The coefficient vectors of `J` are images of the vectors of `B_i = NBi i` under a
linear map `π` with kernel `B_{i-1}` on `B_i`: for `j = 1`, `π = id` and `D_i` is presented inside
`Z_B`; for `j = 2`, `π` takes coordinates in a complement of `B_{i-1}` in `B_i`.

This file proves, for any such `π` and listed data of `J` with the right decodings (`GradeHyp`),
that `J` is a valid instance and that its transporter is the next level of the transporter of the
input on the coset `a ⟨hs⟩` (`transfer_valid`, `transfer_trans`).

* `mkJ`: the instance, with the group of `restrictInst I es`, the degree and budget of `I`, and the
  given coefficient data and cochains.
* `trivial_J`, `Psp_J`, `Nsp_J`: the trivial cochains, denominator and numerator of `J` are the
  images under `π` of `TJ`, `(Z_i ∩ P) + TJ` and `(Z_i ∩ N) + TJ`.
* `mem_Psp_J_iff`: for a `B_i`-valued cochain `w`, `π w ∈ P_J ↔ w ∈ (Z_i ∩ P) + TJ`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-- The instance of a grade: the group of `restrictInst I es`, the degree and budget of `I`, and the
given coefficient data and cochains. -/
abbrev mkJ (I : CohomTransInst) (es : List EData) (dims : List ℕ) (rhoQ alphaΓ : List (List FMat))
    (shape : TensorShape) (PB NB : List FVec) (N P c : List (List FVec)) (x y : List FVec) :
    CohomTransInst :=
  { base := { I.base with Γgens := es.map (·.1), βgens := es.map (·.2.1) }, j := I.j, dims := dims, rhoQ := rhoQ, alphaΓ := alphaΓ,
    shape := shape, PB := PB, NB := NB, N := N, P := P, c := c, x := x, y := y,
    budget := I.budget }

/-! ### Cochains valued in images -/

section Image

variable {G : Type*} {K V W : Type*} [Semiring K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] (π : V →ₗ[K] W)

/-- Cochains with values in the image of a subspace are images of cochains. -/
theorem pi_map_eq (S : Submodule K V) :
    Submodule.pi Set.univ (fun _ : G => S.map π) = (Submodule.pi Set.univ fun _ : G => S).map
      (LinearMap.compLeft π G) := by
  ext f
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_map]
  constructor
  · intro hf
    choose g hg hgf using hf
    exact ⟨g, hg, funext hgf⟩
  · rintro ⟨g, hg, rfl⟩ x
    exact ⟨g x, hg x, rfl⟩

end Image

section Transfer

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
  {es : List EData} {dims : List ℕ} {rhoQ alphaΓ : List (List FMat)} {shape : TensorShape}
  {PB NB : List FVec} {N P c : List (List FVec)} {x y : List FVec}
  {i : ℕ} (hi : 0 < i)
  (π : I.Vec →ₗ[ZMod I.base.p] (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec)
  {ρJ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k))
      (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p))}
  (hπN : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).NBsp = (NBi I hQ ρ i).map π)
  (hπP : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).PBsp = (NBi I hQ ρ (i - 1)).map π)
  (hπker : ∀ v ∈ NBi I hQ ρ i, π v ∈ (NBi I hQ ρ (i - 1)).map π → v ∈ NBi I hQ ρ (i - 1))
  (hρJ : ∀ q, ∀ v ∈ NBi I hQ ρ i,
    π (I.LQ hQ ρ q *ᵥ v) = (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).LQ hQ ρJ q *ᵥ π v)

set_option quotPrecheck false in
local notation "J" => mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y

/-- The map `π` on cochains. -/
abbrev πC (π : I.Vec →ₗ[ZMod I.base.p] (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec)
    {k : ℕ} :
    ((Fin k → TableGroup I.base.Q) → I.Vec) →ₗ[ZMod I.base.p]
      ((Fin k → TableGroup I.base.Q) → (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Vec) :=
  LinearMap.compLeft π _

theorem pd_J (hI : I.Valid) : PD J := ⟨hI.base.prime, hI.degree_mem⟩

include hρJ in
/-- `π` commutes with the coboundary on `B_i`-valued cochains. -/
theorem delta_πC {k : ℕ} {u : (Fin k → TableGroup I.base.Q) → I.Vec}
    (hu : ∀ q, u q ∈ NBi I hQ ρ i) :
    (J).δ hQ ρJ (πC π u) = πC π (I.δ hQ ρ u) := by
  let _ := hQ.group
  funext g
  simp only [CohomTransInst.δ, cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply,
    LinearMap.compLeft_apply, Function.comp_apply, map_add, map_sum, map_zsmul]
  rw [hρJ _ _ (hu _)]

theorem valSub_map {k : ℕ} (S : Submodule (ZMod I.base.p) I.Vec) :
    valSub (T := I.base.Q) (i := k) (S.map π) = (valSub (T := I.base.Q) (i := k) S).map (πC π) :=
  pi_map_eq π S

include hI hπN hπP hρJ in
/-- **The trivial cochains of the grade instance** are the images of `TJ`. -/
theorem trivial_J : (J).Trivial hQ ρJ = (TJ hI hQ ρ i).map (πC π) := by
  let _ := hQ.group
  rw [trivial_eq (pd_J hI) hQ ρJ, TJ, Submodule.map_sup, hπN, hπP, valSub_map, valSub_map]
  congr 1
  ext f
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨deltaC hI.pd hQ ρ u, ⟨u, hu, rfl⟩, funext fun q => ?_⟩
    rw [mem_valSub] at hu
    simp only [LinearMap.compLeft_apply, Function.comp_apply]
    rw [deltaC_apply, deltaC_apply, delta_πC π hρJ hu]
    rfl
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨πC π u, ⟨u, hu, rfl⟩, funext fun q => ?_⟩
    rw [mem_valSub] at hu
    simp only [LinearMap.compLeft_apply, Function.comp_apply]
    rw [deltaC_apply, deltaC_apply, delta_πC π hρJ hu]
    rfl

/-- Cochains of `Z_i` and of `TJ` have values in `B_i`. -/
theorem Zi_le_valSub : Zi I hQ ρ i ≤ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) :=
  fun _ hf => mem_valSub.2 hf.1

include hI hA hi in
theorem TJ_le_valSub : TJ hI hQ ρ i ≤ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact Zi_le_valSub (deltaC_mem hI hA hu).1
  · intro f hf
    rw [mem_valSub] at hf ⊢
    intro q
    have e : i = i - 1 + 1 := by omega
    rw [e]
    exact NBi_mono hI hA (i - 1) (hf q)

include hI hA hi hπker in
/-- **Membership in the image of `(Z_i ∩ X) + TJ`**, for `X = P` or `X = N`: for a `B_i`-valued
cochain `w`, `π w` lies in the image exactly when `w` lies in `(Z_i ∩ X) + TJ`. -/
theorem mem_map_iff (X : Submodule (ZMod I.base.p) (I.Cochain hQ)) {w : I.Cochain hQ}
    (hw : w ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i)) :
    πC π w ∈ ((Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i).map (πC π) ↔
      w ∈ (Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i := by
  refine ⟨fun h => ?_, fun h => Submodule.mem_map_of_mem h⟩
  obtain ⟨w', hw', he⟩ := h
  have hw'v : w' ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) :=
    sup_le (inf_le_left.trans Zi_le_valSub) (TJ_le_valSub hI hA hi) hw'
  have hd : w - w' ∈ TJ hI hQ ρ i := by
    refine Submodule.mem_sup_right (mem_valSub.2 fun q => ?_)
    have hq := sub_mem (mem_valSub.1 hw q) (mem_valSub.1 hw'v q)
    refine hπker _ hq ?_
    have : π ((w - w') q) = 0 := by
      have := congrFun he q
      simp only [LinearMap.compLeft_apply, Function.comp_apply] at this
      simp [this]
    rw [this]
    exact zero_mem _
  have := add_mem hw' (Submodule.mem_sup_right hd)
  rwa [add_sub_cancel] at this

include hI hA in
/-- `TJ` is absorbed by `Z_i ∩ X` for `X ⊇ Trivial`. -/
theorem sup_TJ' {X : Submodule (ZMod I.base.p) (I.Cochain hQ)} (hX : I.Trivial hQ ρ ≤ X) :
    (Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i =
      (Zi I hQ ρ i ⊓ X) ⊔ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ (i - 1)) := by
  refine le_antisymm (sup_le le_sup_left (sup_le ?_ le_sup_right)) (sup_le_sup_left le_sup_right _)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨hz, ht⟩ := deltaC_mem hI hA hu
  exact Submodule.mem_sup_left ⟨hz, hX ht⟩

/-! ### The numerator, the denominator and the action -/

variable (hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ)
  {αJ : (k : ℕ) → (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ →* Matrix (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (Fin ((mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).d k)) (ZMod I.base.p)}
  (hαJ : ∀ (g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ), ∀ v ∈ NBi I hQ ρ i,
    π (I.LΓ α (Subgroup.inclusion hle g) *ᵥ v) = (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).LΓ αJ g *ᵥ π v)
  (hN : Submodule.span (ZMod I.base.p) {f | ∃ g ∈ N, (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ g = f} =
    (Zi I hQ ρ i ⊓ I.Nsp hQ ρ).map (πC π))
  (hP : Submodule.span (ZMod I.base.p) {f | ∃ g ∈ P, (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).decCochain hQ g = f} =
    (Zi I hQ ρ i ⊓ I.Psp hQ ρ).map (πC π))

/-- The automorphisms of the grade instance. -/
noncomputable abbrev βJ (b : I.base.Γ →* TableAut hQ)
    (hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ) :
    (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ →* TableAut hQ :=
  b.comp (Subgroup.inclusion hle)

include hI hπN hπP hρJ hN in
theorem Nsp_J : (J).Nsp hQ ρJ = ((Zi I hQ ρ i ⊓ I.Nsp hQ ρ) ⊔ TJ hI hQ ρ i).map (πC π) := by
  rw [CohomTransInst.Nsp, trivial_J hI π hπN hπP hρJ, Submodule.map_sup]
  congr 1

include hI hπN hπP hρJ hP in
theorem Psp_J : (J).Psp hQ ρJ = ((Zi I hQ ρ i ⊓ I.Psp hQ ρ) ⊔ TJ hI hQ ρ i).map (πC π) := by
  rw [CohomTransInst.Psp, trivial_J hI π hπN hπP hρJ, Submodule.map_sup]
  congr 1

include hαJ in
/-- `π` intertwines the actions on cochains. -/
theorem act_πC (g : (J).base.Γ) {w : I.Cochain hQ}
    (hw : w ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i)) :
    (J).act hQ αJ (βJ β hle) g (πC π w) = πC π (I.act hQ α β (Subgroup.inclusion hle g) w) := by
  rw [mem_valSub] at hw
  funext q
  simp only [CohomTransInst.act, LinearMap.compLeft_apply, Function.comp_apply]
  rw [hαJ g _ (hw _)]
  rfl

include hI hA in
/-- `(Z_i ∩ X) + TJ` is `Γ`-invariant for an invariant `X ⊇ Trivial`. -/
theorem act_sup_mem {X : Submodule (ZMod I.base.p) (I.Cochain hQ)} (hX : I.Trivial hQ ρ ≤ X)
    (hXinv : ∀ g, ∀ f ∈ X, I.act hQ α β g f ∈ X) (g : I.base.Γ) {w : I.Cochain hQ}
    (hw : w ∈ (Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i) :
    I.act hQ α β g w ∈ (Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i := by
  rw [sup_TJ' hI hA hX] at hw ⊢
  obtain ⟨z, ⟨hz, hzX⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
  rw [act_add]
  refine add_mem (Submodule.mem_sup_left ⟨act_Zi hI hA g i hz, hXinv g z hzX⟩)
    (Submodule.mem_sup_right ?_)
  rw [mem_valSub] at hv ⊢
  intro q
  exact NBi_LΓ hI hA g _ (hv _)

include hI hA hi hαJ in
theorem act_map_mem {X : Submodule (ZMod I.base.p) (I.Cochain hQ)} (hX : I.Trivial hQ ρ ≤ X)
    (hXinv : ∀ g, ∀ f ∈ X, I.act hQ α β g f ∈ X) (g : (J).base.Γ) {f : (J).Cochain hQ}
    (hf : f ∈ ((Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i).map (πC π)) :
    (J).act hQ αJ (βJ β hle) g f ∈ ((Zi I hQ ρ i ⊓ X) ⊔ TJ hI hQ ρ i).map (πC π) := by
  obtain ⟨w, hw, rfl⟩ := hf
  have hwv : w ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) :=
    sup_le (inf_le_left.trans Zi_le_valSub) (TJ_le_valSub hI hA hi) hw
  rw [act_πC π hle hαJ g hwv]
  exact Submodule.mem_map_of_mem (act_sup_mem hI hA hX hXinv _ hw)

include hI hA hπN hπP hρJ in
/-- Images of `Z_i`-cochains are cocycles of the grade instance. -/
theorem isCocycle_J {z : I.Cochain hQ} (hz : z ∈ Zi I hQ ρ i) :
    (J).IsCocycle hQ ρJ (πC π z) := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · rw [hπN]
    exact Submodule.mem_map_of_mem (hz.1 q)
  · rw [delta_πC π hρJ hz.1, hπP]
    refine Submodule.mem_map_of_mem ?_
    have h0 : I.PBsp ≤ NBi I hQ ρ (i - 1) := by
      intro v hv
      induction i - 1 with
      | zero => exact hv
      | succ t ih => exact NBi_mono hI hA t ih
    exact h0 (hz.2 q)

/-! ### The translations and the transporter -/

/-- The lift of the translations of the grade instance, from representatives `z_g ∈ Z_i ∩ N` of
`ψ_g(x) - x` modulo `P`. -/
noncomputable def chJ {ch : I.base.Γ → I.Cochain hQ}
    (hle : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ ≤ I.base.Γ)
    (hz : ∀ g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ, ∃ z,
      z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ ∧
        z - (I.act hQ α β (Subgroup.inclusion hle g) (I.decCochain hQ I.x) +
          ch (Subgroup.inclusion hle g) - I.decCochain hQ I.x) ∈ I.Psp hQ ρ)
    (g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ) :
    (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).Cochain hQ :=
  πC π (hz g).choose

variable {ch : I.base.Γ → I.Cochain hQ} (hch : I.CocycleOK hQ ρ α β ch)
  (hz : ∀ g : (mkJ I es dims rhoQ alphaΓ shape PB NB N P c x y).base.Γ, ∃ z,
    z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ ∧
      z - (I.act hQ α β (Subgroup.inclusion hle g) (I.decCochain hQ I.x) +
        ch (Subgroup.inclusion hle g) - I.decCochain hQ I.x) ∈ I.Psp hQ ρ)

include hI hA hch in
/-- On the coset `a ⟨hs⟩` described at level `i`, representatives of the translations exist. -/
theorem exists_z {a : I.base.Γ} (ha : a.1 ∈ TransLevel I hQ ρ α β ch i)
    (hcos : ∀ g : (J).base.Γ, (a * Subgroup.inclusion hle g).1 ∈ TransLevel I hQ ρ α β ch i)
    (g : (J).base.Γ) : ∃ z, z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ ∧
      z - (I.act hQ α β (Subgroup.inclusion hle g) (I.decCochain hQ I.x) +
        ch (Subgroup.inclusion hle g) - I.decCochain hQ I.x) ∈ I.Psp hQ ρ := by
  have h := sub_x_mem hI hA hch ha (hcos g)
  rw [Ui_eq] at h
  obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.1 h
  refine ⟨z, hz, ?_⟩
  rw [← he, sub_add_cancel_left]
  exact neg_mem hw

include hI hA hπN hπP hρJ hαJ hN hP hch in
/-- **The lift of the translations is an affine cocycle** of the grade instance, matching the
listed translations. -/
theorem chJ_cocycleOK
    (hc : ∀ (r : ℕ) (hr : r < es.length), ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ,
      (J).decCochain hQ (c.getD r []) = πC π z ∧ ∀ g : I.base.Γ, PermRep I.base.m es[r].1 g.1 →
        z - (I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.x) ∈ I.Psp hQ ρ) :
    (J).CocycleOK hQ ρJ αJ (βJ β hle) (chJ π hle hz) := by
  have hPN := (hI.subquotient ρ α β hA).2.1
  have hX : ∀ g : (J).base.Γ, (hz g).choose ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ := fun g => (hz g).choose_spec.1
  have hXv : ∀ g : (J).base.Γ, (hz g).choose ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) :=
    fun g => Zi_le_valSub (hX g).1
  refine ⟨fun g => ?_, fun g h => ?_, fun r hr σ hσ => ?_⟩
  · rw [Nsp_J hI π hπN hπP hρJ hN]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_left (hX g))
  · rw [Psp_J hI π hπN hπP hρJ hP]
    simp only [chJ]
    rw [act_πC π hle hαJ g (hXv h), ← map_add, ← map_sub]
    refine Submodule.mem_map_of_mem (Submodule.mem_sup_left ⟨?_, ?_⟩)
    · exact sub_mem (hX _).1 (add_mem (hX _).1 (act_Zi hI hA _ i (hX h).1))
    · -- modulo `P`, the expression is the cocycle defect of `ĉ`
      have e1 := (hz (g * h)).choose_spec.2
      have e2 := (hz g).choose_spec.2
      have e3m := (hI.subquotient ρ α β hA).2.2.2.1 (Subgroup.inclusion hle g) _
        (hz h).choose_spec.2
      set zgh := (hz (g * h)).choose
      set zg := (hz g).choose
      set zh := (hz h).choose
      set X := I.decCochain hQ I.x
      set g' := Subgroup.inclusion hle g
      set h' := Subgroup.inclusion hle h
      have hgh : Subgroup.inclusion hle (g * h) = g' * h' := map_mul _ g h
      rw [hgh] at e1
      have hcoc := hch.2.1 g' h'
      have e : zgh - (zg + I.act hQ α β g' zh) =
          (zgh - (I.act hQ α β (g' * h') X + ch (g' * h') - X)) -
            (zg - (I.act hQ α β g' X + ch g' - X)) -
            I.act hQ α β g' (zh - (I.act hQ α β h' X + ch h' - X)) +
            (ch (g' * h') - (ch g' + I.act hQ α β g' (ch h'))) := by
        simp only [act_sub, act_add, act_mul hI]
        abel
      rw [e]
      exact add_mem (sub_mem (sub_mem e1 e2) e3m) hcoc
  · have hr' : r < es.length := by simpa using hr
    obtain ⟨z, hz', hdec, hzc⟩ := hc r hr'
    set g : (J).base.Γ := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩
    have hσ' : PermRep I.base.m es[r].1 (Subgroup.inclusion hle g).1 := by
      have : (J).base.Γgens[r] = es[r].1 := by simp
      rw [this] at hσ
      exact hσ
    rw [Psp_J hI π hπN hπP hρJ hP, hdec]
    simp only [chJ]
    rw [← map_sub]
    refine Submodule.mem_map_of_mem (Submodule.mem_sup_left ⟨sub_mem (hX g).1 hz'.1, ?_⟩)
    have h1 := (hz g).choose_spec.2
    have h2 := hzc _ hσ'
    have := sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at this

include hI hA hi hπN hπP hπker hρJ hP hch in
/-- **The transporter of the grade instance** (`group:reduction-to-trivial-coefficients`): on `⟨hs⟩`, it consists of the
`h` with `a h ∈ T_{i-1}`. -/
theorem trans_J_iff {a : I.base.Γ} (hx : (J).decCochain hQ x = 0)
    (hy : ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ, (J).decCochain hQ y = πC π z ∧
      z - (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹ - I.decCochain hQ I.x) ∈ I.Psp hQ ρ)
    (σ : Equiv.Perm (Fin I.base.m)) (hσ : σ ∈ (J).base.Γ) :
    σ ∈ (J).Trans hQ ρJ αJ (βJ β hle) (chJ π hle hz) ↔
      a.1 * σ ∈ TransLevel I hQ ρ α β ch (i - 1) := by
  obtain ⟨zy, hzy, hydec, hyrel⟩ := hy
  set g : (J).base.Γ := ⟨σ, hσ⟩
  set zg := (hz g).choose
  have hzg : zg ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ := (hz g).choose_spec.1
  have hzgrel := (hz g).choose_spec.2
  have key : σ ∈ (J).Trans hQ ρJ αJ (βJ β hle) (chJ π hle hz) ↔
      πC π (zg - zy) ∈ (J).Psp hQ ρJ := by
    have e : (J).act hQ αJ (βJ β hle) g ((J).decCochain hQ x) + chJ π hle hz g -
        (J).decCochain hQ y = πC π (zg - zy) := by
      rw [hx, act_zero, zero_add, hydec, map_sub]
      rfl
    constructor
    · rintro ⟨g', hg', hmem⟩
      have : g' = g := Subtype.ext hg'
      subst this
      rwa [e] at hmem
    · intro hmem
      exact ⟨g, rfl, by rwa [e]⟩
  have hw : zg - zy ∈ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) :=
    Zi_le_valSub (sub_mem hzg.1 hzy.1)
  rw [key, Psp_J hI π hπN hπP hρJ hP, mem_map_iff hI hA hi π hπker _ hw,
    ← mem_Ui_pred_iff hI hA hi (sub_mem hzg.1 hzy.1) (sub_mem hzg.2 hzy.2)]
  rw [show σ = (Subgroup.inclusion hle g).1 from rfl, ← Subgroup.coe_mul,
    transLevel_iff hI hA hch (i - 1) a (Subgroup.inclusion hle g)]
  have hPU : I.Psp hQ ρ ≤ Ui I hQ ρ (i - 1) := le_sup_right
  have hd := hPU (sub_mem hzgrel hyrel)
  constructor
  · intro h
    have := sub_mem h hd
    convert this using 1
    abel
  · intro h
    have := add_mem h hd
    convert this using 1
    abel

end Transfer

end GroupIso.GroupIsoSec.CohomAlg3
