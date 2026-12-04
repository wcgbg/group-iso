import GroupIso.GroupIsoSec.CohomTransport.Grade.Trivial

/-!
# The grades of the induced filtration, at the cochain level

`group:reduction-to-trivial-coefficients` (in the proof of `group:h1-transport` and `group:h2-transport`): for the
fixed-point filtration `B_0 = 0 ≤ B_1 ≤ …` of the coefficients (`Filt.NBi`), the term `W_i` of the
induced filtration of `W = N/P` is `Filt.Ui i / P` (`Filtration/Levels.lean`). This file proves
the cochain-level facts used to present one grade `W_i / W_{i-1}` as an instance with trivial
coefficients `D_i = B_i / B_{i-1}`.

* `delta_mem_of_mem_Nsp`: the cochains of `Nsp` are cocycles modulo `P_B`, so
  `Z_i ∩ N = (cochains with values in B_i) ∩ N` (`Zi_inf_Nsp`).
* `Ui_eq`: `U_i = (Z_i ∩ N) + P`.
* `NBi_LΓ`, `act_Zi`, `act_Ui`: the filtration is `Γ`-invariant.
* `TJ`: the trivial cochains of the grade, `δ(C^{j-1}(Q, B_i)) + C^j(Q, B_{i-1})`.
* `mem_Ui_pred_iff` (the grade, `group:reduction-to-trivial-coefficients`): for `w ∈ Z_i ∩ N`,
  `w ∈ U_{i-1} ↔ w ∈ (Z_i ∩ P) + TJ`. This is the identification of the grade
  `((N ∩ F_i) + P)/((N ∩ F_{i-1}) + P)` with a subquotient of `H^j(Q, D_i)`; the direction from
  right to left uses `δ ∘ δ = 0` (`delta_delta`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

section Theory

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
include hI hA

/-! ### Cocycles -/

/-- The cochains whose coboundary has values in `P_B`. -/
def cocycSub (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))) :
    Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | ∀ q, I.δ hQ ρ f q ∈ I.PBsp}
  add_mem' := fun {f f'} hf hf' q => by
    rw [delta_add]; exact add_mem (hf q) (hf' q)
  zero_mem' := fun q => by rw [delta_zero]; exact zero_mem _
  smul_mem' := fun c f hf q => by
    rw [delta_smul]; exact Submodule.smul_mem _ c (hf q)

/-- **The cochains of `Nsp` are cocycles modulo `P_B`.** -/
theorem Nsp_le_cocyc : I.Nsp hQ ρ ≤ cocycSub I hQ ρ := by
  let _ := hQ.group
  refine sup_le ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact ((hI.subquotient ρ α β hA).1 g (by simp [hg])).2
  · rw [trivial_eq hI.pd hQ ρ]
    refine sup_le ?_ ?_
    · rintro _ ⟨u, -, rfl⟩
      intro q
      rw [delta_deltaC hI.pd hQ ρ]
      exact zero_mem _
    · intro v hv q
      rw [mem_valSub] at hv
      have hP : ∀ (q' : TableGroup I.base.Q) (w : I.Vec), w ∈ I.PBsp → I.LQ hQ ρ q' *ᵥ w ∈ I.PBsp :=
        fun q' w hw => by
          have := ((hI.coeff.2 ρ α β hA).1 q').2 ⟨w, hw, rfl⟩
          rwa [Matrix.toLin'_apply] at this
      simp only [CohomTransInst.δ, cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
      refine add_mem (add_mem (hP _ _ (hv _)) (Submodule.sum_mem _ fun t _ => ?_)) ?_
      · exact Submodule.smul_of_tower_mem _ _ (hv _)
      · exact Submodule.smul_of_tower_mem _ _ (hv _)

/-- `Z_i ∩ N` consists of the `B_i`-valued cochains of `N`. -/
theorem Zi_inf_Nsp (t : ℕ) :
    Zi I hQ ρ t ⊓ I.Nsp hQ ρ = valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ t) ⊓ I.Nsp hQ ρ := by
  ext f
  simp only [Submodule.mem_inf, mem_valSub]
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz.1, hn⟩
  · rintro ⟨hv, hn⟩
    exact ⟨⟨hv, Nsp_le_cocyc hI hA hn⟩, hn⟩

omit hI hA in
/-- `U_i = (Z_i ∩ N) + P`. -/
theorem Ui_eq (t : ℕ) : Ui I hQ ρ t = (Zi I hQ ρ t ⊓ I.Nsp hQ ρ) ⊔ I.Psp hQ ρ := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right ?_ _)
  · rintro f ⟨hn, hzt⟩
    obtain ⟨z, hz, τ, hτ, rfl⟩ := Submodule.mem_sup.1 hzt
    have hzn : z ∈ I.Nsp hQ ρ := by
      have := sub_mem hn (trivial_le_Nsp hτ)
      rwa [add_sub_cancel_right] at this
    exact Submodule.mem_sup.2 ⟨z, ⟨hz, hzn⟩, τ, trivial_le_Psp hτ, rfl⟩
  · rw [inf_comm]
    exact inf_le_inf_left _ le_sup_left

/-! ### Invariance under `Γ` -/

/-- The levels `NBi t` are `Γ`-invariant. -/
theorem NBi_LΓ (g : I.base.Γ) (t : ℕ) {v : I.Vec} (hv : v ∈ NBi I hQ ρ t) :
    I.LΓ α g *ᵥ v ∈ NBi I hQ ρ t := by
  let _ := hQ.group
  induction t generalizing v with
  | zero => exact (mulVec_mem_of_coeff hI hA g).2 hv
  | succ t ih =>
    refine ⟨(mulVec_mem_of_coeff hI hA g).1 hv.1, fun q => ?_⟩
    have e : I.LQ hQ ρ q *ᵥ (I.LΓ α g *ᵥ v) - I.LΓ α g *ᵥ v =
        I.LΓ α g *ᵥ (I.LQ hQ ρ ((β g)⁻¹ q) *ᵥ v - v) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        LΓ_mul_LQ hQ hI.base.prime hA g q]
    rw [e]
    exact ih (hv.2 _)

/-- The cochain spaces `Z_t` are `Γ`-invariant. -/
theorem act_Zi (g : I.base.Γ) (t : ℕ) {f : I.Cochain hQ} (hf : f ∈ Zi I hQ ρ t) :
    I.act hQ α β g f ∈ Zi I hQ ρ t := by
  refine ⟨fun q => NBi_LΓ hI hA g t (hf.1 _), fun q => ?_⟩
  rw [delta_act hQ hI.base.prime hA g f]
  exact (mulVec_mem_of_coeff hI hA g).2 (hf.2 _)

/-- The levels `U_t` are `Γ`-invariant. -/
theorem act_Ui (g : I.base.Γ) (t : ℕ) {f : I.Cochain hQ} (hf : f ∈ Ui I hQ ρ t) :
    I.act hQ α β g f ∈ Ui I hQ ρ t := by
  obtain ⟨-, -, hN, hP, -⟩ := hI.subquotient ρ α β hA
  rw [Ui_eq] at hf ⊢
  obtain ⟨z, ⟨hz, hzn⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hf
  rw [act_add]
  exact add_mem (Submodule.mem_sup_left ⟨act_Zi hI hA g t hz, hN g z hzn⟩)
    (Submodule.mem_sup_right (hP g w hw))

/-! ### The grade -/

omit hA in
/-- The trivial cochains of the grade `D_i = B_i / B_{i-1}`, in the cochains of `Z_B`:
`δ(C^{j-1}(Q, B_i)) + C^j(Q, B_{i-1})`. -/
noncomputable def TJ (hI : I.Valid) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))) (i : ℕ) :
    Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  (valSub (T := I.base.Q) (i := I.j - 1) (NBi I hQ ρ i)).map (deltaC hI.pd hQ ρ) ⊔
    valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ (i - 1))

/-- The coboundaries of `B_i`-valued cochains lie in `Z_i` and in the trivial cochains. -/
theorem deltaC_mem {i : ℕ}
    {u : (letI := hQ.group; (Fin (I.j - 1) → TableGroup I.base.Q) → I.Vec)}
    (hu : u ∈ valSub (T := I.base.Q) (i := I.j - 1) (NBi I hQ ρ i)) :
    deltaC hI.pd hQ ρ u ∈ Zi I hQ ρ i ∧ deltaC hI.pd hQ ρ u ∈ I.Trivial hQ ρ := by
  let _ := hQ.group
  rw [mem_valSub] at hu
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, ?_⟩
  · rw [deltaC_apply]
    simp only [CohomTransInst.δ, cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
    refine add_mem (add_mem (LQ_NBi hI hA i _ (hu _)) (Submodule.sum_mem _ fun t _ => ?_)) ?_
    · exact Submodule.smul_of_tower_mem _ _ (hu _)
    · exact Submodule.smul_of_tower_mem _ _ (hu _)
  · rw [delta_deltaC hI.pd hQ ρ]
    exact zero_mem _
  · rw [trivial_eq hI.pd hQ ρ]
    exact Submodule.mem_sup_left ⟨u, mem_valSub.2 fun q => NBi_le_NBsp hI i (hu q), rfl⟩

/-- **The grade** (`group:reduction-to-trivial-coefficients`). For `w ∈ Z_i ∩ N` with `i > 0`, `w ∈ U_{i-1}` exactly when
`w ∈ (Z_i ∩ P) + TJ`. -/
theorem mem_Ui_pred_iff {i : ℕ} (hi : 0 < i) {w : I.Cochain hQ} (hwz : w ∈ Zi I hQ ρ i)
    (hwn : w ∈ I.Nsp hQ ρ) :
    w ∈ Ui I hQ ρ (i - 1) ↔ w ∈ (Zi I hQ ρ i ⊓ I.Psp hQ ρ) ⊔ TJ hI hQ ρ i := by
  have hle : Zi I hQ ρ (i - 1) ≤ Zi I hQ ρ i := by
    intro f hf
    have e : i = i - 1 + 1 := by omega
    refine ⟨fun q => ?_, hf.2⟩
    rw [e]
    exact NBi_mono hI hA (i - 1) (hf.1 q)
  have hPN := (hI.subquotient ρ α β hA).2.1
  rw [Ui_eq]
  constructor
  · intro h
    obtain ⟨z, ⟨hz, -⟩, w', hw', hsum⟩ := Submodule.mem_sup.1 h
    have hw'z : w' ∈ Zi I hQ ρ i := by
      have := sub_mem hwz (hle hz)
      rwa [← hsum, add_sub_cancel_left] at this
    refine Submodule.mem_sup.2 ⟨w', ⟨hw'z, hw'⟩, z, ?_, by rw [← hsum, add_comm]⟩
    exact Submodule.mem_sup_right (mem_valSub.2 hz.1)
  · intro h
    obtain ⟨p', ⟨hpz, hpp⟩, τ, hτ, hsum⟩ := Submodule.mem_sup.1 h
    obtain ⟨d, ⟨u, hu, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hτ
    obtain ⟨hdz, hdt⟩ := deltaC_mem hI hA hu
    rw [mem_valSub] at hv
    have hvw : v = w - p' - deltaC hI.pd hQ ρ u := by rw [← hsum]; abel
    have hvz : v ∈ Zi I hQ ρ (i - 1) := by
      refine ⟨hv, ?_⟩
      have : v ∈ Zi I hQ ρ i := by rw [hvw]; exact sub_mem (sub_mem hwz hpz) hdz
      exact this.2
    have hvn : v ∈ I.Nsp hQ ρ := by
      rw [hvw]
      exact sub_mem (sub_mem hwn (hPN hpp)) (trivial_le_Nsp hdt)
    refine Submodule.mem_sup.2 ⟨v, ⟨hvz, hvn⟩, p' + deltaC hI.pd hQ ρ u,
      add_mem hpp (trivial_le_Psp hdt), ?_⟩
    rw [← hsum]
    abel

/-- The coboundaries in `TJ` are absorbed by `Z_i ∩ P`. -/
theorem sup_TJ {i : ℕ} :
    (Zi I hQ ρ i ⊓ I.Psp hQ ρ) ⊔ TJ hI hQ ρ i =
      (Zi I hQ ρ i ⊓ I.Psp hQ ρ) ⊔ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ (i - 1)) := by
  refine le_antisymm (sup_le le_sup_left (sup_le ?_ le_sup_right)) (sup_le_sup_left le_sup_right _)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨hz, ht⟩ := deltaC_mem hI hA hu
  exact Submodule.mem_sup_left ⟨hz, trivial_le_Psp ht⟩

/-- **The grade**, with `TJ` replaced by the `B_{i-1}`-valued cochains. -/
theorem mem_Ui_pred_iff' {i : ℕ} (hi : 0 < i) {w : I.Cochain hQ} (hwz : w ∈ Zi I hQ ρ i)
    (hwn : w ∈ I.Nsp hQ ρ) :
    w ∈ Ui I hQ ρ (i - 1) ↔ w ∈ (Zi I hQ ρ i ⊓ I.Psp hQ ρ) ⊔
      valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ (i - 1)) := by
  rw [mem_Ui_pred_iff hI hA hi hwz hwn, sup_TJ hI hA]

end Theory

end GroupIso.GroupIsoSec.CohomAlg3
