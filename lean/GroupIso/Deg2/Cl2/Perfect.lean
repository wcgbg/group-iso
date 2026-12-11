import GroupIso.Deg2.Cl2.Forms
import GroupIso.Cited.Textbook.KleidmanLiebeck90

/-!
# The factors of an explicit central product are perfect

Supporting mathematics for the setup step of `prop:deg2-classical` (`app:classical-transporter`): the
group of a factor in the stable range (`ClassicalFactor`, `family:classical-groups-over-finite-fields`) is a classical
group in natural coordinates in the sense of `MatrixGroup.IsClassicalMatrixGroup`
(`group_classical`), hence quasisimple and in particular perfect (`group_perfect`,
`Cited.kleidmanLiebeck90_classical_quasisimple`).
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical GroupIso.MatrixGroup Matrix

section Inst

variable {F : ClassicalFactor} [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]
  [CharP F.K F.field.p] [Fintype F.K]

/-- **The group of a factor is a classical group in natural coordinates** (`family:classical-groups-over-finite-fields`),
with natural dimension at least `64`. -/
theorem group_classical (hF : F.Valid) (hs : F.Stable) : IsClassicalMatrixGroup 64 0 F.group := by
  refine ⟨hs.1, ?_⟩
  have hform := hF.form
  unfold ClassicalFactor.FormOK at hform
  have hbot : ∀ (σ : F.K →+* F.K) (B : Matrix (Fin F.n) (Fin F.n) F.K), HasIsotropic σ B 0 :=
    fun σ B => ⟨⊥, Nat.zero_le _, fun x hx y _ => by
      rw [(Submodule.mem_bot _).1 hx]; simp⟩
  unfold ClassicalFactor.group
  cases hT : F.type with
  | SL =>
    left
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq, Units.ext_iff,
      Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  | Sp =>
    rw [hT] at hform
    obtain ⟨halt, hdet⟩ := hform
    have hv := (toClForm_valid (F := F) hF.field hF.form)
    simp only [toClForm, hT, ClForm.Valid] at hv
    refine Or.inr (Or.inl ⟨F.formMat, hdet, hv.1, hv.2.1, hbot _ _, ?_⟩)
    rw [← spG_formMat]
    ext g
    have e : ((g : Matrix (Fin F.n) (Fin F.n) F.K).map (RingHom.id F.K)) = g := by ext; rfl
    change ((g : Matrix (Fin F.n) (Fin F.n) F.K).map (RingHom.id F.K))ᵀ * F.formMat * g =
      F.formMat ↔ _
    rw [e]
    rfl
  | SU =>
    rw [hT] at hform
    have hv := (toClForm_valid (F := F) hF.field hF.form)
    simp only [toClForm, hT, ClForm.Valid] at hv
    obtain ⟨hne, hss, hherm, hdet⟩ := hv
    refine Or.inr (Or.inr (Or.inl ⟨sigmaE F, hne, RingEquiv.ext fun a => hss a,
      F.formMat.map (sigmaE F), hdet, hherm, hbot _ _, ?_⟩))
    rw [← uG_sigma hF.field hform.1]
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker, Set.mem_ofPred_eq,
      Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    rw [and_comm]
    rfl
  | Omega =>
    rw [hT] at hform
    have hunit : IsUnit (F.formMat + F.formMatᵀ).det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      refine (injective_iff_map_eq_zero (Matrix.mulVecLin (F.formMat + F.formMatᵀ))).2
        fun v hv => hform v fun u => ?_
      change (F.formMat + F.formMatᵀ) *ᵥ v = 0 at hv
      have h1 : F.polar v u = u ⬝ᵥ (F.formMat + F.formMatᵀ) *ᵥ v := by
        simp only [ClassicalFactor.polar, ClassicalFactor.quad, Matrix.mulVec_add,
          dotProduct_add, add_dotProduct, Matrix.add_mulVec]
        have : v ⬝ᵥ F.formMatᵀ *ᵥ u = u ⬝ᵥ F.formMat *ᵥ v := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        have h2 : u ⬝ᵥ F.formMatᵀ *ᵥ v = v ⬝ᵥ F.formMat *ᵥ u := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [h2]
        ring
      rw [h1, hv, dotProduct_zero]
    refine Or.inr (Or.inr (Or.inr ⟨F.formMat, hunit,
      ⟨⊥, Nat.zero_le _, fun x hx => by rw [(Submodule.mem_bot _).1 hx]; simp [quadForm]⟩, ?_⟩))
    have : orthSub F.formMat = F.orth := by
      ext g
      constructor
      · intro h u _
        exact h u
      · intro h x
        exact h x x
    rw [this]

/-- **The group of a factor in the stable range is perfect**
(`Cited.kleidmanLiebeck90_classical_quasisimple`). -/
theorem group_perfect' (hF : F.Valid) (hs : F.Stable) :
    ⁅(⊤ : Subgroup ↥F.group), (⊤ : Subgroup ↥F.group)⁆ = ⊤ :=
  (Cited.kleidmanLiebeck90_classical_quasisimple F.K F.n F.group (group_classical hF hs)).1

end Inst

/-- **The group of a valid factor in the stable range is perfect.** -/
theorem group_perfect {F : ClassicalFactor} (hF : F.Valid) (hs : F.Stable) :
    ⁅(⊤ : Subgroup ↥F.group), (⊤ : Subgroup ↥F.group)⁆ = ⊤ := by
  have : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  have : CharP F.K F.field.p := charP_K
  let _ := fintypeK hF.field
  exact group_perfect' hF hs

end GroupIso.Deg2.Cl2
