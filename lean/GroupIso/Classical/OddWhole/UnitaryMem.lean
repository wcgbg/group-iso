import GroupIso.Classical.OddWhole.UnitaryStd

/-!
# `family:odd-whole-hom`, special unitary factors: the parabolic lies in `SU(σ, stdJ HZ)`

Helpers for `GroupIso.Classical.odd_whole_hom_unitary` (`family:odd-whole-hom`), in the namespace
`GroupIso.Classical.P6Unit`: the Levi elements `ℓ(A)` (`det A ∈ K₀`) and the radical elements
`u(X, B)` (`Bᴴ = -B`) are isometries of `stdJ HZ` of determinant one (`family:odd-whole-hom`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix

variable {K : Type} [Field K] {m k : ℕ}

theorem det_cT (σ : K ≃+* K) {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α K) :
    (cT σ A).det = σ A.det := by
  rw [cT, det_transpose]
  exact (RingHom.map_det (σ : K →+* K) A).symm

theorem cT_inv_of_cT (σ : K ≃+* K) {α : Type} [Fintype α] [DecidableEq α] {H : Matrix α α K}
    (hH : cT σ H = H) (hdet : IsUnit H.det) : cT σ H⁻¹ = H⁻¹ := by
  have h1 : cT σ H⁻¹ * H = 1 := by
    calc cT σ H⁻¹ * H = cT σ H⁻¹ * cT σ H := by rw [hH]
      _ = 1 := by rw [← cT_mul, Matrix.mul_nonsing_inv _ hdet, cT_one]
  exact (Matrix.inv_eq_left_inv h1).symm

theorem leviHom_mem_suI (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K)
    {A : GL (Fin m) K} (hA : A ∈ detK0 m σ) : leviHom σ A ∈ suI σ (stdJ HZ) := by
  have hAu : IsUnit (A : Matrix (Fin m) (Fin m) K).det := Matrix.isUnits_det_units A
  have e1 : cT σ (A : Matrix (Fin m) (Fin m) K) * cT σ (A : Matrix (Fin m) (Fin m) K)⁻¹ = 1 := by
    rw [← cT_mul, Matrix.nonsing_inv_mul _ hAu, cT_one]
  have e2 : cT σ (cT σ (A : Matrix (Fin m) (Fin m) K)⁻¹) * (A : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [cT_cT hσ, Matrix.nonsing_inv_mul _ hAu]
  refine ⟨?_, ?_⟩
  · rw [leviHom_val, leviMat, stdJ, cT_blk3, blk3_mul, blk3_mul]
    refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [e1, e2]
  · rw [leviHom_val, leviMat, det_blk3_upper, det_one, mul_one, det_cT, Matrix.coe_units_inv,
      det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
    have hA' : σ (A : Matrix (Fin m) (Fin m) K).det = (A : Matrix (Fin m) (Fin m) K).det := hA
    rw [hA']
    exact mul_inv_cancel₀ (A.isUnit.map Matrix.detMonoidHom).ne_zero

theorem leviSub_le_suI (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K) :
    leviSub m k σ ≤ suI σ (stdJ HZ) := by
  rintro _ ⟨A, hA, rfl⟩
  exact leviHom_mem_suI σ hσ HZ hA

theorem radSet_subset_suI (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det) (h2 : (2 : K) ≠ 0) :
    radSet σ HZ ⊆ (suI σ (stdJ (m := m) HZ) : Set (GL (Idx m k) K)) := by
  rintro g ⟨X, B, hB, hg⟩
  have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
  have hHH : HZ * HZ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hHH' : HZ⁻¹ * HZ = 1 := Matrix.nonsing_inv_mul _ hdet
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hY : cT σ (X * HZ⁻¹ * cT σ X) = X * HZ⁻¹ * cT σ X := by
    rw [cT_mul, cT_mul, cT_cT hσ, hHi, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hg, radMat, stdJ, cT_blk3, blk3_mul, blk3_mul]
    refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [← Matrix.mul_assoc, hHH]
    · simp
    · simp only [cT_neg, cT_mul, cT_cT hσ, hHi]
      simp [Matrix.mul_assoc, hHH']
    · simp only [cT_sub, cT_smul, hB, hY, hσ2, cT_neg, cT_mul, cT_cT hσ, hHi, cT_one]
      simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have e : X * HZ⁻¹ * HZ * (HZ⁻¹ * cT σ X) = X * HZ⁻¹ * cT σ X := by
        rw [Matrix.mul_assoc X HZ⁻¹ HZ, hHH', Matrix.mul_one, Matrix.mul_assoc]
      rw [e]
      generalize X * HZ⁻¹ * cT σ X = Y
      have hh : (2 : K)⁻¹ • Y + (2 : K)⁻¹ • Y = Y := by
        rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
      calc _ = Y - ((2 : K)⁻¹ • Y + (2 : K)⁻¹ • Y) := by abel
        _ = 0 := by rw [hh, sub_self]
  · rw [hg, radMat, det_blk3_upper]
    simp

/-- The parabolic `P₀` lies in `SU(σ, stdJ HZ)`. -/
theorem parab_le_suI (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det) (h2 : (2 : K) ≠ 0) :
    parab m k σ HZ ≤ suI σ (stdJ HZ) :=
  (Subgroup.closure_le _).2 (Set.union_subset (fun _ hx => leviSub_le_suI σ hσ HZ hx)
    (radSet_subset_suI σ hσ HZ hHZ hdet h2))

end GroupIso.Classical.P6Unit
