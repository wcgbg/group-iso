import GroupIso.Classical.OddWhole.UnitaryMem
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# `family:odd-whole-hom`, special unitary factors: the unipotent radical as a `p`-group

Helpers for `unitary_parabolic_index` (`family:odd-whole-hom`), namespace `GroupIso.Classical.P6Unit`.
The radical of the stabilizer of `E` in the coordinates `E ⊕ Z ⊕ E^∨`, parametrized as
`v(X, C) = [[I, X, C], [0, I, -H_Z⁻¹ Xᴴ], [0, 0, I]]` with `C + Cᴴ + X H_Z⁻¹ Xᴴ = 0` (so that the
group law `v(X, C) v(X', C') = v(X + X', C + C' - X H_Z⁻¹ X'ᴴ)` has no `½`), is a subgroup
(`radSub`) of exponent `p` (`radSub_isPGroup`: `v = 1 + N` with `N³ = 0`), containing the
elements `u(X, B)` of `radSet`.
-/

namespace GroupIso.Classical.P6Unit

open Matrix

variable {K : Type} [Field K] {m k : ℕ}

/-- `v(X, C) = [[I, X, C], [0, I, -H_Z⁻¹ Xᴴ], [0, 0, I]]`. -/
noncomputable def radCMat (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K)
    (X : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin m) (Fin m) K) : Matrix (Idx m k) (Idx m k) K :=
  blk3 1 X C 0 1 (-(HZ⁻¹ * cT σ X)) 0 0 1

theorem radCMat_mul (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K) (X X' : Matrix (Fin m) (Fin k) K)
    (C C' : Matrix (Fin m) (Fin m) K) :
    radCMat σ HZ X C * radCMat σ HZ X' C' =
      radCMat σ HZ (X + X') (C + C' - X * HZ⁻¹ * cT σ X') := by
  unfold radCMat
  rw [blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [add_comm]
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  · simp
  · simp
  · simp [cT_add, Matrix.mul_add, add_comm]
  · simp
  · simp
  · simp

/-- The radical `{v(X, C) : C + Cᴴ + X H_Z⁻¹ Xᴴ = 0}` as a set. -/
def radCSet (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K) : Set (GL (Idx m k) K) :=
  {g | ∃ (X : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin m) (Fin m) K),
    C + cT σ C + X * HZ⁻¹ * cT σ X = 0 ∧ (g : Matrix (Idx m k) (Idx m k) K) = radCMat σ HZ X C}

variable (m) in
/-- The radical of the stabilizer of `E`, a subgroup of `GL(E ⊕ Z ⊕ E^∨)`. -/
noncomputable def radSub (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det) : Subgroup (GL (Idx m k) K) where
  carrier := radCSet σ HZ
  one_mem' := ⟨0, 0, by simp, by
    rw [Units.val_one, blk3_one]; unfold radCMat; simp⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨X, C, hC, hgX⟩ := hg
    obtain ⟨X', C', hC', hhX⟩ := hh
    have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
    refine ⟨X + X', C + C' - X * HZ⁻¹ * cT σ X', ?_, ?_⟩
    · have e : cT σ (X * HZ⁻¹ * cT σ X') = X' * HZ⁻¹ * cT σ X := by
        rw [cT_mul, cT_mul, cT_cT hσ, hHi, Matrix.mul_assoc]
      rw [cT_sub, cT_add, e, cT_add]
      simp only [Matrix.add_mul, Matrix.mul_add]
      calc _ = (C + cT σ C + X * HZ⁻¹ * cT σ X) + (C' + cT σ C' + X' * HZ⁻¹ * cT σ X') := by
            abel
        _ = 0 := by rw [hC, hC', add_zero]
    · rw [Units.val_mul, hgX, hhX, radCMat_mul]
  inv_mem' {g} hg := by
    obtain ⟨X, C, hC, hgX⟩ := hg
    have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
    refine ⟨-X, cT σ C, ?_, ?_⟩
    · have e : -X * HZ⁻¹ * cT σ (-X) = X * HZ⁻¹ * cT σ X := by
        rw [cT_neg]; simp [Matrix.neg_mul, Matrix.mul_neg]
      rw [cT_cT hσ, e, add_comm (cT σ C) C]
      exact hC
    · have h1 : (g : Matrix (Idx m k) (Idx m k) K) * radCMat σ HZ (-X) (cT σ C) = 1 := by
        rw [hgX, radCMat_mul, add_neg_cancel, cT_neg, Matrix.mul_neg, sub_neg_eq_add]
        have : C + cT σ C + X * HZ⁻¹ * cT σ X = 0 := hC
        rw [this, blk3_one]
        unfold radCMat
        simp
      rw [Matrix.coe_units_inv, Matrix.inv_eq_right_inv h1]

theorem radSet_subset_radSub (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det) (h2 : (2 : K) ≠ 0) :
    radSet σ HZ ⊆ (radSub m σ hσ HZ hHZ hdet : Set (GL (Idx m k) K)) := by
  rintro g ⟨X, B, hB, hg⟩
  have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  refine ⟨X, B - (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X), ?_, hg⟩
  have hY : cT σ (X * HZ⁻¹ * cT σ X) = X * HZ⁻¹ * cT σ X := by
    rw [cT_mul, cT_mul, cT_cT hσ, hHi, Matrix.mul_assoc]
  rw [cT_sub, cT_smul, hB, hY, hσ2]
  generalize X * HZ⁻¹ * cT σ X = Y
  have hh : (2 : K)⁻¹ • Y + (2 : K)⁻¹ • Y = Y := by
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  calc B - (2 : K)⁻¹ • Y + (-B - (2 : K)⁻¹ • Y) + Y = Y - ((2 : K)⁻¹ • Y + (2 : K)⁻¹ • Y) := by
        abel
    _ = 0 := by rw [hh, sub_self]

/-- The radical has exponent `p`: `v(X, C) = 1 + N` with `N³ = 0`, and `p ≥ 3`. -/
theorem radSub_pow_p {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K) (hHZ : cT σ HZ = HZ)
    (hdet : IsUnit HZ.det) {g : GL (Idx m k) K} (hg : g ∈ radSub m σ hσ HZ hHZ hdet) : g ^ p = 1 := by
  obtain ⟨X, C, -, hgX⟩ := hg
  by_cases hne : IsEmpty (Idx m k)
  · ext i
    exact (hne.false i).elim
  rw [not_isEmpty_iff] at hne
  have := hne
  set N : Matrix (Idx m k) (Idx m k) K := blk3 0 X C 0 0 (-(HZ⁻¹ * cT σ X)) 0 0 0 with hN
  have hgN : (g : Matrix (Idx m k) (Idx m k) K) = 1 + N := by
    rw [hgX]
    ext x y
    rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
      simp [radCMat, hN, Matrix.one_apply]
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, pow_succ, pow_one, hN, blk3_mul, blk3_mul]
    rw [show (0 : Matrix (Idx m k) (Idx m k) K) = blk3 0 0 0 0 0 0 0 0 0 by
      unfold blk3; simp]
    refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  ext1
  rw [Units.val_pow_eq_pow_val, hgN, add_pow_char_of_commute p (Commute.one_left N), one_pow,
    Units.val_one]
  have : N ^ p = 0 := by
    rw [show p = 3 + (p - 3) by omega, pow_add, hN3, zero_mul]
  rw [this, add_zero]

theorem radSub_isPGroup {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (HZ : Matrix (Fin k) (Fin k) K) (hHZ : cT σ HZ = HZ)
    (hdet : IsUnit HZ.det) : IsPGroup p (radSub m σ hσ HZ hHZ hdet) := fun g =>
  ⟨1, by rw [pow_one]; exact Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one]; exact radSub_pow_p hp σ hσ HZ hHZ hdet g.2)⟩

end GroupIso.Classical.P6Unit
