import GroupIso.Classical.OddCharBase
import Mathlib.FieldTheory.Finite.Basic

/-!
# Torus averages of a root element (helper for `family:binary-adjoint`)

`family:binary-adjoint` (the coefficient fields of `family:binary-adjoint`). In characteristic `2` the
four-term identity of `P6bOddImg.root_four` vanishes, so the scalar multiples of the sandwich
`X ↦ N X N` are obtained from a torus instead. Let `D = diag(d)` with `d_m² ≠ d_{i₀} d_{i₁}` for
every `m`, and `E = E_{i₀ i₁}`. Then
`Σ_{k < q - 1} D^k ((1 + s E) (D^k X D^{-k}) (1 - s E) - D^k X D^{-k}) D^{-k} = s² E X E`
(`avg_diag`): the two first-order terms are `s E X diag(Σ_k (d_{i₀} d_{i₁} / d_j²)^k)` and
`s diag(Σ_k (d_i² / (d_{i₀} d_{i₁}))^k) X E`, and every such geometric sum over the full group
`K^×` vanishes (`geom_card_sub_one`), while the second-order term is constant in `k` and
`q - 1 = -1` in `K`. `avg_conj` is the same identity after a change of basis `P`.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- A geometric sum over the full group `K^×` of a nontrivial element vanishes. -/
theorem geom_card_sub_one (μ : Kˣ) (hμ : μ ≠ 1) :
    ∑ k ∈ Finset.range (Fintype.card K - 1), (μ : K) ^ k = 0 := by
  have h1 : (μ : K) ≠ 1 := fun h => hμ (Units.ext h)
  rw [geom_sum_eq h1, FiniteField.pow_card_sub_one_eq_one _ μ.ne_zero, sub_self, zero_div]

theorem cast_card_sub_one : ((Fintype.card K - 1 : ℕ) : K) = -1 := by
  rw [Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]

omit [Fintype K] in
theorem single_mul_apply' (i0 i1 : Fin n) (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (single i0 i1 (1 : K) * Y) i j = if i = i0 then Y i1 j else 0 := by
  by_cases h : i = i0
  · subst h; simp
  · simp [single_mul_apply_of_ne _ _ _ _ _ h, h]

omit [Fintype K] in
theorem mul_single_apply' (i0 i1 : Fin n) (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (Y * single i0 i1 (1 : K)) i j = if j = i1 then Y i i0 else 0 := by
  by_cases h : j = i1
  · subst h; simp
  · simp [mul_single_apply_of_ne _ _ _ _ _ h, h]

omit [Fintype K] in
/-- Conjugation by a root element, expanded. -/
theorem root_conj_expand (N Y : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) (s : K) :
    (1 + s • N) * Y * (1 + (-s) • N) - Y = s • (N * Y) - s • (Y * N) - (s * s) • (N * Y * N) := by
  have _ := hN
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]
  module

/-- **The torus average of a root element, diagonal case.** See the module docstring. -/
theorem avg_diag (d : Fin n → Kˣ) {i0 i1 : Fin n} (h01 : i0 ≠ i1)
    (hsq : ∀ m, d m * d m ≠ d i0 * d i1) (s : K) (X : Matrix (Fin n) (Fin n) K) :
    ∑ k ∈ Finset.range (Fintype.card K - 1),
      diagonal (fun i => ((d i ^ k : Kˣ) : K)) *
        ((1 + s • single i0 i1 1) *
            (diagonal (fun i => ((d i ^ k : Kˣ) : K)) * X *
              diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K))) * (1 + (-s) • single i0 i1 1) -
          diagonal (fun i => ((d i ^ k : Kˣ) : K)) * X *
            diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K))) *
        diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K)) =
      (s * s) • (single i0 i1 1 * X * single i0 i1 1) := by
  have hN : single i0 i1 (1 : K) * single i0 i1 1 = 0 := single_mul_single_of_ne 1 i0 i1 i0 h01.symm 1
  -- the two geometric ratios
  set μ : Fin n → Kˣ := fun j => d i0 * d i1 * (d j)⁻¹ * (d j)⁻¹
  set ν : Fin n → Kˣ := fun i => d i * d i * (d i0)⁻¹ * (d i1)⁻¹
  have hμ : ∀ j, μ j ≠ 1 := fun j h => hsq j (by
    simp only [μ] at h
    rw [mul_assoc (d i0 * d i1), ← mul_inv, mul_inv_eq_one] at h
    exact h.symm)
  have hν : ∀ i, ν i ≠ 1 := fun i h => hsq i (by
    simp only [ν] at h
    rw [mul_assoc (d i * d i), ← mul_inv, mul_inv_eq_one] at h
    exact h)
  have hterm : ∀ k (i j : Fin n),
      ((diagonal (fun i => ((d i ^ k : Kˣ) : K)) *
        ((1 + s • single i0 i1 1) *
            (diagonal (fun i => ((d i ^ k : Kˣ) : K)) * X *
              diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K))) * (1 + (-s) • single i0 i1 1) -
          diagonal (fun i => ((d i ^ k : Kˣ) : K)) * X *
            diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K))) *
        diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K))) : Matrix (Fin n) (Fin n) K) i j =
      s * (if i = i0 then ((μ j : K) ^ k) * X i1 j else 0) -
        s * (if j = i1 then ((ν i : K) ^ k) * X i i0 else 0) -
        s * s * (if i = i0 ∧ j = i1 then X i1 i0 else 0) := by
    intro k i j
    rw [root_conj_expand _ _ hN, mul_diagonal, diagonal_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, single_mul_apply', mul_single_apply',
      diagonal_mul, mul_diagonal]
    by_cases hi : i = i0 <;> by_cases hj : j = i1
    · subst hi hj
      simp only [ite_true, and_self, μ, ν, Units.val_mul, mul_pow, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, inv_pow]
      field_simp
    · subst hi
      simp only [ite_true, hj, ite_false, and_false, μ, Units.val_mul, mul_pow,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
      field_simp
      ring
    · subst hj
      simp only [ite_true, hi, ite_false, false_and, ν, Units.val_mul, mul_pow,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
      field_simp
      ring
    · simp only [hi, hj, ite_false, and_false, mul_zero, sub_zero, zero_mul]
  ext i j
  rw [Matrix.sum_apply]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (Fintype.card K - 1),
      (if i = i0 then ((μ j : K) ^ k) * X i1 j else 0) = 0 := by
    split_ifs
    · rw [← Finset.sum_mul, geom_card_sub_one _ (hμ j), zero_mul]
    · simp
  have h2 : ∑ k ∈ Finset.range (Fintype.card K - 1),
      (if j = i1 then ((ν i : K) ^ k) * X i i0 else 0) = 0 := by
    split_ifs
    · rw [← Finset.sum_mul, geom_card_sub_one _ (hν i), zero_mul]
    · simp
  rw [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cast_card_sub_one,
    single_mul_mul_single, Matrix.smul_apply, single_apply, smul_eq_mul]
  simp only [mul_zero, sub_zero, zero_sub, one_mul, mul_one]
  by_cases h : i = i0 ∧ j = i1
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ite_false, show ¬(i0 = i ∧ i1 = j) from fun h' => h ⟨h'.1.symm, h'.2.symm⟩]
    ring

/-- **The torus average of a root element**, in the basis `P` (`P Pinv = Pinv P = 1`). -/
theorem avg_conj (Pm Pinv : Matrix (Fin n) (Fin n) K) (hPP : Pm * Pinv = 1) (hPP' : Pinv * Pm = 1)
    (d : Fin n → Kˣ) {i0 i1 : Fin n} (h01 : i0 ≠ i1) (hsq : ∀ m, d m * d m ≠ d i0 * d i1) (s : K)
    (X : Matrix (Fin n) (Fin n) K) :
    ∑ k ∈ Finset.range (Fintype.card K - 1),
      (Pm * diagonal (fun i => ((d i ^ k : Kˣ) : K)) * Pinv) *
        ((1 + s • (Pm * single i0 i1 1 * Pinv)) *
            ((Pm * diagonal (fun i => ((d i ^ k : Kˣ) : K)) * Pinv) * X *
              (Pm * diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K)) * Pinv)) *
            (1 + (-s) • (Pm * single i0 i1 1 * Pinv)) -
          (Pm * diagonal (fun i => ((d i ^ k : Kˣ) : K)) * Pinv) * X *
            (Pm * diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K)) * Pinv)) *
        (Pm * diagonal (fun i => (((d i ^ k)⁻¹ : Kˣ) : K)) * Pinv) =
      (s * s) • ((Pm * single i0 i1 1 * Pinv) * X * (Pm * single i0 i1 1 * Pinv)) := by
  have h := avg_diag d h01 hsq s (Pinv * X * Pm)
  have hc : ∀ Y : Matrix (Fin n) (Fin n) K, Pm * (Pinv * Y * Pm) * Pinv = Y := fun Y => by
    simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    rw [Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hone : (1 : Matrix (Fin n) (Fin n) K) = Pm * 1 * Pinv := by rw [Matrix.mul_one, hPP]
  have e := congrArg (fun Y => Pm * Y * Pinv) h
  simp only [Finset.mul_sum, Finset.sum_mul] at e
  convert e using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hPP_assoc hPP']
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
where
  hPP_assoc {A B : Matrix (Fin n) (Fin n) K} (h : A * B = 1) (C : Matrix (Fin n) (Fin n) K) :
      A * (B * C) = C := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

end GroupIso.W4AdjR
