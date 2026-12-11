import GroupIso.MTC.Instances

/-!
# Quadratic forms through their coefficient matrices

Mathematical facts behind the quadratic step of `cor:form-tuples-char2`.
A quadratic form is `qf M = xᵗ M x = ∑_{i,j} M_{ij} x_i x_j` (the decoding `decQF`).

* `qf_polyComp`: `qf M ∘ A = qf (Aᵗ M A)`; in particular `qf M ∘ Lᵗ = qf (L M Lᵗ)`.
* `qf_eq_iff`: `qf M = qf M'` exactly when the polar matrices agree, `M + Mᵗ = M' + M'ᵗ`
  (`cor:form-tuples-char2`), and the diagonals agree. So the kernel of polarization is the space `𝒟`
  of diagonal forms (`cor:form-tuples-char2`), with coordinates the diagonal entries.
* `diag_conj_sub`: if `M + Mᵗ = M' + M'ᵗ`, then the diagonals of `U M Uᵗ` and `U M' Uᵗ` differ by
  `U^{(2)}` applied to the difference of the diagonals of `M` and `M'`, where `U^{(2)}` squares
  every entry (`cor:form-tuples-char2`).
-/

namespace GroupIso.W5MTC

open Matrix MvPolynomial GroupIso.MTC

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The quadratic form `xᵗ M x`. -/
noncomputable def qf (M : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ i, ∑ j, C (M i j) * X i * X j

theorem decQF_eq (dec : FElt → K) (Mt : FMat) : decQF dec n Mt = qf (decMat dec n n Mt) := rfl

/-- `qf M ∘ A = qf (Aᵗ M A)`. -/
theorem qf_polyComp (M A : Matrix (Fin n) (Fin n) K) : polyComp (qf M) A = qf (Aᵀ * M * A) := by
  have h1 : polyComp (qf M) A = ∑ i, ∑ j, C (M i j) * (∑ k, C (A i k) * X k) *
      (∑ l, C (A j l) * (X l : MvPolynomial (Fin n) K)) := by
    simp only [qf, polyComp, map_sum, map_mul, bind₁_C_right, bind₁_X_right]
  have h2 : qf (Aᵀ * M * A) = ∑ k, ∑ l, ∑ i, ∑ j,
      C (A i k * M i j * A j l) * X k * (X l : MvPolynomial (Fin n) K) := by
    simp only [qf, Matrix.mul_apply, Matrix.transpose_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [h1, h2]
  have e : ∀ i j : Fin n, C (M i j) * (∑ k, C (A i k) * X k) *
      (∑ l, C (A j l) * (X l : MvPolynomial (Fin n) K)) =
      ∑ k, ∑ l, C (A i k * M i j * A j l) * X k * X l := by
    intro i j
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul]; ring
  simp only [e]
  calc _ = ∑ i, ∑ k, ∑ j, ∑ l, C (A i k * M i j * A j l) * X k * (X l : MvPolynomial (Fin n) K) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, C (A i k * M i j * A j l) * X k * (X l : MvPolynomial (Fin n) K) :=
        Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, C (A i k * M i j * A j l) * X k * (X l : MvPolynomial (Fin n) K) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Splitting a double sum over `Fin n` into the diagonal and the pairs `i < j`. -/
theorem sum_sum_split {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have h : ∀ i j, f i j = (if i < j then f i j else 0) + (if i = j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then f j i else 0) := Finset.sum_comm
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]; simp
  conv_lhs => rw [show (∑ i, ∑ j, f i j) = ∑ i, ∑ j, ((if i < j then f i j else 0) +
    (if i = j then f i j else 0) + (if j < i then f i j else 0)) from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib, h2, h3]
  rw [add_comm (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0)]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `qf M` as a sum over the diagonal and the pairs `i < j`, with the polar coefficients. -/
theorem qf_split (M : Matrix (Fin n) (Fin n) K) :
    qf M = ∑ i, C (M i i) * X i * X i +
      ∑ i, ∑ j, if i < j then C (M i j + M j i) * X i * X j else 0 := by
  rw [qf, sum_sum_split]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_add]; ring
  · rfl

theorem coeff_C_X_X (a : K) (i j : Fin n) (m : Fin n →₀ ℕ) :
    (C a * X i * X j).coeff m = if Finsupp.single i 1 + Finsupp.single j 1 = m then a else 0 := by
  rw [mul_assoc, X, X, monomial_mul_monomial, coeff_C_mul, coeff_monomial, one_mul]
  split_ifs <;> simp

theorem single_add_single_iff {i j k l : Fin n} :
    Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single k 1 + Finsupp.single l 1 ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (by norm_num)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem coeff_offdiag (c : Fin n → Fin n → K) {k l : Fin n} (hkl : k < l) :
    (∑ i, ∑ j, if i < j then C (c i j) * X i * X j else (0 : MvPolynomial (Fin n) K)).coeff
      (Finsupp.single k 1 + Finsupp.single l 1) = c k l := by
  have hterm : ∀ i j : Fin n, (if i < j then C (c i j) * X i * X j else
      (0 : MvPolynomial (Fin n) K)).coeff (Finsupp.single k 1 + Finsupp.single l 1) =
      if i = k then (if j = l then c k l else 0) else 0 := by
    intro i j
    by_cases hij : i < j
    · rw [ite_eq_left hij, coeff_C_X_X]
      by_cases h : Finsupp.single i 1 + Finsupp.single j 1 =
          Finsupp.single k 1 + Finsupp.single l 1
      · rw [ite_eq_left h]
        rcases single_add_single_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · exact absurd (hij.trans hkl) (lt_irrefl _)
      · rw [ite_eq_right h]
        by_cases hi : i = k
        · by_cases hj : j = l
          · exact absurd (single_add_single_iff.2 (Or.inl ⟨hi, hj⟩)) h
          · simp [hi, hj]
        · simp [hi]
    · rw [ite_eq_right hij]
      by_cases hi : i = k
      · by_cases hj : j = l
        · subst hi hj; exact absurd hkl hij
        · simp [hi, hj]
      · simp [hi]
  rw [coeff_sum]
  simp only [coeff_sum, hterm]
  simp

theorem coeff_diag_off (c : Fin n → Fin n → K) (k : Fin n) :
    (∑ i, ∑ j, if i < j then C (c i j) * X i * X j else (0 : MvPolynomial (Fin n) K)).coeff
      (Finsupp.single k 1 + Finsupp.single k 1) = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, coeff_C_X_X, ite_eq_right]
    rw [single_add_single_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact lt_irrefl _ hij
  · rw [ite_eq_right hij]; rfl

theorem coeff_diag (c : Fin n → K) (k l : Fin n) :
    (∑ i, C (c i) * X i * (X i : MvPolynomial (Fin n) K)).coeff
      (Finsupp.single k 1 + Finsupp.single l 1) = if k = l then c k else 0 := by
  rw [coeff_sum]
  simp only [coeff_C_X_X, single_add_single_iff]
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hkl rfl

/-- The coefficient of `x_k x_l` (`k < l`) in `qf M` is the polar entry `M_{kl} + M_{lk}`. -/
theorem coeff_qf_lt (M : Matrix (Fin n) (Fin n) K) {k l : Fin n} (hkl : k < l) :
    (qf M).coeff (Finsupp.single k 1 + Finsupp.single l 1) = M k l + M l k := by
  rw [qf_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_diag, ite_eq_right hkl.ne,
    zero_add]
  exact coeff_offdiag (fun i j => M i j + M j i) hkl

/-- The coefficient of `x_k²` in `qf M` is `M_{kk}`. -/
theorem coeff_qf_diag (M : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    (qf M).coeff (Finsupp.single k 1 + Finsupp.single k 1) = M k k := by
  rw [qf_split, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_diag, ite_eq_left rfl,
    coeff_diag_off (fun i j => M i j + M j i), add_zero]

/-- **Quadratic forms through their matrices.** `qf M = qf M'` exactly when the polar matrices
`M + Mᵗ` and `M' + M'ᵗ` agree and the diagonals agree. -/
theorem qf_eq_iff (M M' : Matrix (Fin n) (Fin n) K) :
    qf M = qf M' ↔ M + Mᵀ = M' + M'ᵀ ∧ ∀ i, M i i = M' i i := by
  constructor
  · intro h
    have hd : ∀ i, M i i = M' i i := fun i => by
      rw [← coeff_qf_diag M i, ← coeff_qf_diag M' i, h]
    refine ⟨?_, hd⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [← coeff_qf_lt M hij, ← coeff_qf_lt M' hij, h]
    · rw [hd]
    · rw [add_comm, add_comm (M' i j), ← coeff_qf_lt M hij, ← coeff_qf_lt M' hij, h]
  · rintro ⟨hP, hd⟩
    rw [qf_split, qf_split]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hd]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun hP i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply] at this
      rw [this]

/-- The polar matrix of a congruent matrix. -/
theorem polar_conj (U M : Matrix (Fin n) (Fin n) K) :
    U * M * Uᵀ + (U * M * Uᵀ)ᵀ = U * (M + Mᵀ) * Uᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc U Mᵀ]

/-- The diagonal entry `(U M Uᵗ)_{ll}`. -/
theorem conj_diag (U M : Matrix (Fin n) (Fin n) K) (l : Fin n) :
    (U * M * Uᵀ) l l = ∑ k, ∑ k', U l k * M k k' * U l k' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The diagonal under congruence.** If `M + Mᵗ = M' + M'ᵗ`, then
`(U M Uᵗ)_{ll} - (U M' Uᵗ)_{ll} = ∑_k U_{lk}² (M_{kk} - M'_{kk})`. -/
theorem diag_conj_sub {M M' : Matrix (Fin n) (Fin n) K} (hP : M + Mᵀ = M' + M'ᵀ)
    (U : Matrix (Fin n) (Fin n) K) (l : Fin n) :
    (U * M * Uᵀ) l l - (U * M' * Uᵀ) l l = ∑ k, U l k ^ 2 * (M k k - M' k k) := by
  rw [conj_diag, conj_diag, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [sum_sum_split]
  have hz : ∀ i j : Fin n, (U l i * M i j * U l j - U l i * M' i j * U l j) +
      (U l j * M j i * U l i - U l j * M' j i * U l i) = 0 := by
    intro i j
    have := congrFun (congrFun hP i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at this
    linear_combination U l i * U l j * this
  simp only [hz, ite_self, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => by ring

end GroupIso.W5MTC
