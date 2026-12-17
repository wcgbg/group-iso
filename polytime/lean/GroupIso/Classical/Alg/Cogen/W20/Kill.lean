import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Pi

/-!
# No natural, dual or trivial submodules in the twisted squares

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. Over a field `K`, let `T_{ij} = 1 + E_{ij}` (`i ≠ j`) be the elementary
transvections (entries in the prime field, so fixed by every Frobenius twist). On
`Mat(n, K)` with `X ↦ T X Tᵀ` (the twisted squares `V ⊗ V^{[j]}` and `V^* ⊗ V^{*[j]}` of
`SL_n(K)`, restricted to the transvections):

* `fixed_eq_zero`: no nonzero matrix is fixed by all `T_{ij}` (`n ≥ 4`): there are no fixed
  vectors;
* `hom_eq_zero`: an additive map `φ : K^n → Mat(n, K)` with `φ(T v) = T φ(v) Tᵀ` (a map from the
  natural module) or `φ(T v) = T' φ(v) T'ᵀ` with `T' = T_{ji}` (a map from the dual module) is
  zero (`n ≥ 4`).

So the images of the trivial line, of the natural module and of its dual in a twisted square are
zero, also over `F_2` after restriction of scalars (the maps are only assumed additive). The
argument: `φ(λ e_k)` is fixed by the transvections fixing `e_k`, which forces it to be a multiple of
`E_{kk}` (resp. zero); comparing `φ(λ e_k + λ e_{k'}) = T_{k'k} φ(λ e_k) T_{k'k}ᵀ` with the sum
gives zero.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The elementary transvection `1 + E_{ij}`. -/
def trv (i j : Fin n) : Matrix (Fin n) (Fin n) K := 1 + Matrix.single i j 1

theorem trv_conj_apply_left (Y : Matrix (Fin n) (Fin n) K) {i j : Fin n} (_hij : i ≠ j) {k : Fin n}
    (hk : k ≠ i) : (trv i j * Y * (trv i j)ᵀ : Matrix (Fin n) (Fin n) K) i k = Y i k + Y j k := by
  simp only [trv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, Matrix.add_apply]
  have h1 : (Y * Matrix.single j i (1 : K)) i k = 0 := by
    simp [Matrix.mul_apply, Ne.symm hk]
  have h2 : (Matrix.single i j (1 : K) * Y * Matrix.single j i 1 : Matrix (Fin n) (Fin n) K) i k =
      0 := by
    simp [Matrix.mul_apply, Ne.symm hk]
  have h3 : (Matrix.single i j (1 : K) * Y) i k = Y j k := by
    simp [Matrix.mul_apply, Matrix.single_apply]
  rw [h1, h2, h3, add_zero, add_zero]

theorem trv_conj_apply_right (Y : Matrix (Fin n) (Fin n) K) {i j : Fin n} (_hij : i ≠ j) {m : Fin n}
    (hm : m ≠ i) : (trv i j * Y * (trv i j)ᵀ : Matrix (Fin n) (Fin n) K) m i = Y m i + Y m j := by
  simp only [trv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, Matrix.add_apply]
  have h1 : (Matrix.single i j (1 : K) * Y) m i = 0 := by
    simp [Matrix.mul_apply, Ne.symm hm]
  have h2 : (Matrix.single i j (1 : K) * Y * Matrix.single j i 1 : Matrix (Fin n) (Fin n) K) m i =
      0 := by
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hm]
  have h3 : (Y * Matrix.single j i (1 : K)) m i = Y m j := by
    simp [Matrix.mul_apply, Matrix.single_apply]
  rw [h1, h2, h3, add_zero, add_zero]

/-- A matrix fixed by `T_{ij}` has row `j` zero outside column `i`. -/
theorem row_zero_of_fixed {Y : Matrix (Fin n) (Fin n) K} {i j : Fin n} (hij : i ≠ j)
    (h : trv i j * Y * (trv i j)ᵀ = Y) {k : Fin n} (hk : k ≠ i) : Y j k = 0 := by
  have := trv_conj_apply_left Y hij hk
  rw [h] at this
  exact (add_eq_left.1 this.symm)

/-- A matrix fixed by `T_{ij}` has column `j` zero outside row `i`. -/
theorem col_zero_of_fixed {Y : Matrix (Fin n) (Fin n) K} {i j : Fin n} (hij : i ≠ j)
    (h : trv i j * Y * (trv i j)ᵀ = Y) {m : Fin n} (hm : m ≠ i) : Y m j = 0 := by
  have := trv_conj_apply_right Y hij hm
  rw [h] at this
  exact (add_eq_left.1 this.symm)

/-- Some index outside three given ones (`n ≥ 4`). -/
theorem exists_ne3 (hn : 4 ≤ n) (a b c : Fin n) : ∃ i : Fin n, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)) ⊆ {a, b, c} := fun i _ => by
    by_cases ha : i = a
    · simp [ha]
    by_cases hb : i = b
    · simp [hb]
    simp [h i ha hb]
  have h1 := Finset.card_le_card this
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_le_three (a := a) (b := b) (c := c)
  omega

/-- **No fixed vectors** (`n ≥ 4`). -/
theorem fixed_eq_zero (hn : 4 ≤ n) {Y : Matrix (Fin n) (Fin n) K}
    (h : ∀ i j : Fin n, i ≠ j → trv i j * Y * (trv i j)ᵀ = Y) : Y = 0 := by
  ext j k
  obtain ⟨i, hij, hik, -⟩ := exists_ne3 hn j k k
  exact row_zero_of_fixed hij (h i j hij) (Ne.symm hik)

theorem trv_mulVec_single_of_ne {i j k : Fin n} (hjk : j ≠ k) (c : K) :
    trv i j *ᵥ Pi.single k c = Pi.single k c := by
  ext x
  simp only [trv, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  rw [add_eq_left]
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, hjk]

theorem trv_mulVec_single_self {i k : Fin n} (hik : i ≠ k) (c : K) :
    trv i k *ᵥ Pi.single k c = Pi.single k c + Pi.single i c := by
  ext x
  simp only [trv, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  by_cases hx : x = i
  · subst hx; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hx, Ne.symm hx]

/-- **No maps from the natural module or its dual** (`n ≥ 4`): an additive map
`φ : K^n → Mat(n, K)` with `φ(T_{ij} v) = T' φ(v) T'ᵀ` for all transvections, where `T' = T_{ij}`
(`σ = false`, the natural module) or `T' = T_{ji}` (`σ = true`, the dual), is zero. -/
theorem hom_eq_zero (hn : 4 ≤ n) (σ : Bool) (φ : (Fin n → K) →+ Matrix (Fin n) (Fin n) K)
    (h : ∀ i j : Fin n, i ≠ j → ∀ v, φ (trv i j *ᵥ v) =
      (if σ then trv j i else trv i j) * φ v * (if σ then trv j i else trv i j)ᵀ) : φ = 0 := by
  -- the values on the multiples of the basis vectors
  have hfix : ∀ (k : Fin n) (c : K) (i j : Fin n), i ≠ j → j ≠ k →
      (if σ then trv j i else trv i j) * φ (Pi.single k c) *
        (if σ then trv j i else trv i j)ᵀ = φ (Pi.single k c) := by
    intro k c i j hij hjk
    rw [← h i j hij, trv_mulVec_single_of_ne hjk]
  have hbasis : ∀ (k : Fin n) (c : K), φ (Pi.single k c) = 0 := by
    cases σ
    · -- natural module: first `φ(c e_k)` is supported on `(k, k)`
      have hsupp : ∀ (k : Fin n) (c : K) (a b : Fin n), (a ≠ k ∨ b ≠ k) →
          φ (Pi.single k c) a b = 0 := by
        intro k c a b hab
        rcases hab with ha | hb
        · obtain ⟨i, hia, hib, -⟩ := exists_ne3 hn a b b
          exact row_zero_of_fixed hia (by simpa using hfix k c i a hia ha) (Ne.symm hib)
        · obtain ⟨i, hib, hia, -⟩ := exists_ne3 hn b a a
          exact col_zero_of_fixed hib (by simpa using hfix k c i b hib hb) (Ne.symm hia)
      intro k c
      obtain ⟨k', hk', -, -⟩ := exists_ne3 hn k k k
      have e := h k' k hk' (Pi.single k c)
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      rw [trv_mulVec_single_self hk', map_add] at e
      have e' := congrFun (congrFun e k') k
      rw [trv_conj_apply_left _ hk' (Ne.symm hk'), Matrix.add_apply,
        hsupp k c k' k (Or.inl hk'), hsupp k' c k' k (Or.inr (Ne.symm hk')), zero_add,
        zero_add] at e'
      ext a b
      by_cases ha : a = k
      · by_cases hb : b = k
        · subst ha hb; simpa using e'.symm
        · exact hsupp k c a b (Or.inr hb)
      · exact hsupp k c a b (Or.inl ha)
    · -- dual module: every entry vanishes
      intro k c
      ext a m
      obtain ⟨j, hjk, hja, hjm⟩ := exists_ne3 hn k a m
      exact row_zero_of_fixed hja (by simpa using hfix k c a j (Ne.symm hja) hjk) (Ne.symm hjm)
  refine AddMonoidHom.ext fun v => ?_
  have hv : v = ∑ k, Pi.single k (v k) := (Finset.univ_sum_single v).symm
  rw [hv, map_sum]
  simp [hbasis]

end GroupIso.W20CogenSL
