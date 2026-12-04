import GroupIso.Classical.W5HomRange.Coord
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Test elements of `SL_n(K)` and their basic modules

Helpers for the special linear case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

* `tw p r d g`: the matrix of `g` on the basic module `V^{[r]}` (`d = false`) or its dual.
* The sign elements `sGL x y = diag(…, -1 (x), …, -1 (y), …)`, the signed swaps `wGL x y`
  (`e_x ↦ e_y ↦ -e_x`) and the transvections `tGL x y c = 1 + c E_{xy}`, all in `SL_n(K)`.
  Sign elements and signed swaps act by themselves on every basic module (their entries are
  `0, ±1`, and they are orthogonal); a transvection acts by `1 + c^{p^r} E_{xy}` on `V^{[r]}` and
  by `1 - c^{p^r} E_{yx}` on its dual.
* The row and column sums of these matrices against a function, for the coordinate equations.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ}

section Tw

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The matrix of `g` on `V^{[r]}` or its dual. -/
noncomputable abbrev tw (r : ℕ) (d : Bool) (g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

theorem twistHom_val (r : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := rfl

theorem tw_false (r : ℕ) (g : GL (Fin n) K) :
    tw p r false g = (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := by
  simp [tw, twistDualHom, twistHom_val]

theorem tw_true (r : ℕ) (g : GL (Fin n) K) :
    tw p r true g = (Units.val (twistHom p n r g)⁻¹)ᵀ := by
  simp only [tw, twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
  rfl

/-- An element with Frobenius-fixed entries and `g⁻¹ = gᵀ` acts by itself on every basic
module. -/
theorem tw_fixed (r : ℕ) (d : Bool) (g : GL (Fin n) K)
    (hfix : ∀ i j, iterateFrobenius K p r ((g : Matrix (Fin n) (Fin n) K) i j) =
      (g : Matrix (Fin n) (Fin n) K) i j)
    (horth : Units.val g⁻¹ = (g : Matrix (Fin n) (Fin n) K)ᵀ) :
    tw p r d g = g := by
  have htw : twistHom p n r g = g := Units.ext (by ext i j; rw [twistHom_val]; exact hfix i j)
  cases d with
  | false => rw [tw_false]; ext i j; exact hfix i j
  | true => rw [tw_true, htw, horth, Matrix.transpose_transpose]

theorem frob_neg_one (r : ℕ) : iterateFrobenius K p r (-1) = -1 := by
  rw [map_neg, map_one]

end Tw

/-! ## Transvections -/

section Trans

/-- The transvection `1 + c E_{xy}` in `GL`. -/
noncomputable def tGL {x y : Fin n} (hxy : x ≠ y) (c : K) : GL (Fin n) K :=
  ⟨transvection x y c, transvection x y (-c),
    by rw [transvection_mul_transvection_same x y hxy, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same x y hxy, neg_add_cancel, transvection_zero]⟩

theorem tGL_val {x y : Fin n} (hxy : x ≠ y) (c : K) :
    ((tGL hxy c : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = transvection x y c := rfl

theorem tGL_inv_val {x y : Fin n} (hxy : x ≠ y) (c : K) :
    Units.val (tGL hxy c)⁻¹ = transvection x y (-c) := rfl

theorem tGL_mem {x y : Fin n} (hxy : x ≠ y) (c : K) : tGL hxy c ∈ slG K n := by
  change Matrix.GeneralLinearGroup.det (tGL hxy c) = 1
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, tGL_val, det_transvection_of_ne x y hxy]

theorem transvection_transpose (x y : Fin n) (c : K) :
    (transvection x y c)ᵀ = transvection y x c := by
  rw [transvection, transvection, transpose_add, transpose_one, transpose_single]

theorem transvection_apply (u v : Fin n) (e : K) (i j : Fin n) :
    transvection u v e i j = (if i = j then 1 else 0) + (if u = i ∧ v = j then e else 0) := by
  rw [transvection, Matrix.add_apply, Matrix.one_apply]; rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tw_tGL (r : ℕ) (d : Bool) {x y : Fin n} (hxy : x ≠ y) (c : K) :
    tw p r d (tGL hxy c) = if d then transvection y x (-iterateFrobenius K p r c)
      else transvection x y (iterateFrobenius K p r c) := by
  have hmap : (transvection x y c).map (iterateFrobenius K p r) =
      transvection x y (iterateFrobenius K p r c) := by
    ext i j
    rw [map_apply, transvection_apply, transvection_apply]
    split_ifs <;> simp
  cases d with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, tw_false, tGL_val, hmap]
  | true =>
    simp only [↓reduceIte, tw_true]
    have : twistHom p n r (tGL hxy c) = tGL hxy (iterateFrobenius K p r c) :=
      Units.ext (by rw [twistHom_val, tGL_val, tGL_val, hmap])
    rw [this, tGL_inv_val, transvection_transpose]

/-- Row sums of a transvection. -/
theorem sum_transvection_row (u v : Fin n) (e : K) (f : Fin n → K) (i : Fin n) :
    ∑ i', transvection u v e i i' * f i' = f i + if i = u then e * f v else 0 := by
  simp only [transvection_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : i = u
  · subst h; simp [Finset.sum_ite_eq]
  · simp [h, Ne.symm h]

/-- Column sums of a transvection. -/
theorem sum_transvection_col (u v : Fin n) (e : K) (f : Fin n → K) (a : Fin n) :
    ∑ a', transvection u v e a' a * f a' = f a + if a = v then e * f u else 0 := by
  simp only [transvection_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : a = v
  · subst h; simp
  · simp [h, Ne.symm h]

end Trans

/-! ## Sign elements -/

section Sign

/-- The signs `-1` at `x` and at `y`. -/
def sgn (x y : Fin n) (i : Fin n) : K := (if i = x then -1 else 1) * (if i = y then -1 else 1)

theorem sgn_mul_self (x y i : Fin n) : sgn (K := K) x y i * sgn x y i = 1 := by
  unfold sgn; split_ifs <;> ring

/-- The sign element `diag(sgn x y)`. -/
noncomputable def sGL (x y : Fin n) : GL (Fin n) K :=
  ⟨diagonal (sgn x y), diagonal (sgn x y),
    by rw [diagonal_mul_diagonal]; simp [sgn_mul_self],
    by rw [diagonal_mul_diagonal]; simp [sgn_mul_self]⟩

theorem sGL_val (x y : Fin n) :
    ((sGL x y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal (sgn x y) := rfl

theorem sGL_mem (x y : Fin n) : sGL (K := K) x y ∈ slG K n := by
  change Matrix.GeneralLinearGroup.det (sGL x y) = 1
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, sGL_val, det_diagonal, sgn,
    Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, Units.val_one]
  norm_num

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tw_sGL (r : ℕ) (d : Bool) (x y : Fin n) :
    tw p r d (sGL x y) = diagonal (sgn (K := K) x y) := by
  rw [tw_fixed p r d _ (fun i j => ?_) ?_, sGL_val]
  · change diagonal (sgn x y) = (diagonal (sgn x y))ᵀ
    rw [diagonal_transpose]
  · rw [sGL_val, diagonal_apply]
    split_ifs
    · unfold sgn; split_ifs <;> simp [frob_neg_one]
    · simp

theorem sum_diagonal_row (s f : Fin n → K) (i : Fin n) :
    ∑ i', diagonal s i i' * f i' = s i * f i := by
  simp [diagonal_apply, Finset.sum_ite_eq]

theorem sum_diagonal_col (s f : Fin n → K) (a : Fin n) :
    ∑ a', diagonal s a' a * f a' = s a * f a := by
  simp [diagonal_apply, Finset.sum_ite_eq']

end Sign

/-! ## Signed swaps -/

section Swap

/-- The signed swap `e_x ↦ e_y`, `e_y ↦ -e_x`. -/
def wMat (x y : Fin n) : Matrix (Fin n) (Fin n) K := of fun i j =>
  if j = x then (if i = y then 1 else 0) else if j = y then (if i = x then -1 else 0)
    else (if i = j then 1 else 0)

theorem sum_wMat_row {x y : Fin n} (hxy : x ≠ y) (f : Fin n → K) (i : Fin n) :
    ∑ i', wMat x y i i' * f i' = if i = x then -f y else if i = y then f x else f i := by
  have : ∀ i', wMat (K := K) x y i i' * f i' =
      (if i' = x ∧ i = y then f i' else 0) + (if i' = y ∧ i = x then -f i' else 0) +
        (if i' ≠ x ∧ i' ≠ y ∧ i = i' then f i' else 0) := fun i' => by
    simp only [wMat, of_apply]
    by_cases h1 : i' = x
    · subst h1; simp [hxy]
    · by_cases h2 : i' = y
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [this, Finset.sum_add_distrib]
  by_cases hx : i = x
  · subst hx
    simp [hxy, Finset.sum_ite_eq']
    exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun hb => (hb.1 hb.2.2.symm).elim
  · by_cases hy : i = y
    · subst hy
      simp [hx, Finset.sum_ite_eq']
      exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun hb => (hb.2.1 hb.2.2.symm).elim
    · simp only [hx, hy, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [hx, hy]
      · intro b _ hb; simp [Ne.symm hb]
      · simp

theorem sum_wMat_col {x y : Fin n} (hxy : x ≠ y) (f : Fin n → K) (a : Fin n) :
    ∑ a', wMat x y a' a * f a' = if a = x then f y else if a = y then -f x else f a := by
  by_cases hx : a = x
  · subst hx
    simp only [wMat, of_apply, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
  · by_cases hy : a = y
    · subst hy
      simp [wMat, hx, Finset.sum_ite_eq']
    · simp only [wMat, of_apply, hx, hy, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]

theorem wMat_mul {x y : Fin n} (hxy : x ≠ y) : wMat (K := K) x y * wMat y x = 1 := by
  ext i j
  rw [Matrix.one_apply, Matrix.mul_apply, sum_wMat_row hxy (fun k => wMat y x k j)]
  simp only [wMat, of_apply]
  split_ifs <;> simp_all

/-- The signed swap in `GL`. -/
noncomputable def wGL {x y : Fin n} (hxy : x ≠ y) : GL (Fin n) K :=
  ⟨wMat x y, wMat y x, wMat_mul hxy, wMat_mul (Ne.symm hxy)⟩

theorem wGL_val {x y : Fin n} (hxy : x ≠ y) :
    ((wGL hxy : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = wMat x y := rfl

theorem wMat_transpose {x y : Fin n} (hxy : x ≠ y) : (wMat (K := K) x y)ᵀ = wMat y x := by
  ext i j
  simp only [wMat, transpose_apply, of_apply]
  split_ifs <;> subst_vars <;> first | rfl | (exfalso; tauto)

theorem wMat_eq_perm {x y : Fin n} (hxy : x ≠ y) :
    wMat (K := K) x y =
      (Equiv.swap x y).permMatrix K * diagonal (fun j => if j = y then -1 else 1) := by
  ext i j
  simp only [wMat, of_apply, mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | (exfalso; tauto) | simp

theorem wGL_mem {x y : Fin n} (hxy : x ≠ y) : wGL (K := K) hxy ∈ slG K n := by
  change Matrix.GeneralLinearGroup.det (wGL hxy) = 1
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, wGL_val, wMat_eq_perm hxy, det_mul,
    det_permutation, det_diagonal, Equiv.Perm.sign_swap hxy, Finset.prod_ite_eq']
  simp

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tw_wGL (r : ℕ) (d : Bool) {x y : Fin n} (hxy : x ≠ y) :
    tw p r d (wGL hxy) = wMat (K := K) x y := by
  rw [tw_fixed p r d _ (fun i j => ?_) ?_, wGL_val]
  · change wMat y x = (wMat x y)ᵀ
    rw [wMat_transpose hxy]
  · rw [wGL_val]
    simp only [wMat, of_apply]
    split_ifs <;> simp [frob_neg_one]

end Swap

end GroupIso.W5HomRange
