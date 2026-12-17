import GroupIso.MatrixGroup.Nonalt.NonaltCrit
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination

/-!
# The special linear groups modulo their centres are not alternating

`sl_nonalt`: for `a ≥ 64`, `SL_a(K)/Z` is not alternating. With `s = ⌊a/2⌋`, the matrices
`1 + N`, `N` supported on the block of rows `< s` and columns `≥ s`, form an elementary abelian
subgroup of order `|K|^{s (a - s)}` (`slX`), and `1 + N` commutes with the transvection
`1 + E_{cr}` only if `N_{rc} = 0`.
-/

namespace GroupIso.Deg2.R2b

open Matrix

variable {K : Type*} [Field K] {a : ℕ}

/-- The block matrix `N_U`: `U (r, c - s)` at `(r, c)` for `r < s ≤ c`. -/
def slN (s : ℕ) (U : Fin s × Fin (a - s) → K) : Matrix (Fin a) (Fin a) K := fun r c =>
  if h : r.val < s ∧ s ≤ c.val then U (⟨r, h.1⟩, ⟨c - s, by omega⟩) else 0

theorem slN_add (s : ℕ) (U V : Fin s × Fin (a - s) → K) : slN s (U + V) = slN s U + slN s V := by
  ext r c; simp only [slN, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

theorem slN_zero (s : ℕ) : slN s (0 : Fin s × Fin (a - s) → K) = 0 := by
  ext r c; simp [slN]

theorem slN_mul (s : ℕ) (U V : Fin s × Fin (a - s) → K) : slN s U * slN s V = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [slN]
  split_ifs with h1 h2 <;> first | omega | simp

theorem slN_diag (s : ℕ) (U : Fin s × Fin (a - s) → K) (i : Fin a) : slN s U i i = 0 := by
  simp only [slN]
  split_ifs with h
  · omega
  · rfl

/-- `1 + N_U ∈ GL_a(K)`. -/
def slX (s : ℕ) (U : Fin s × Fin (a - s) → K) : GL (Fin a) K :=
  ⟨1 + slN s U, 1 - slN s U,
    by rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, slN_mul]; simp,
    by rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, slN_mul]; simp⟩

theorem slX_mul (s : ℕ) (U V : Fin s × Fin (a - s) → K) : slX s U * slX s V = slX s (U + V) := by
  ext1
  simp only [Units.val_mul, slX, slN_add]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, slN_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
  abel

theorem slX_zero (s : ℕ) : slX s (0 : Fin s × Fin (a - s) → K) = 1 := by
  ext1; simp [slX, slN_zero]

theorem det_slX (s : ℕ) (U : Fin s × Fin (a - s) → K) :
    ((slX s U : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1 := by
  have hT : (1 + slN s U : Matrix (Fin a) (Fin a) K).IsUpperTriangular := by
    intro i j hij
    simp only [id] at hij
    simp only [Matrix.add_apply, slN]
    rw [Matrix.one_apply_ne (ne_of_gt hij)]
    split_ifs with h
    · exact absurd hij (not_lt.2 (le_of_lt (Fin.lt_def.2 (lt_of_lt_of_le h.1 h.2))))
    · simp
  show (1 + slN s U).det = 1
  rw [Matrix.det_of_isUpperTriangular hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.one_apply_eq, slN]
  split_ifs with h
  · omega
  · simp

theorem sl_bound (a : ℕ) (ha : 64 ≤ a) : a ^ 2 + 2 ≤ 10 * (a / 2 * (a - a / 2)) := by
  rcases Nat.even_or_odd' a with ⟨s, rfl | rfl⟩
  · have h1 : 2 * s / 2 = s := by omega
    have h2 : 2 * s - s = s := by omega
    rw [h1, h2]; nlinarith
  · have h1 : (2 * s + 1) / 2 = s := by omega
    have h2 : 2 * s + 1 - s = s + 1 := by omega
    rw [h1, h2]; nlinarith

/-- **The special linear groups in dimension at least `64` are not alternating modulo their
centres.** -/
theorem sl_nonalt [Fintype K] {p f : ℕ} [Fact p.Prime] (hK : Fintype.card K = p ^ f)
    (hf1 : 1 ≤ f) (ha : 64 ≤ a) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1}) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  classical
  set s := a / 2 with hs
  have hmem : ∀ g : GL (Fin a) K, (g : Matrix (Fin a) (Fin a) K).det = 1 → g ∈ T := fun g hg => by
    rw [← SetLike.mem_coe, hT]; exact hg
  let ι : Multiplicative (Fin s × Fin (a - s) → K) →* T :=
    { toFun := fun U => ⟨slX s (Multiplicative.toAdd U), hmem _ (det_slX s _)⟩
      map_one' := by apply Subtype.ext; simp only [toAdd_one, slX_zero, OneMemClass.coe_one]
      map_mul' := fun U V => by
        apply Subtype.ext; simp only [toAdd_mul, Subgroup.coe_mul, slX_mul] }
  have hcard : Fintype.card (Fin s × Fin (a - s)) = s * (a - s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hs1 : 32 ≤ s := by omega
  have hs2 : s ≤ a - s := by omega
  have hb1 : 324 ≤ s * (a - s) := le_trans (by norm_num) (Nat.mul_le_mul hs1 (hs1.trans hs2))
  have hb2 : a ^ 2 + 2 ≤ 10 * (s * (a - s)) := sl_bound a ha
  refine nonalternating_of_embedding hK hf1 T ι (fun U hU => ?_) (by rw [hcard]; exact hb1)
    (by rw [hcard]; exact hb2)
  by_contra hne
  have hU0 : Multiplicative.toAdd U ≠ 0 := fun h => hne (by
    rw [← ofAdd_toAdd U, h, ofAdd_zero])
  obtain ⟨⟨i, j⟩, hUij⟩ : ∃ q, Multiplicative.toAdd U q ≠ 0 := by
    by_contra h
    push Not at h
    exact hU0 (funext h)
  let r : Fin a := ⟨i, by omega⟩
  let c : Fin a := ⟨s + j, by omega⟩
  have hrc : r ≠ c := fun h => by
    have := congrArg Fin.val h; simp only [r, c] at this; omega
  have hN : slN s (Multiplicative.toAdd U) r c = Multiplicative.toAdd U (i, j) := by
    have hrc' : r.val < s ∧ s ≤ c.val := ⟨i.2, by simp [c]⟩
    simp only [slN, hrc', and_self, dite_true]
    exact congrArg (Multiplicative.toAdd U)
      (Prod.ext (Fin.ext rfl) (Fin.ext (show s + (j : ℕ) - s = j by omega)))
  -- the transvection `1 + E_{cr}`
  let t : GL (Fin a) K := ⟨transvection c r 1, transvection c r (-1),
    by rw [transvection_mul_transvection_same _ _ hrc.symm, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ hrc.symm, neg_add_cancel, transvection_zero]⟩
  have ht : t ∈ T := hmem t (det_transvection_of_ne _ _ hrc.symm 1)
  have hcomm := congrArg (fun g : T => ((g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) c c)
    (Subgroup.mem_center_iff.1 hU ⟨t, ht⟩)
  simp only [Subgroup.coe_mul, Units.val_mul] at hcomm
  change ((transvection c r (1 : K) * (1 + slN s (Multiplicative.toAdd U)) :
      Matrix (Fin a) (Fin a) K)) c c =
    (((1 + slN s (Multiplicative.toAdd U)) * transvection c r (1 : K) :
      Matrix (Fin a) (Fin a) K)) c c at hcomm
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_of_ne (1 : K) c r c c hrc.symm] at hcomm
  rw [hN, one_mul, slN_diag] at hcomm
  exact hUij (by linear_combination hcomm)

end GroupIso.Deg2.R2b
