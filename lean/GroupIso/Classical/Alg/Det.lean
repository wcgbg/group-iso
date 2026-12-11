import GroupIso.MTC.Alg.Arith
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants over `F_q` by Gaussian elimination

The determinant is one of the characters of `family:classical-characters`:
"these characters are computable in polynomial time from the matrices" (`family:classical-characters`, proof of `family:classical-characters`, "determinants … are also polynomial-time computable"). This file computes it on the
list representation of `prelim:notation`, over a presented field `F : FieldPres`, with the field
arithmetic of `MTC/Alg/Arith.lean`.

* `subE`, `negE`, `invE`, `isZeroE`: difference, negation, inverse (by solving `a x = 1`) and the
  zero test of field elements; all results are in normal form (`rd`).
* `detStep`: one elimination step on an `m × m` matrix: choose the first row `i` whose first entry
  `a` is nonzero, multiply the accumulator by `(-1)^i a`, and replace the matrix by the
  `(m - 1) × (m - 1)` matrix of the other rows after clearing their first column. If there is no
  pivot, the accumulator becomes `0`.
* `detL F n A`: `n` such steps from `(1, A)`.

**Correctness** (`dec_detL`): `F.dec (detL F n A) = det (decMat F.dec n n A)` for a valid
presentation. The elimination identity is `det_pivot`, by the matrix determinant lemma and
Laplace expansion along the first column.
-/

namespace GroupIso.Classical.Alg

open GroupIso.FqLA GroupIso.MTC.Alg Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The difference `a - b` of field elements, as `a + (p - 1) b`, in normal form. -/
def subE (a b : FElt) : FElt := rd F (addE a (scaleE (F.p - 1) b))

/-- The negative `-a = (p - 1) a`, in normal form. -/
def negE (a : FElt) : FElt := rd F (scaleE (F.p - 1) a)

/-- The inverse of a field element, as the inverse of the `1 × 1` matrix `[a]`. -/
def invE (a : FElt) : FElt := entry (invMat F 1 [[a]]) 0 0

/-- Whether a field element is zero: all coordinates of its normal form vanish. -/
def isZeroE (a : FElt) : Bool := (rd F a).all fun c => c == 0

/-- The row `r` after clearing its first entry against the pivot row `r0` (`c` the inverse of the
pivot), without its first entry: the entries `r[j+1] - r[0] c r0[j+1]`, `j < m`. -/
def elimRow (m : ℕ) (c : FElt) (r0 r : FVec) : FVec :=
  (List.range m).map fun j =>
    subE F (r.getD (j + 1) []) (mulE F (mulE F (r.getD 0 []) c) (r0.getD (j + 1) []))

/-- The pivot row of an `m × m` matrix: the first row with a nonzero first entry (`m` if none). -/
def pivotRow (m : ℕ) (M : FMat) : ℕ :=
  ((List.range m).filter fun k => !isZeroE F (entry M k 0)).headD m

/-- The sign-corrected pivot `(-1)^i a`. -/
def signedPivot (i : ℕ) (a : FElt) : FElt := if i % 2 = 0 then rd F a else negE F a

/-- The rows of the reduced matrix: row `t` comes from row `t` (`t < i`) or `t + 1` (`t ≥ i`). -/
def reduceRows (m i : ℕ) (M : FMat) : FMat :=
  (List.range m).map fun t =>
    elimRow F m (invE F (entry M i 0)) (M.getD i []) (M.getD (if t < i then t else t + 1) [])

/-- One elimination step on the `m × m` matrix `st.2`, `m = n - s`, with accumulator `st.1`. -/
def detStep (n : ℕ) (st : FElt × FMat) (s : ℕ) : FElt × FMat :=
  if pivotRow F (n - s) st.2 < n - s then
    (mulE F st.1 (signedPivot F (pivotRow F (n - s) st.2) (entry st.2 (pivotRow F (n - s) st.2) 0)),
      reduceRows F (n - s - 1) (pivotRow F (n - s) st.2) st.2)
  else (rd F [], [])

/-- The determinant of an `n × n` matrix, by `n` elimination steps. -/
def detL (n : ℕ) (A : FMat) : FElt :=
  ((List.range n).foldl (detStep F n) (rd F [1], normMat F n A)).1

/-! ### The elimination identity -/

/-- **One step of Gaussian elimination.** If `A i 0 = a ≠ 0`, then `det A = (-1)^i a det A'`,
where `A'` is obtained from the other rows by clearing their first entry against row `i` and
deleting the first column. -/
theorem det_pivot {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (i : Fin (m + 1)) (ha : A i 0 ≠ 0) :
    A.det = (-1) ^ (i : ℕ) * A i 0 * (Matrix.of fun t j : Fin m =>
      A (i.succAbove t) j.succ - A (i.succAbove t) 0 * (A i 0)⁻¹ * A i j.succ).det := by
  classical
  set u : Fin (m + 1) → K := fun k => if k = i then 0 else -(A k 0 * (A i 0)⁻¹) with hu
  set L : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    1 + replicateCol Unit u * replicateRow Unit (Pi.single i (1 : K))
  have hdot : (Pi.single i (1 : K) : Fin (m + 1) → K) ⬝ᵥ u = 0 := by
    rw [dotProduct, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp [u]
  have hL : L.det = 1 := by
    rw [det_one_add_replicateCol_mul_replicateRow, hdot, add_zero]
  have hC : ∀ k l, (replicateCol Unit u * replicateRow Unit (Pi.single i (1 : K))) k l =
      u k * (Pi.single i (1 : K) : Fin (m + 1) → K) l := by
    intro k l
    simp [Matrix.mul_apply]
  have hB : ∀ k j, (L * A) k j = A k j + u k * A i j := by
    intro k j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp_rw [hC]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have hsub : (L * A).submatrix i.succAbove Fin.succ = Matrix.of fun t j : Fin m =>
      A (i.succAbove t) j.succ - A (i.succAbove t) 0 * (A i 0)⁻¹ * A i j.succ := by
    ext t j
    rw [submatrix_apply, hB, of_apply, hu]
    simp only [Fin.succAbove_ne, ite_false]
    ring
  have hdet : A.det = (L * A).det := by rw [det_mul, hL, one_mul]
  rw [hdet, det_succ_column_zero, Finset.sum_eq_single i]
  · rw [hB, hsub]
    simp [u]
  · intro k _ hk
    rw [hB, hu]
    simp only [hk, ite_false]
    rw [neg_mul, inv_mul_cancel_right₀ ha, add_neg_cancel]
    simp
  · simp

/-! ### Field elements -/

section Decode

variable {F}

theorem dec_subE (hF : F.Valid) (a b : FElt) : F.dec (subE F a b) = F.dec a - F.dec b := by
  rw [subE, dec_rd hF, dec_addE, dec_scaleE, Nat.cast_sub hF.prime.one_lt.le, natCast_p,
    Nat.cast_one]
  ring

theorem dec_negE (hF : F.Valid) (a : FElt) : F.dec (negE F a) = -F.dec a := by
  rw [negE, dec_rd hF, dec_scaleE, Nat.cast_sub hF.prime.one_lt.le, natCast_p, Nat.cast_one]
  ring

theorem dec_invE [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) (a : FElt) (ha : F.dec a ≠ 0) :
    F.dec (invE F a) = (F.dec a)⁻¹ := by
  have h := decMat_invMat hF 1 [[a]] (B := Matrix.of fun _ _ => (F.dec a)⁻¹) (by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, decMat, ha])
  have := congrFun (congrFun h 0) 0
  simpa [decMat, invE, entry] using this

theorem isZeroE_iff (hF : F.Valid) (a : FElt) : isZeroE F a = true ↔ F.dec a = 0 := by
  have hp := Fact.mk hF.prime
  rw [← (coord hF).map_eq_zero_iff, coord_dec hF, isZeroE, rd_eq_red hF, List.all_eq_true]
  simp only [beq_iff_eq]
  constructor
  · intro h
    funext k
    rw [List.getD_eq_getElem _ _ (by rw [length_red]; exact k.2)]
    rw [h _ (List.getElem_mem _), Nat.cast_zero, Pi.zero_apply]
  · intro h c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hk' : k < F.deg := by rwa [length_red] at hk
    have := congrFun h ⟨k, hk'⟩
    simp only [Pi.zero_apply] at this
    rw [List.getD_eq_getElem _ _ hk, ZMod.natCast_eq_zero_iff] at this
    exact Nat.eq_zero_of_dvd_of_lt this (lt_of_mem_red hF (List.getElem_mem _))

/-! ### The pivot -/

theorem pivotRow_lt (hF : F.Valid) {m : ℕ} {M : FMat} (h : pivotRow F m M < m) :
    F.dec (entry M (pivotRow F m M) 0) ≠ 0 := by
  unfold pivotRow at *
  set L := (List.range m).filter fun k => !isZeroE F (entry M k 0)
  cases hL : L with
  | nil => rw [hL] at h; simp at h
  | cons i L' =>
    have hi : i ∈ L := by rw [hL]; exact List.mem_cons_self
    simp only [List.headD_cons]
    have := (List.mem_filter.1 hi).2
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isZeroE_iff hF] at this
    exact this

theorem pivotRow_ge (hF : F.Valid) {m : ℕ} {M : FMat} (h : ¬pivotRow F m M < m) :
    ∀ k < m, F.dec (entry M k 0) = 0 := by
  intro k hk
  unfold pivotRow at h
  set L := (List.range m).filter fun k => !isZeroE F (entry M k 0) with hLdef
  cases hL : L with
  | nil =>
    have hk' : k ∉ L := by rw [hL]; simp
    rw [hLdef, List.mem_filter] at hk'
    simp only [List.mem_range, hk, true_and, Bool.not_eq_true', Bool.not_eq_false] at hk'
    rwa [isZeroE_iff hF] at hk'
  | cons i L' =>
    have hi : i ∈ L := by rw [hL]; exact List.mem_cons_self
    rw [hL, List.headD_cons] at h
    exact absurd (List.mem_range.1 (List.mem_filter.1 hi).1) h

/-! ### One step -/

theorem val_succAbove {m : ℕ} (i : Fin (m + 1)) (t : Fin m) :
    ((i.succAbove t : Fin (m + 1)) : ℕ) = if (t : ℕ) < (i : ℕ) then (t : ℕ) else (t : ℕ) + 1 := by
  by_cases h : (t : ℕ) < i
  · simp only [h, ↓reduceIte]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    rfl
  · simp only [h, ↓reduceIte]
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    rfl

theorem dec_detStep [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) (n s : ℕ) (hs : s < n) (st : FElt × FMat) :
    F.dec (detStep F n st s).1 * (decMat F.dec (n - (s + 1)) (n - (s + 1)) (detStep F n st s).2).det =
      F.dec st.1 * (decMat F.dec (n - s) (n - s) st.2).det := by
  obtain ⟨m, hm⟩ : ∃ m, n - s = m + 1 := ⟨n - s - 1, by omega⟩
  have hm' : n - (s + 1) = m := by omega
  have hm'' : n - s - 1 = m := by omega
  unfold detStep
  rw [hm', hm'']
  -- rewrite the dimension `n - s` as `m + 1`
  generalize hP : pivotRow F (n - s) st.2 = i
  have hlt := @pivotRow_lt F hF (n - s) st.2
  have hge := @pivotRow_ge F hF (n - s) st.2
  rw [hP] at hlt hge
  rw [hm] at hlt hge ⊢
  split_ifs with hi
  · set A := decMat F.dec (m + 1) (m + 1) st.2
    have ha : A ⟨i, hi⟩ 0 ≠ 0 := hlt hi
    rw [det_pivot A ⟨i, hi⟩ ha, dec_mulE hF]
    have hsgn : F.dec (signedPivot F i (entry st.2 i 0)) = (-1) ^ i * A ⟨i, hi⟩ 0 := by
      rw [signedPivot]
      split_ifs with h2
      · rw [dec_rd hF, (Nat.even_iff.2 h2).neg_one_pow, one_mul]; rfl
      · rw [dec_negE hF, (Nat.odd_iff.2 (by omega)).neg_one_pow, neg_one_mul]; rfl
    rw [hsgn]
    have hmat : decMat F.dec m m (reduceRows F m i st.2) = Matrix.of fun t j : Fin m =>
        A ((⟨i, hi⟩ : Fin (m + 1)).succAbove t) j.succ -
          A ((⟨i, hi⟩ : Fin (m + 1)).succAbove t) 0 * (A ⟨i, hi⟩ 0)⁻¹ * A ⟨i, hi⟩ j.succ := by
      ext t j
      rw [decMat, reduceRows, getD_map_range _ _ _ t.2, elimRow, getD_map_range _ _ _ j.2,
        dec_subE hF, dec_mulE hF, dec_mulE hF, dec_invE hF (entry st.2 i 0) (hlt hi), of_apply]
      simp only [A, decMat, entry, Fin.val_succ, Fin.val_zero]
      rw [val_succAbove]
    rw [hmat]
    ring
  · rw [dec_rd_nil hF, zero_mul, det_eq_zero_of_column_eq_zero (A := decMat F.dec (m + 1) (m + 1) st.2) 0
      fun k => hge hi k k.2, mul_zero]

/-- **Correctness of `detL`**: it computes the determinant. -/
theorem dec_detL (hF : F.Valid) (n : ℕ) (A : FMat) :
    F.dec (detL F n A) = (decMat F.dec n n A).det := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have key : ∀ k ≤ n, F.dec ((List.range k).foldl (detStep F n) (rd F [1], normMat F n A)).1 *
      (decMat F.dec (n - k) (n - k)
        ((List.range k).foldl (detStep F n) (rd F [1], normMat F n A)).2).det =
      (decMat F.dec n n A).det := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
      rw [dec_rd hF, dec_one, one_mul, decMat_normMat hF]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        dec_detStep hF n k (by omega), ih (by omega)]
  have := key n le_rfl
  rw [Nat.sub_self, det_isEmpty, mul_one] at this
  exact this

end Decode

end GroupIso.Classical.Alg
