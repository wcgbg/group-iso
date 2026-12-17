import GroupIso.MTC.Alg.Arith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Defs

/-!
# Points of `F_q^e` as numbers below `q^e`

In the proof of `prop:affine-transporter-flag` the group acts on the points
of a layer `Q_j/Q_{j-1} ≅ F_q^e`, at most `q^d` of them, by permutations. A permutation group
acts on `Fin M`, so the points are numbered: a vector `λ ∈ F_q^e` is the number whose base-`p`
digits are the `e f` coordinates of `λ` over `F_p` (`q = p^f`).

* `capPow p k cap = min cap (p^k)`, by a loop with every value at most `cap`.
* `digitsL p n i`: the `n` lowest base-`p` digits of `i`.
* `ptL F e i`: the point with number `i`, as a list (`FqLA.collapse` of the digits).
* `idxL p cap v`: the number of the point `v`, capped by `cap` (Horner's rule, every value at
  most `cap`).
* `theta hF e : Fin (p^(e f)) ≃ (Fin e → F_q)`: the numbering, and the decoding lemmas
  `decVec_ptL` and `idxL_eq`.
-/

namespace GroupIso.MTC.Alg

open GroupIso.FqLA

/-! ### Definitions -/

/-- One step of `capPow`, with the parameters `(p, cap)`. -/
def capPowStep (par : ℕ × ℕ) (acc : ℕ) (_ : ℕ) : ℕ := min par.2 (par.1 * acc)

/-- `min cap (p ^ k)`, computed with every intermediate value at most `cap`. -/
def capPow (p k cap : ℕ) : ℕ := (List.range k).foldl (capPowStep (p, cap)) (min cap 1)

/-- One step of `digitsL`: divide by `p` and record the remainder. -/
def digitsStep (p : ℕ) (st : ℕ × List ℕ) (_ : ℕ) : ℕ × List ℕ := (st.1 / p, st.2 ++ [st.1 % p])

/-- The `n` lowest base-`p` digits of `i`, least significant first. -/
def digitsL (p n i : ℕ) : List ℕ := ((List.range n).foldl (digitsStep p) (i, [])).2

/-- The point of `F_q^e` with number `i`. -/
def ptL (F : FieldPres) (e i : ℕ) : FVec :=
  collapse F e ((digitsL F.p (e * F.deg) i).map fun a => [a])

/-- One step of `idxL`: Horner's rule, capped, with the parameters `(p, cap)`. -/
def idxStep (par : ℕ × ℕ) (acc d : ℕ) : ℕ := min par.2 (d + par.1 * acc)

/-- The number of a point given by its reduced coordinates, capped by `cap`. -/
def idxL (p cap : ℕ) (v : FVec) : ℕ := v.flatten.reverse.foldl (idxStep (p, cap)) 0

/-! ### Arithmetic -/

theorem capPow_eq (p k cap : ℕ) : capPow p k cap = min cap (p ^ k) := by
  induction k with
  | zero => simp [capPow]
  | succ k ih =>
    rw [capPow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← capPow, ih,
      capPowStep]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    · by_cases h : p ^ k ≤ cap
      · rw [min_eq_right h, pow_succ, mul_comm]
      · replace h := Nat.lt_of_not_le h
        rw [min_eq_left h.le, min_eq_left (Nat.le_mul_of_pos_left _ hp), min_eq_left]
        rw [pow_succ]
        exact h.le.trans (Nat.le_mul_of_pos_right _ hp)

theorem digitsL_fold (p i k : ℕ) :
    (List.range k).foldl (digitsStep p) (i, []) =
      (i / p ^ k, (List.range k).map fun s => i / p ^ s % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, digitsStep,
      List.map_append, Nat.div_div_eq_div_mul, ← pow_succ]
    simp

theorem digitsL_eq (p n i : ℕ) : digitsL p n i = (List.range n).map fun s => i / p ^ s % p := by
  rw [digitsL, digitsL_fold]

theorem idxStep_min {p cap : ℕ} (hp : 0 < p) (d t : ℕ) :
    idxStep (p, cap) (min cap t) d = min cap (d + p * t) := by
  rw [idxStep]
  by_cases h : t ≤ cap
  · rw [min_eq_right h]
  · replace h := Nat.lt_of_not_le h
    rw [min_eq_left h.le, min_eq_left (le_add_left (Nat.le_mul_of_pos_left _ hp)),
      min_eq_left (le_add_left ((h.le).trans (Nat.le_mul_of_pos_left _ hp)))]

theorem foldl_idxStep {p cap : ℕ} (hp : 0 < p) (L : List ℕ) :
    L.reverse.foldl (idxStep (p, cap)) 0 = min cap (Nat.ofDigits p L) := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      idxStep_min hp, Nat.ofDigits_cons]

theorem ofDigits_eq_sum (p : ℕ) (L : List ℕ) :
    Nat.ofDigits p L = ∑ s ∈ Finset.range L.length, L.getD s 0 * p ^ s := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    exact congrArg (· + d) (Finset.sum_congr rfl fun _ _ => by ring)

/-- The flattening of a list of lists of length `f`. -/
theorem getD_flatten {f : ℕ} (L : List (List ℕ)) (hL : ∀ l ∈ L, l.length = f) (s : ℕ) :
    L.flatten.getD s 0 = (L.getD (s / f) []).getD (s % f) 0 := by
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hnil : ∀ l ∈ L, l = [] := fun l hl => List.length_eq_zero_iff.1 (hL l hl)
    rw [List.flatten_eq_nil_iff.2 hnil, Nat.div_zero, Nat.mod_zero]
    have h0 : L.getD 0 [] = [] := by
      cases L with
      | nil => rfl
      | cons l L => exact hnil l (by simp)
    rw [h0]
  induction L generalizing s with
  | nil => simp
  | cons l L ih =>
    have hl : l.length = f := hL l (by simp)
    rw [List.flatten_cons]
    by_cases hs : s < f
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hs), Nat.div_eq_of_lt hs,
        Nat.mod_eq_of_lt hs]
      simp
    · replace hs := Nat.le_of_not_lt hs
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; exact hs), hl,
        ih (fun l' hl' => hL l' (by simp [hl'])) (s - f)]
      obtain ⟨k, rfl⟩ : ∃ k, s = k + f := ⟨s - f, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ hf, Nat.add_mod_right]
      simp

/-! ### The numbering -/

variable {F : FieldPres} (hF : F.Valid)

/-- `Fin p ≃ ZMod p` for `p ≠ 0`, by the value. -/
def finZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun a := ((a : ℕ) : ZMod p)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv a := Fin.ext (ZMod.val_cast_of_lt a.2)
  right_inv z := ZMod.natCast_zmod_val z

include hF in
theorem neZero_p : NeZero F.p := ⟨hF.prime.ne_zero⟩

/-- **The numbering of `F_q^e`**: `i` is the vector whose `F_p`-coordinates, flattened, are the
base-`p` digits of `i`. -/
noncomputable def theta (e : ℕ) : Fin (F.p ^ (e * F.deg)) ≃ (Fin e → F.K) :=
  haveI := neZero_p hF
  finFunctionFinEquiv.symm.trans
    ((Equiv.piCongrRight fun _ => finZMod F.p).trans (flat hF e).toEquiv.symm)

theorem theta_apply (e : ℕ) (i : Fin (F.p ^ (e * F.deg))) :
    theta hF e i = (flat hF e).symm fun s => (((i : ℕ) / F.p ^ (s : ℕ) % F.p : ℕ) : ZMod F.p) := by
  have := neZero_p hF
  show (flat hF e).toEquiv.symm ((Equiv.piCongrRight fun _ => finZMod F.p)
    (finFunctionFinEquiv.symm i)) = _
  refine congrArg (flat hF e).symm (funext fun s => ?_)
  simp [finZMod, finFunctionFinEquiv_symm_apply_val]

theorem theta_symm_val (e : ℕ) (x : Fin e → F.K) :
    ((theta hF e).symm x : ℕ) = ∑ s : Fin (e * F.deg), (flat hF e x s).val * F.p ^ (s : ℕ) := by
  have := neZero_p hF
  simp [theta, finZMod]

theorem theta_symm_zero (e : ℕ) : ((theta hF e).symm 0 : ℕ) = 0 := by
  rw [theta_symm_val, map_zero]
  simp

/-- **The point with number `i`.** -/
theorem decVec_ptL (e : ℕ) (i : Fin (F.p ^ (e * F.deg))) :
    decVec F.dec e (ptL F e i) = theta hF e i := by
  rw [ptL, decVec_collapse hF, theta_apply]
  congr 1
  funext s
  simp only [decVec, decFp, digitsL_eq]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_map, List.getElem_range]
  simp

/-- A vector of length `e` whose entries are reduced coordinates (`f` naturals below `p`). -/
def Reduced (F : FieldPres) (e : ℕ) (v : FVec) : Prop := WellFormedVec F.p F.deg e v

/-- **The number of a point.** For a vector in reduced form, with `q^e ≤ cap`, `idxL` is the
number of the decoded point. -/
theorem idxL_eq {e cap : ℕ} {v : FVec} (hv : Reduced F e v) (hcap : F.p ^ (e * F.deg) ≤ cap) :
    idxL F.p cap v = ((theta hF e).symm (decVec F.dec e v) : ℕ) := by
  have hp := hF.p_pos
  have hlen : ∀ l ∈ v, l.length = F.deg := fun l hl => (hv.2 l hl).1
  have hflen : v.flatten.length = e * F.deg := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => F.deg) hlen, List.map_const',
      List.sum_replicate, hv.1, smul_eq_mul]
  have hsum : Nat.ofDigits F.p v.flatten =
      ∑ s : Fin (e * F.deg), (flat hF e (decVec F.dec e v) s).val * F.p ^ (s : ℕ) := by
    rw [ofDigits_eq_sum, hflen, ← Fin.sum_univ_eq_sum_range (fun s => v.flatten.getD s 0 * _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [flat_apply, decVec, coord_dec_of_length_le hF]
    · rw [getD_flatten v hlen, ZMod.val_natCast]
      simp only [Fin.divNat, Fin.modNat]
      symm
      apply Nat.mod_eq_of_lt
      by_cases hk : (s : ℕ) / F.deg < v.length
      · rw [List.getD_eq_getElem _ _ hk]
        have hw := hv.2 _ (List.getElem_mem hk)
        by_cases hk' : (s : ℕ) % F.deg < v[(s : ℕ) / F.deg].length
        · rw [List.getD_eq_getElem _ _ hk']
          exact hw.2 _ (List.getElem_mem hk')
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk')]; exact hp
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simpa using hp
    · by_cases hk : (s.divNat : ℕ) < v.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact (hlen _ (List.getElem_mem hk)).le
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp
  have hlt : Nat.ofDigits F.p v.flatten < F.p ^ (e * F.deg) := by
    rw [hsum, ← theta_symm_val hF e]
    exact Fin.is_lt _
  rw [idxL, foldl_idxStep hp, min_eq_right (hlt.le.trans hcap), hsum, theta_symm_val]

end GroupIso.MTC.Alg
