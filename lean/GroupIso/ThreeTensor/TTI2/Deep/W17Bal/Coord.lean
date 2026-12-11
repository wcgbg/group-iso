import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Math
import GroupIso.ThreeTensor.TTI2.Deep.G6.JInv

/-!
# The balanced one-pair pattern: slices along the unpaired argument

Coordinates for the balanced one-pair pattern of `tensor:affine-reduction` (with `tensor:balanced-pairing-contractions`): a vector of
`Z = V_0 ⊗ V_1 ⊗ V_2` (Kronecker coordinates `z = a_2 + d_2 a_1 + d_1 d_2 a_0`, `W4Deep.eG`) as the
list of its slices along the unpaired argument `i`, each a `d_j × d_l` matrix
(`{i, j, l} = {0, 1, 2}`, `j < l`, `j = W9Deep.othJ i`, `l = W9Deep.othL i`), in the coordinates of
the invariant pairings `B_i ⊆ V_j ⊗ V_l` (`W12Cubic.vmat`, `W9Deep.matOfV`).

* `vN`, `idx`, `kD`, `rD`, `sD`: values at natural indices, the index of the entry `(k, r, s)` of
  the slice `k`, and the digits of an index;
* `slcN d i t`, `unslcN d i n T`: the slices of a vector and the vector of a list of slices;
  `slcN_unslcN`, `unslcN_slcN`: they are inverse;
* `slcN_shapeMat`: the action of `Z = V_0 ⊗ V_1 ⊗ V_2` is the action `W17Bal.actM` on slices
  (`M_i` on the unpaired argument, `M_j`, `M_l` on the paired ones).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.W4Deep (Tri eG eG_val eG_apply mulVec_root shapeDim_root)
open GroupIso.W9Deep (othJ othL insG insV)

/-! ### Kronecker arithmetic -/

theorem kron3_of {d0 d1 d2 t0 t1 t2 : ℕ} (h0 : t0 < d0) (h1 : t1 < d1) (h2 : t2 < d2) :
    t2 + d2 * t1 + d1 * d2 * t0 < d0 * d1 * d2 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) / (d1 * d2) = t0 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) / d2 % d1 = t1 ∧
      (t2 + d2 * t1 + d1 * d2 * t0) % d2 = t2 := by
  obtain ⟨e1, -, e3, e4⟩ := GroupIso.W10Deep.tri_arith (t0 := t0) h1 h2
  have hlt : t2 + d2 * t1 < d1 * d2 := by
    calc t2 + d2 * t1 < d2 + d2 * t1 := by omega
      _ = d2 * (t1 + 1) := by ring
      _ ≤ d2 * d1 := Nat.mul_le_mul_left _ h1
      _ = d1 * d2 := by ring
  refine ⟨?_, e1, ?_, e4⟩
  · calc t2 + d2 * t1 + d1 * d2 * t0 < d1 * d2 + d1 * d2 * t0 := by omega
      _ = d1 * d2 * (t0 + 1) := by ring
      _ ≤ d1 * d2 * d0 := Nat.mul_le_mul_left _ h0
      _ = d0 * d1 * d2 := by ring
  · rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

theorem kron3_dig {d0 d1 d2 z : ℕ} (hz : z < d0 * d1 * d2) :
    z / (d1 * d2) < d0 ∧ z / d2 % d1 < d1 ∧ z % d2 < d2 ∧
      z = z % d2 + d2 * (z / d2 % d1) + d1 * d2 * (z / (d1 * d2)) := by
  have hd2 : 0 < d2 := by
    rcases Nat.eq_zero_or_pos d2 with h | h
    · subst h; simp at hz
    · exact h
  have hd1 : 0 < d1 := by
    rcases Nat.eq_zero_or_pos d1 with h | h
    · subst h; simp at hz
    · exact h
  refine ⟨?_, Nat.mod_lt _ hd1, Nat.mod_lt _ hd2, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hd1 hd2)]
    calc z < d0 * d1 * d2 := hz
      _ = d0 * (d1 * d2) := by ring
  · have e1 := Nat.mod_add_div z d2
    have e2 := Nat.mod_add_div (z / d2) d1
    have e3 : z / d2 / d1 = z / (d1 * d2) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [e3] at e2
    calc z = z % d2 + d2 * (z / d2) := e1.symm
      _ = z % d2 + d2 * (z / d2 % d1 + d1 * (z / (d1 * d2))) := by rw [e2]
      _ = _ := by ring

/-! ### Slices -/

variable {K : Type*} [Field K]

/-- The value of a vector at a natural index (`0` outside). -/
def vN {n : ℕ} (t : Fin n → K) (z : ℕ) : K := if h : z < n then t ⟨z, h⟩ else 0

/-- **The index of the entry `(r, s)` of the slice `k`** along the argument `i`. -/
def idx (d : ℕ → ℕ) (i k r s : ℕ) : ℕ :=
  if i = 0 then s + d 2 * r + d 1 * d 2 * k
  else if i = 1 then s + d 2 * k + d 1 * d 2 * r
  else k + d 2 * s + d 1 * d 2 * r

/-- The slice of an index. -/
def kD (d : ℕ → ℕ) (i z : ℕ) : ℕ :=
  if i = 0 then z / (d 1 * d 2) else if i = 1 then z / d 2 % d 1 else z % d 2

/-- The row of an index in its slice. -/
def rD (d : ℕ → ℕ) (i z : ℕ) : ℕ := if i = 0 then z / d 2 % d 1 else z / (d 1 * d 2)

/-- The column of an index in its slice. -/
def sD (d : ℕ → ℕ) (i z : ℕ) : ℕ := if i = 2 then z / d 2 % d 1 else z % d 2

theorem idx_spec (d : ℕ → ℕ) {i : ℕ} (hi : i < 3) {k r s : ℕ} (hk : k < d i)
    (hr : r < d (othJ i)) (hs : s < d (othL i)) :
    idx d i k r s < d 0 * d 1 * d 2 ∧ kD d i (idx d i k r s) = k ∧ rD d i (idx d i k r s) = r ∧
      sD d i (idx d i k r s) = s := by
  interval_cases i
  · change r < d 1 at hr
    change s < d 2 at hs
    obtain ⟨h1, h2, h3, h4⟩ := kron3_of (d0 := d 0) hk hr hs
    simp only [idx, kD, rD, sD, ite_true, show (0 : ℕ) ≠ 2 by norm_num, ite_false]
    exact ⟨h1, h2, h3, h4⟩
  · change r < d 0 at hr
    change s < d 2 at hs
    obtain ⟨h1, h2, h3, h4⟩ := kron3_of (d0 := d 0) hr hk hs
    simp only [idx, kD, rD, sD]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num, ite_false, ite_true]
    exact ⟨h1, h3, h2, h4⟩
  · change r < d 0 at hr
    change s < d 1 at hs
    obtain ⟨h1, h2, h3, h4⟩ := kron3_of (d0 := d 0) hr hs hk
    simp only [idx, kD, rD, sD]
    simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false, ite_true]
    exact ⟨h1, h4, h2, h3⟩

theorem dig_spec (d : ℕ → ℕ) {i : ℕ} (hi : i < 3) {z : ℕ} (hz : z < d 0 * d 1 * d 2) :
    kD d i z < d i ∧ rD d i z < d (othJ i) ∧ sD d i z < d (othL i) ∧
      idx d i (kD d i z) (rD d i z) (sD d i z) = z := by
  obtain ⟨h0, h1, h2, e⟩ := kron3_dig hz
  interval_cases i
  · change kD d 0 z < d 0 ∧ rD d 0 z < d 1 ∧ sD d 0 z < d 2 ∧ _
    simp only [idx, kD, rD, sD, ite_true, show (0 : ℕ) ≠ 2 by norm_num, ite_false]
    exact ⟨h0, h1, h2, e.symm⟩
  · change kD d 1 z < d 1 ∧ rD d 1 z < d 0 ∧ sD d 1 z < d 2 ∧ _
    simp only [idx, kD, rD, sD]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num, ite_false, ite_true]
    exact ⟨h1, h0, h2, e.symm⟩
  · change kD d 2 z < d 2 ∧ rD d 2 z < d 0 ∧ sD d 2 z < d 1 ∧ _
    simp only [idx, kD, rD, sD]
    simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false, ite_true]
    exact ⟨h2, h0, h1, e.symm⟩

/-- **The slices of a vector** of `Z` along the argument `i`. -/
def slcN (d : ℕ → ℕ) (i : ℕ) {n : ℕ} (t : Fin n → K) : Ten K (d i) (d (othJ i)) (d (othL i)) :=
  fun k r s => vN t (idx d i k r s)

/-- **The vector of a list of slices.** -/
def unslcN (d : ℕ → ℕ) (i n : ℕ) (T : Ten K (d i) (d (othJ i)) (d (othL i))) : Fin n → K :=
  fun z => if h : kD d i z < d i ∧ rD d i z < d (othJ i) ∧ sD d i z < d (othL i) then
    T ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else 0

variable {d : ℕ → ℕ} {i n : ℕ}

theorem slcN_unslcN (hi : i < 3) (hn : n = d 0 * d 1 * d 2)
    (T : Ten K (d i) (d (othJ i)) (d (othL i))) : slcN d i (unslcN d i n T) = T := by
  funext k r s
  obtain ⟨h1, h2, h3, h4⟩ := idx_spec d hi k.2 r.2 s.2
  simp only [slcN, vN, unslcN]
  rw [dite_eq_left ((hn ▸ h1))]
  simp only [h2, h3, h4]
  rw [dite_eq_left (⟨k.2, r.2, s.2⟩)]

theorem unslcN_slcN (hi : i < 3) (hn : n = d 0 * d 1 * d 2) (t : Fin n → K) :
    unslcN d i n (slcN d i t) = t := by
  funext z
  obtain ⟨h1, h2, h3, h4⟩ := dig_spec d hi (z := z) (hn ▸ z.2)
  simp only [unslcN, slcN, vN]
  rw [dite_eq_left (⟨h1, h2, h3⟩)]
  simp only [h4]
  rw [dite_eq_left (z.2)]

theorem slcN_injective (hi : i < 3) (hn : n = d 0 * d 1 * d 2) :
    Function.Injective (slcN (K := K) d i (n := n)) := fun t t' h => by
  rw [← unslcN_slcN hi hn t, h, unslcN_slcN hi hn t']

theorem slcN_add (t t' : Fin n → K) : slcN d i (t + t') = slcN d i t + slcN d i t' := by
  funext k r s
  show vN (t + t') _ = vN t _ + vN t' _
  simp only [vN, Pi.add_apply]
  split_ifs <;> simp

/-! ### The action on slices -/

theorem actM_apply {m a b : ℕ} (M : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K) (T : Ten K m a b) (k : Fin m) (r : Fin a) (s : Fin b) :
    actM M P Q T k r s = ∑ k', ∑ r', ∑ s', M k k' * (P r r' * Q s s') * T k' r' s' := by
  simp only [actM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem vN_eG {d : ℕ → ℕ} (u : Fin (shapeDim d rootShape) → K) (τ : Tri d) :
    vN u (eG d τ : ℕ) = u (eG d τ) := by
  simp only [vN]
  rw [dite_eq_left (eG d τ).2]

theorem slcN_shapeMat (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    {i : ℕ} (hi : i < 3) (u : Fin (shapeDim d rootShape) → K) :
    slcN d i (shapeMat p d M rootShape *ᵥ u) = actM (M i) (M (othJ i)) (M (othL i)) (slcN d i u) := by
  funext k r s
  rw [actM_apply]
  revert k r s
  interval_cases i
  · intro (k : Fin (d 0)) (r : Fin (d 1)) (s : Fin (d 2))
    have e : ∀ (a : Fin (d 0)) (b : Fin (d 1)) (c : Fin (d 2)),
        idx d 0 a b c = (eG d (a, b, c) : ℕ) := by
      intro a b c; rw [eG_val]; simp only [idx, ite_true]
    change vN _ (idx d 0 k r s) = ∑ k' : Fin (d 0), ∑ r' : Fin (d 1), ∑ s' : Fin (d 2),
      M 0 k k' * (M 1 r r' * M 2 s s') * vN u (idx d 0 k' r' s')
    simp only [e, vN_eG, mulVec_root, Fintype.sum_prod_type]
  · intro (k : Fin (d 1)) (r : Fin (d 0)) (s : Fin (d 2))
    have e : ∀ (a : Fin (d 1)) (b : Fin (d 0)) (c : Fin (d 2)),
        idx d 1 a b c = (eG d (b, a, c) : ℕ) := by
      intro a b c; rw [eG_val]; simp only [idx, show (1:ℕ) ≠ 0 by norm_num, ite_true, ite_false]
    change vN _ (idx d 1 k r s) = ∑ k' : Fin (d 1), ∑ r' : Fin (d 0), ∑ s' : Fin (d 2),
      M 1 k k' * (M 0 r r' * M 2 s s') * vN u (idx d 1 k' r' s')
    simp only [e, vN_eG, mulVec_root, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  · intro (k : Fin (d 2)) (r : Fin (d 0)) (s : Fin (d 1))
    have e : ∀ (a : Fin (d 2)) (b : Fin (d 0)) (c : Fin (d 1)),
        idx d 2 a b c = (eG d (b, c, a) : ℕ) := by
      intro a b c; rw [eG_val]
      simp only [idx, show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num, ite_false]
    change vN _ (idx d 2 k r s) = ∑ k' : Fin (d 2), ∑ r' : Fin (d 0), ∑ s' : Fin (d 1),
      M 2 k k' * (M 0 r r' * M 1 s s') * vN u (idx d 2 k' r' s')
    simp only [e, vN_eG, mulVec_root, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
theorem unslcN_add (T T' : Ten K (d i) (d (othJ i)) (d (othL i))) :
    unslcN d i n (T + T') = unslcN d i n T + unslcN d i n T' := by
  funext z
  simp only [unslcN, Pi.add_apply]
  split_ifs <;> simp

theorem unslcN_smul (c : K) (T : Ten K (d i) (d (othJ i)) (d (othL i))) :
    unslcN d i n (c • T) = c • unslcN d i n T := by
  funext z
  simp only [unslcN, Pi.smul_apply]
  split_ifs <;> simp

variable (d i n) in
/-- `unslcN` as a linear map. -/
def unslcL : Ten K (d i) (d (othJ i)) (d (othL i)) →ₗ[K] (Fin n → K) where
  toFun := unslcN d i n
  map_add' := unslcN_add
  map_smul' := unslcN_smul

theorem slcN_smul (c : K) (t : Fin n → K) : slcN d i (c • t) = c • slcN d i t := by
  funext k r s
  show vN (c • t) _ = c * vN t _
  simp only [vN, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end GroupIso.W17Bal
