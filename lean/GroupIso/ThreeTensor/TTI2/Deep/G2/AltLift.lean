import GroupIso.ThreeTensor.TTI2.Deep.G2.AltRep

/-!
# Step G2 for an alternating component: the matrix at one position, decoded

Not a section of the paper: the list computation `liftAt` (a matrix applied at the position `k`
of a triple tensor product, `TTI2/Deep/G2/AltDefs.lean`) decodes to the factorwise map
`tmapN (posN k X)` of `TTI2/Deep/G2/Tens3.lean` (`decFp_liftAt`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG eG_apply eG_val)
open GroupIso.GroupIsoSec.ModAlg (velt)
open GroupIso.ThreeTensor.TTI (rootShape)

/-- The fold `sumModP` is the sum modulo `p`. -/
theorem sumModP_cast {p : ℕ} [NeZero p] (nk : ℕ) (x : ℕ → ℕ) :
    ((sumModP p nk x : ℕ) : ZMod p) = ∑ c ∈ Finset.range nk, (x c : ZMod p) := by
  have hp : max p 1 = p := max_eq_left (Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
  unfold sumModP
  rw [hp]
  induction nk with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]
    simp [ZMod.natCast_mod]

theorem velt_cast {p : ℕ} (w : FVec) (i : ℕ) : ((velt w i : ℕ) : ZMod p) = decFp p (w.getD i []) :=
  rfl

/-- The coordinates of an index of a triple tensor product. -/
theorem eG_div {d : ℕ → ℕ} (a : Tri d) :
    (eG d a : ℕ) / (d 1 * d 2) = a.1 ∧ (eG d a : ℕ) / d 2 % d 1 = a.2.1 ∧
      (eG d a : ℕ) % d 2 = a.2.2 := by
  rw [eG_val]
  have h0 := a.1.2
  have h1 := a.2.1.2
  have h2 := a.2.2.2
  have hd2 : 0 < d 2 := by omega
  have hd1 : 0 < d 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (a.2.2 : ℕ) + d 2 * a.2.1 + d 1 * d 2 * a.1 = (a.2.2 + d 2 * a.2.1) + d 1 * d 2 * a.1
      by ring, Nat.add_mul_div_left _ _ (Nat.mul_pos hd1 hd2), Nat.div_eq_of_lt, zero_add]
    calc (a.2.2 : ℕ) + d 2 * a.2.1 < d 2 + d 2 * a.2.1 := by omega
      _ = d 2 * (a.2.1 + 1) := by ring
      _ ≤ d 2 * d 1 := Nat.mul_le_mul_left _ h1
      _ = d 1 * d 2 := by ring
  · have : ((a.2.2 : ℕ) + d 2 * a.2.1 + d 1 * d 2 * a.1) / d 2 = a.2.1 + d 1 * a.1 := by
      rw [show (a.2.2 : ℕ) + d 2 * a.2.1 + d 1 * d 2 * a.1 = a.2.2 + d 2 * (a.2.1 + d 1 * a.1)
        by ring]
      rw [Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt h2, zero_add]
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [show (a.2.2 : ℕ) + d 2 * a.2.1 + d 1 * d 2 * a.1 = a.2.2 + d 2 * (a.2.1 + d 1 * a.1)
      by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

/-- Sums over the indices of a triple tensor product. -/
theorem sum_range_eG {d : ℕ → ℕ} {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ t ∈ Finset.range (d 0 * (d 1 * (d 2 * 1)) + 0), g t = ∑ c : Tri d, g (eG d c) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (eG d) _ _ fun c => rfl).symm

/-- **The list computation `liftAt` decodes to `tmapN (posN k X)`.** -/
theorem decFp_liftAt {p : ℕ} [Fact p.Prime] {k nk : ℕ} {d d' : ℕ → ℕ} (hk : k < 3)
    (hd' : ∀ i < 3, d' i = if i = k then nk else d i) (X : List FVec) (v : FVec)
    (a : Tri d') :
    decFp p ((liftAt p k nk (d 0, d 1, d 2) X v).getD (eG d' a) []) =
      tmapN (posN k fun a c => decFp p ((X.getD c []).getD a [])) d' d
        (fun c => decFp p (v.getD (eG d c) [])) a := by
  have hR : dimR k nk (d 0, d 1, d 2) = (d' 0, d' 1, d' 2) := by
    rw [hd' 0 (by norm_num), hd' 1 (by norm_num), hd' 2 (by norm_num)]
    simp only [dimR]
    interval_cases k <;> simp
  have hlen : (eG d' a : ℕ) < (dimR k nk (d 0, d 1, d 2)).1 * ((dimR k nk (d 0, d 1, d 2)).2.1 *
      ((dimR k nk (d 0, d 1, d 2)).2.2 * 1)) + 0 := by
    rw [hR]; exact (eG d' a).2
  unfold liftAt
  rw [getD_map_range _ hlen]
  unfold liftEntry
  rw [hR]
  simp only
  obtain ⟨e0, e1, e2⟩ := eG_div a
  rw [e0, e1, e2]
  simp only [decFp, List.headD_cons]
  rw [sumModP_cast, sum_range_eG, tmapN_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨f0, f1, f2⟩ := eG_div c
  rw [f0, f1, f2, Nat.cast_mul, velt_cast]
  unfold coefN
  simp only [decFp, Nat.cast_mul]
  congr 1
  interval_cases k <;> simp [posN, velt, apply_ite (fun n : ℕ => (n : ZMod p)), eq_comm]

end GroupIso.W11DeepG2
