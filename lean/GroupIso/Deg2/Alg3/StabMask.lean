import GroupIso.Deg2.Alg3.StabAct
import Mathlib.Data.Nat.BitIndices

/-!
# The set stabilizer of step R3(b): bit masks

`rewrite:step-evaluate` (the transversal `H = ⨆ r_j H_A`, `k ≤ 2^{b_i}`). The subsets `B ⊆ I_i` of
size `⌊b_i/2⌋` are enumerated as bit masks `M < 2^{b_i}`:

* `bitsBelow_eq_bitIndices`: `bitsBelow X M` lists the bits of `M` when they are all below `X`;
* `lt_two_pow_of_popc`: the test `popc M M = popc b M` of `masksOf` gives `M < 2^b`;
* `mask_of_sorted`: every strictly increasing list of indices below `b` is `bitsBelow b M` for a
  mask `M < 2^b` that passes this test.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.GroupIsoSec.SmallSubsetAlg

theorem bitsBelow_eq_bitIndices {X M : ℕ} (h : ∀ j, M.testBit j = true → j < X) :
    bitsBelow X M = M.bitIndices := by
  refine List.SortedLT.eq_of_mem_iff (((List.pairwise_lt_range).filter _).sortedLT)
    Nat.bitIndices_sorted fun j => ?_
  rw [mem_bitsBelow, Nat.mem_bitIndices]
  exact ⟨fun h' => h'.2, fun h' => ⟨h j h', h'⟩⟩

theorem lt_of_testBit {M j : ℕ} (h : M.testBit j = true) : j < M :=
  (Nat.lt_two_pow_self).trans_le (Nat.ge_two_pow_of_testBit h)

theorem popc_self (M : ℕ) : popc M M = M.bitIndices.length := by
  unfold popc; rw [bitsBelow_eq_bitIndices fun j hj => lt_of_testBit hj]

theorem lt_two_pow_of_popc {b M : ℕ} (h : popc M M = popc b M) : M < 2 ^ b := by
  refine Nat.lt_pow_two_of_testBit M fun j hj => ?_
  by_contra hb
  rw [Bool.not_eq_false] at hb
  have hjM := lt_of_testBit hb
  have hbM : b ≤ M := by omega
  have hsub : (bitsBelow b M).Sublist (bitsBelow M M) :=
    (List.range_sublist.2 hbM).filter _
  have heq := hsub.eq_of_length h.symm
  have hmem : j ∈ bitsBelow M M := mem_bitsBelow.2 ⟨hjM, hb⟩
  rw [← heq, mem_bitsBelow] at hmem
  omega

/-- A strictly increasing list of indices below `b` is the bit list of a mask `M < 2^b` with
`popc M M = popc b M`. -/
theorem mask_of_sorted {b : ℕ} {B : List ℕ} (hB : B.SortedLT) (hsub : ∀ j ∈ B, j < b) :
    bitsBelow b (B.map (2 ^ ·)).sum = B ∧ (B.map (2 ^ ·)).sum < 2 ^ b ∧
      popc (B.map (2 ^ ·)).sum (B.map (2 ^ ·)).sum = popc b (B.map (2 ^ ·)).sum := by
  set M := (B.map (2 ^ ·)).sum
  have hbits : M.bitIndices = B := Nat.bitIndices_sum_map_two_pow hB
  have htb : ∀ j, M.testBit j = true → j < b := fun j hj => by
    rw [← Nat.mem_bitIndices, hbits] at hj; exact hsub j hj
  have h1 : bitsBelow b M = B := by rw [bitsBelow_eq_bitIndices htb, hbits]
  have h3 : popc M M = popc b M := by rw [popc_self]; unfold popc; rw [h1, hbits]
  exact ⟨h1, lt_two_pow_of_popc h3, h3⟩

end GroupIso.Deg2.Alg3.Stab
