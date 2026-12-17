import GroupIso.GroupIsoSec.Problems
import GroupIso.GroupIsoSec.SmallSubset.Table
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `group:small-subset`: matching two small subsets

`group:module`. The algorithm and its proof are in `GroupIsoSec/SmallSubset/`:

* `Defs.lean`: the algorithm, a table of `2^k` subproblems in the action on `Ω ⊔ Λ`.
* `Perm.lean`: listed permutations and bit masks.
* `Spec.lean`: correctness of one entry, by `transport:union`.
* `Action.lean`: the action on `Ω ⊔ Λ`, and the transfer of the answer to `Γ`.
* `PolyTime.lean`, `Table.lean`: polynomial time, and correctness of the whole table.

The proof here plugs in the cited black boxes `Cited.sims71_transporter` and
`Cited.sims71_succinctGens`.

**Deviation from the paper's recursion.** The paper splits `A` into two halves and recurses
without memoization; its tree has `2^{O(k)}` nodes. The Lean algorithm splits off one point at a
time, `A = (a_0, …, a_{c-2}) ⊔ {a_{c-1}}`, and memoizes: the subproblems are "match the first `c`
points of `A` to a `c`-subset of `B`", `2^k` of them, each solved by at most `k` point-transporter
calls and one application of `transport:union`. This is the same recursion with a different split,
and gives the same bound `2^{O(k)} · poly(InSize)`.
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM GroupIso.CayleyTable SmallSubsetAlg

/-- **`group:small-subset`**. Let a permutation group `Γ` on `Ω` also act on an
explicitly listed set `Λ`. For `A, B ⊆ Λ` of size `k`, their setwise transporter in `Γ` can be
computed in time `2^{O(k)} · poly(InSize)`; the instance carries a unary budget of at least `2^k`.
It is used in the proof of `group:module-transport` (`group:matching-sums-simple-modules`). -/
theorem group_small_subset : ∃ alg : SmallSubsetInst → TransOut,
    ComputableInPolyTime alg SmallSubsetInst.enc QTMTInst.encOut ∧
      ∀ I : SmallSubsetInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨trA, htrPT, htrS⟩ := Cited.sims71_transporter
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  -- the black boxes on tuples
  let tr : TrAlg := fun p => (trA (⟨p.1.1, p.1.2⟩, p.2.1, p.2.2)).1
  let sg : SgAlg := fun p => sgA ⟨p.1, p.2⟩
  have hmkTr : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ × ℕ =>
      ((⟨p.1.1, p.1.2⟩ : PermGrp), p.2.1, p.2.2)) encTrIn
      (encPair PermGrp.enc (encPair encUnary encUnary)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp)) encSgIn
      PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htr : ComputableInPolyTime tr encTrIn encOut :=
    (ComputableInPolyTime.fst _ _).comp (htrPT.comp hmkTr)
  have hsg : ComputableInPolyTime sg encSgIn (encList encUnary) := hsgPT.comp hmkSg
  have htrSpec : TrSpec tr := fun n gs u v hu hv hgs =>
    (htrS ⟨n, gs⟩ u v hu hv hgs).1
  have hsgSpec : SgSpec sg := fun n gs hgs => hsgS ⟨n, gs⟩ hgs
  have htup : ComputableInPolyTime SmallSubsetInst.equivTuple SmallSubsetInst.enc encTup :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ⟨alg tr sg, (algT_polyTime htr hsg htrSpec hsgSpec).comp htup,
    alg_spec htr hsg htrSpec hsgSpec⟩

end GroupIso.GroupIsoSec
