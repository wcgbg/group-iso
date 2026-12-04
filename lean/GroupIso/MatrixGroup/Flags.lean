import GroupIso.MatrixGroup.FlagDefs
import GroupIso.MatrixGroup.Alg.FlagCorrect
import GroupIso.MatrixGroup.Alg.PolyTime

/-!
# Step 1: invariant composition flags and primitive blocks

`matrix:step-1-invariant-subspaces-imprimitive-systems` (Step 1, with `thm:group-1` at `thm:group-1`), proof `thm:group-1`.

* `thm_group_1` (proved): the algorithmic statement. The output `FlagOut` and its specification
  `FlagOut.Spec`, and the mathematical core `thm_group_1_kernel` of item 1, are in
  `GroupIso.MatrixGroup.FlagDefs`. The algorithm `GroupIso.MatrixGroup.Alg.flagAlg` and its proofs
  are in `GroupIso/MatrixGroup/Alg/`: correctness `flagAlg_spec`, polynomial time
  `flagAlg_polyTime`.
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- **`thm:group-1`**. Given generators of `H ≤ GL(d, p)`, an invariant
composition flag with graded kernel `O_p(H)`, and for each flag factor a decomposition into
blocks permuted transitively by `G = H/O_p(H)` with irreducible, linearly primitive block
stabilisers, are computable in time `p^{O(d)}·poly(insize)`. -/
theorem thm_group_1 : ∃ alg : MatGrpInst → FlagOut,
    ComputableInPolyTime alg MatGrpInst.enc encFlagOut ∧
      ∀ I : MatGrpInst, I.Valid → FlagOut.Spec I.p I.d (alg I) I.H :=
  ⟨Alg.flagAlg, Alg.flagAlg_polyTime, Alg.flagAlg_spec⟩

end GroupIso.MatrixGroup
