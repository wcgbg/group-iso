import GroupIso.ThreeTensor.Alg.Interface
import GroupIso.Deg2.Alg.Deg3Bridge

/-!
# `transport:tree-general` with three positions

`transport:tree-general` (restated `transport:tree-general`), used in the proof of `thm:deg3` at `thm:deg3` and
`tensor:cost-and-data-size`. The statement uses the local-call interface of `Alg/Interface.lean`; the proof is
the recursion template of `thm:deg2` (`GroupIso/Deg2/Alg/`) with three positions.
-/

namespace GroupIso.ThreeTensor.Alg

/-- **`transport:tree-general` with three positions** (algorithmic sub-step: `transport:tree-general`,
restated `transport:tree-general`; used at `thm:deg3` and `tensor:cost-and-data-size`). Run `rewrite:common-algorithm` with
position set `[3]` on a degree-3 instance with `d > 0`, its basic input having at most three
positions and no auxiliary evaluation representations. Its flag reductions (R1), structural
preparation (R2: `thm:group-1`, `thm:large-component`, `thm:alternating-dominant-actions`),
splits (R3) and, at a local call, `transport:joint-core` produce the data of a valid `LocInst`.
Given any polynomial-time local step (`LocalStepOK`), which completes the comparison or returns
one strictly smaller fibre in the caller's presentation, the full recursion computes the complete
original transporter in polynomial time (the weights of `transport:tree`, core
`GroupIso.Deg2.WTree.size_le`).

The paper proves this proposition only as part of the degree-2 algorithm. In Lean it is proved
from the template of `thm:deg2` with `r = 3`, `GroupIso.Deg2.Alg.recursion_template`, through
`GroupIso.Deg2.Alg.deg3_recursion_of_template`; the translation of a `LocInst` local step into a
local step of the template is `GroupIso.Deg2.Alg.deg3_local_bridge`, proved from the algorithmic
sub-steps `GroupIso.Deg2.W3Bridge.normal_core` and `GroupIso.Deg2.W3Bridge.natural_modules`. -/
theorem deg3_recursion (loc : LocInst → LocOut) (hloc : LocalStepOK loc) :
    SolvesDeg3 fun I => 0 < I.dims.sum :=
  Deg2.Alg.deg3_recursion_of_template loc hloc

end GroupIso.ThreeTensor.Alg
