import GroupIso.GroupIsoSec.CohomTransport.Sylow
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Correct
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Loop
import GroupIso.GroupIsoSec.CohomTransport.SylowSplit
import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Main

/-!
# `group:h1-transport` and `group:h2-transport`

`group:problem-and-main-results`, `group:h2-transport` (statements), `group:h1-transport` (proofs). Both theorems are assembled
from the four parts of the proof (`GroupIsoSec/CohomTransport/Reduction.lean`):

* `group_h1_transport`: restriction to a Sylow subgroup (`solvesCohom_of_pGroup`, proved in
  `CohomTransport/SylowSplit.lean`, with `sylowCosets_exists` and `sylowRestrict_exists`),
  reduction to trivial coefficients (`solvesCohom_pGroup_of_trivialCoeff`, proved in
  `CohomTransport/Filtration/Loop.lean` with `gradeInst_exists`), and degree one with trivial
  coefficients (`solvesCohom_one_trivialCoeff`, proved from `thm:deg3` in
  `CohomTransport/H1Trivial/`).
* `group_h2_transport`: the same two reductions, and degree two with trivial coefficients
  (`solvesCohom_two_pGroup_trivialCoeff`, proved in `CohomTransport/Deg2Triv/Main.lean` from
  `thm:deg3`, with the grade instances `CohomAlg4.kapInst_exists` and
  `CohomAlg4.lamInst_exists`).

All of these parts are proved; both theorems rest only on `thm:deg3` and cited axioms
(`#assert_proved_modulo` in `GroupIso/Verification.lean`).

The clauses of the statements on the terminal cubic transporter calls and on a supplied subgroup
series describe the execution of the algorithm. Their mathematical cores are formalized
separately: the argument dimensions of the cubic calls in `GroupIsoSec/CallDims.lean`
(`h1_call_dims`, `h1_call_dims_reductions`, `h2_call_dims`), and the degree-one flag induced by a
supplied series (`group:degree-one`) in `GroupIsoSec/SeriesFlag.lean`; see the module docstring
of `GroupIsoSec/Transport.lean`.
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- **`group:h1-transport`**. For the data of `group:cohomology-problem` with
`j = 1`, the complete affine transporter is computable deterministically in time
`p^{O(d)} · poly(InSize)`, `d = Σ dim V_k`. The clauses on the terminal cubic calls and on a
supplied subgroup series describe the execution; their mathematical cores are
`h1_call_dims_reductions` (total argument dimension at most `d + log_p n`) and
`series_flag_length` (see the module docstring). Reduced to the parts
of `GroupIsoSec/CohomTransport/Reduction.lean`; the degree-one part is proved from
`thm:deg3`. -/
theorem group_h1_transport : ∃ alg : CohomTransInst → TransOut,
    ComputableInPolyTime alg CohomTransInst.enc QTMTInst.encOut ∧
      ∀ I : CohomTransInst, I.Valid → I.j = 1 → I.Spec (alg I) := by
  obtain ⟨alg, hpoly, hspec⟩ := CohomAlg.solvesCohom_of_pGroup 1
    (CohomAlg.solvesCohom_pGroup_of_trivialCoeff 1
      (CohomAlg.solvesCohom_one_trivialCoeff.mono fun _ h => h.2))
  exact ⟨alg, hpoly, fun I hI hj => hspec I hI hj trivial⟩

/-- **`group:h2-transport`**. For the data of `group:cohomology-problem` with
`j = 2`, the complete affine transporter is computable deterministically in time
`p^{O(d)} · poly(InSize)`, `d = dim B`. The clause on the number and size of the cubic calls
describes the execution; the argument dimension of each call is bounded by `h2_call_dims`
(at most `d + 2 log_p n`), see the module docstring. Reduced to the parts of
`GroupIsoSec/CohomTransport/Reduction.lean`. -/
theorem group_h2_transport : ∃ alg : CohomTransInst → TransOut,
    ComputableInPolyTime alg CohomTransInst.enc QTMTInst.encOut ∧
      ∀ I : CohomTransInst, I.Valid → I.j = 2 → I.Spec (alg I) := by
  obtain ⟨alg, hpoly, hspec⟩ := CohomAlg.solvesCohom_of_pGroup 2
    (CohomAlg.solvesCohom_pGroup_of_trivialCoeff 2 CohomAlg.solvesCohom_two_pGroup_trivialCoeff)
  exact ⟨alg, hpoly, fun I hI hj => hspec I hI hj trivial⟩

end GroupIso.GroupIsoSec
