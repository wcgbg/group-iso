import GroupIso.GroupIsoSec.Problems

/-!
# The structure of the proofs of `group:h1-transport` and `group:h2-transport`

`group:h1-transport`. The proof of both theorems has four parts, one per paragraph of the paper.
Each part is stated here as a polynomial-time algorithm, or as a polynomial-time reduction,
between classes of instances of `group:cohomology-problem` (`CohomTransInst`):

* `solvesCohom_of_pGroup` ("Restriction to a Sylow subgroup", `group:restriction-sylow-subgroup`; in
  `CohomTransport/SylowSplit.lean`, from the sub-steps `CohomAlg2.sylowCosets_exists` and
  `CohomAlg2.sylowRestrict_exists`): it suffices to solve the instances whose table group is a
  `p`-group.
* `solvesCohom_pGroup_of_trivialCoeff` ("Reduction to trivial coefficients", `group:reduction-to-trivial-coefficients`; in `CohomTransport/Filtration/Loop.lean`, from the sub-step
  `CohomAlg2.gradeInst_exists`): for `p`-groups, it suffices to solve the instances whose
  coefficient module is a trivial module.
* `CohomAlg.solvesCohom_one_trivialCoeff` ("Degree one", `group:h1-transport`; proved in
  `H1Trivial/Correct.lean`): with trivial coefficients, `H^1(Q, B) = Hom(V_Q, B) ⊆ B ⊗ V_Q^*`,
  and one call of `thm:deg3` solves the instance.
* `solvesCohom_two_pGroup_trivialCoeff` ("Degree two", `group:degree-two`; in
  `CohomTransport/Deg2Triv/Main.lean`, from the sub-steps `CohomAlg4.kapInst_exists` and
  `CohomAlg4.lamInst_exists`): with trivial coefficients and a `p`-group, the flag
  `0 ≤ im(inf) ≤ ker κ ≤ H^2(R, D)` and one recursion on `R/C`.

`group_h1_transport` and `group_h2_transport` (`GroupIsoSec/CohomTransport.lean`) are assembled
from these four parts.

## Main definitions

* `CohomTransInst.IsPGroup`: the table group has `p`-power order.
* `CohomTransInst.TrivialCoeff`: the table group acts trivially on the coefficients `N_B / P_B`.
* `CohomAlg.SolvesCohom j C`: some polynomial-time algorithm solves every valid instance of
  degree `j` satisfying `C`.
-/

namespace GroupIso

open Turing.MultiTapeTM CayleyTable

namespace CohomTransInst

variable (I : CohomTransInst)

/-- The table group `Q` is a `p`-group: its order is a power of `p`. -/
def IsPGroup : Prop := ∃ k : ℕ, I.base.Q.length = I.base.p ^ k

/-- The table group acts trivially on the coefficient module `B = N_B / P_B`: `q v - v ∈ P_B`
for `v ∈ N_B`. -/
def TrivialCoeff : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β →
    ∀ q, ∀ v ∈ I.NBsp, (I.LQ hQ ρ q).mulVec v - v ∈ I.PBsp

end CohomTransInst

namespace GroupIsoSec.CohomAlg

/-- Some polynomial-time algorithm computes the complete transporter of every valid instance of
`group:cohomology-problem` of degree `j` that satisfies `C`. -/
def SolvesCohom (j : ℕ) (C : CohomTransInst → Prop) : Prop :=
  ∃ alg : CohomTransInst → TransOut, ComputableInPolyTime alg CohomTransInst.enc QTMTInst.encOut ∧
    ∀ I : CohomTransInst, I.Valid → I.j = j → C I → I.Spec (alg I)

/-- An algorithm for a class of instances solves every smaller class. -/
theorem SolvesCohom.mono {j : ℕ} {C C' : CohomTransInst → Prop} (h : SolvesCohom j C)
    (hCC' : ∀ I, C' I → C I) : SolvesCohom j C' := by
  obtain ⟨alg, hpoly, hspec⟩ := h
  exact ⟨alg, hpoly, fun I hI hj hC => hspec I hI hj (hCC' I hC)⟩

end GroupIsoSec.CohomAlg

end GroupIso
