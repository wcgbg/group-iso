import GroupIso.ThreeTensor.TTI2.Deep.G7.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `G7`: the remaining alternatives of Step G7 of `tensor:algorithm`
(`GroupIso.W12G7.g7_core`, `tensor:affine-reduction`).

`g7_core` is proved with the candidate cosets of one marked vector (`GroupIso/ThreeTensor/TTI2/
Deep/G7/Mark1.lean`, `MarkSplit.lean`, `MarkPoly.lean`; `tensor:affine-reduction`, the first step of
the marked alternatives): the cosets `u_w H_v` of the stabilizer of a vector `v` of an argument of
least dimension moved by `H`, one per image `w ∈ H·v`, each mark transporter computed by
`transport:degree-two-evaluation` on a degree-one instance (`W13G7.evalInst1`), with the whole
affine equation retained in each coset and trivial fibres. Its statement asks only for a correct
local outcome with at most `p^{6c}` cosets; it does not carry the charges of
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), so `g7_core` and `g7_exists` still do not give
`W3Deep.G7OK.lists_init`, `G7OK.lists_reset` (see the docstring of `g7_core`).

`g7_core` and `g7_exists` use the degree-two evaluation algorithm
`Deg2.transport_degree_two_evaluation`. `W3Deep.g7_run_facts` proves the run bounds for the
dispatcher that uses the paper's alternatives.
-/

namespace GroupIso.Verification

open GroupIso.W13G7 in
-- `G7/Mark1`: the degree-one instance of a marked vector.
#assert_proved shapeDim1 shapeDim1' e1_val e1_injective shapeMat1_apply mulVec1 inst1_d inst1_D
  wf_vecN valid1 vecN_e1 vec1_ext trans1_iff

open GroupIso.W13G7 in
-- `G7/MarkSplit`: the candidate cosets of the mark, their correctness and their number.
#assert_proved kMin_lt d_kMin coset1_iff mem_allVecs_digit length_allVecs_le moved_of_movedB
  movedB_of_moved exists_moved tr_sub cos1_ok length_cos1 find_movedB_isSome end_one_comm
  glin_comm_of_eq_one centralQuotCard_le_one two_le_of_largeCl pos_of_not_zeroN

open GroupIso.W13G7 in
-- `G7/MarkPoly`: polynomial time, given the degree-2 algorithm.
#assert_proved kMin_eq kMin_polyTime dk_polyTime marksK_polyTime movedB_polyTime
  findMark_polyTime mark1_polyTime inst1_eq xv1_polyTime inst1T_polyTime inst1_polyTime
  evalInst1_polyTime ans1_polyTime cos1_polyTime core1_eq core1_polyTime

-- `G7/Main`: the candidate cosets of the mark are a correct outcome on every call reaching Step
-- G7.
#assert_proved GroupIso.W12G7.coreOK7_core1

-- The remaining alternatives and the assembled Step G7 rest only on the degree-2 algorithm.
#assert_proved_modulo GroupIso.W12G7.g7_core [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W12G7.g7_exists [GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
