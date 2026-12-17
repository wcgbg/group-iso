import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 3 of step P5, key `Deep`: `GroupIso.ThreeTensor.TTI2.tensor_deep` (Steps G1,
G2 (presentation), G4–G7 and T0–T4 of `tensor:algorithm` with the cost of the recursion, `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`), moved to `ThreeTensor/TTI2/Deep/Main.lean` and proved from the sub-step
`GroupIso.ThreeTensor.W3Deep.deep_steps` (the steps with their correctness, the progress made by
the children of Steps G5–G7 and T0–T4, and part (ii) of `tensor:recursive-call-bounds` for every
segment of calls with fixed reference dimensions), with parts (i) and (iii) of that lemma proved
from the shapes of the steps and the argument of `tensor:algorithm-running-time` (`tensor:cost-recursion`), in `ThreeTensor/TTI2/Deep/`.
-/

namespace GroupIso.Verification

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Arith`: the number of resets on a path, and `(1 + P)^{R+1}` is polynomial.
#assert_proved two_mul_127_pow_le two_pow_mul_127_pow_le resetDepth_bound succ_sq_le_two_pow
  log_succ_sq_le prune_pow_le

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/BM`: paths times prunings bound the potential (`tensor:algorithm-running-time`).
#assert_proved pruneBd_mono pruneBd_pos tlen_none tlen_some one_le_tlen path_of_leaf
  treeBd_of_prune

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Run`: the calls of a run satisfy the invariant, and their children.
#assert_proved reach_tinv loc_trivFib dims_pos child_cases

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Img`: the image of the group on the original spaces.
#assert_proved origRep imgCard origCard origRep_apply finite_origT imgCard_mono
  imgCard_le_origCard origCard_pos sum_origIdx_le origCard_le hom_heq decMat_heq eq_iff_of_heq
  getD_map_dec origCard_le_of_carries

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Count`: parts (i) and (iii) of `tensor:recursive-call-bounds` from the shapes of the steps
-- (`tensor:recursive-call-bounds-proof`, `tensor:group-reduction-proof`).
#assert_proved segPrune_mono smallerNow_of_le not_smallerNow_of_eq one_le_mul3 wt_pos wt_mono
  wt_le_refProd wt_split layer_le wt_lt_of_layer not_both_continue loc_of_zero lg_le_of_carries
  lg_lt_of_half smallerNow_of_third node_cases seg_S seg_C segWork

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Seg`: prunings and paths over all segments (`tensor:algorithm-running-time`).
#assert_proved refDim_bookWith initialized_bookWith refDim_congr initialized_congr segStart_init
  segStart_reset prod_smaller sum_smaller segPath_book segPath_reach segPath_prime
  prune_of_segPrune segPrune_pos prune_start resetIn_prod prune_seg path_start path_seg

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Main`: the tree below an initial call (`tensor:cost-recursion`).
#assert_proved treeBd_root

-- The target, reduced to the steps with their cost bounds for fixed reference dimensions.
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_steps]

end GroupIso.Verification
