import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 7, key `Deep`: the orbit bound of Step G5 (`tensor:balanced-subspace`) and the payment of the subspace orbits of Steps G4 and G5 in part (ii) of
`tensor:recursive-call-bounds` (`tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`) are proved
(`ThreeTensor/TTI2/Deep/G5/FpIrred.lean`, `OrbitCount.lean`, `Copies.lean`, `OrbitBound.lean`,
`ThreeTensor/TTI2/Deep/Lists6.lean`), and `GroupIso.ThreeTensor.W3Deep.deep_after_g5` is proved
from them and the sub-step `GroupIso.ThreeTensor.W3Deep.deep_steps_g6` (Steps G2 (presentation),
G6, G7, T0–T4 with the cost bound of their candidate lists).
-/

namespace GroupIso.Verification

open GroupIso.W7Deep in
-- `G5/FpIrred`: the natural module of a large classical group is irreducible over `F_p`.
#assert_proved smulL_inv_comp smulL_comp_inv map_smul_inv fp_irreducible

open GroupIso.W7Deep in
-- `G5/OrbitCount`, `G5/Copies`: the orbit of a sum of copies of a simple module; explicit
-- multiplicity coordinates as copies.
#assert_proved Copies.proj_equiv orbit_rep card_homS_le orbit_card_le cpI_apply coordBasis_apply
  cpP_apply copies_of_coords firstCopies_eq

open GroupIso.W7Deep in
-- `G5/OrbitBound`: the orbit bound of Step G5 and the paper's test.
#assert_proved orbit_bound_core card_cosets5 orbL5_le_pow orbL5_le_budget test5_iff_paper

open GroupIso.W7Deep in
-- `Lists6`: the subspace orbits of Steps G4 and G5 in part (ii) of
-- `tensor:recursive-call-bounds`.
#assert_proved segPath_book' segPath_reach' refDim_eq_of_book smallerNow_of_le'
  not_smallerNow_of_eq' layer_le' smallerNow_of_third' minRef_le_of_smaller lossSum_le minRef_le
  reach_tinv' loc_of_stage cases_nonstage plan5_d g5_plan_facts not_paper_of_none segPathW_book
  child_facts pathState_step pathState_of lossSum_split tlen_le segLists_of_six

-- The steps after Step G5, reduced to the remaining sub-step.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_after_g5
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_after_g4
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]

end GroupIso.Verification
