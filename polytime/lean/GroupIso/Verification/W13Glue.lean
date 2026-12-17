import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `Glue`:

* `GroupIso.ThreeTensor.W3Deep.g7_run` is proved from the remaining algorithmic sub-step
  `GroupIso.ThreeTensor.W3Deep.g7_core_run`: the remaining alternatives of Step G7 (`core`, with
  the local specification `W12G7.CoreOK7` of `W12G7.g7_core`, the original spaces and the invariant
  `W13Glue.KerI` for the children of its exits) and Steps T0, T2, T3 (`W13Glue.T0Spec`), together
  with the facts `RunCore` about the calls of a run (the kernel translations, `tensor:restriction-c-r`, and the path bounds of the candidate lists, `tensor:paying-repeated-choices-marked-images`).
* Plugged in and proved: the ordinary test and the direct test (ii) of Step G7 (`TTI2/Deep/G7/`,
  `g7Loc_of_core`); Step T4 (`W13Glue.t4A`, with its polynomial-time certificate
  `W13Glue.t4With_polyTime` and `W13Glue.tSpec_t4A`), which uses the cited algorithm
  `GroupIso.Cited.iqs18_maxDeficiency` ([IQS18, Thm 1.5, Cor 1.7(2)], `tensor:g7-canonical-boundary`) and an
  algorithm of `transport:frames`; and the facts `RunOK.fac`, `RunOK.trans` (`tensor:state`),
  proved along the run from the invariant `W13Glue.KerI` (`reach_inv_ker`): elements acting
  trivially on the original spaces act trivially on the arguments and have translations in `P`;
  it holds at the initial calls and is preserved by the children of Steps G1, G4, G5, G6 and of
  the tensor reductions (`TTI2/Deep/W13Glue/Ker*.lean`).
* `transport:frames` and Step T1 rest on `transport:degree-two-evaluation`, hence on the §6
  sub-step `GroupIso.W11Cogen.twoEnvCover_alg_same`; the run invariant uses the solvability of the
  system of Step G6, hence `GroupIso.W11Deep.g6_cubic` (proved from `W11Deep.g6_cover`).
-/

namespace GroupIso.Verification

open GroupIso.W13Glue in
-- `Deep/W13Glue/T4Poly`, `Deep/W13Glue/T`: Step T4 in polynomial time; the cited algorithms.
#assert_proved cMs_polyTime padM_polyTime mvR_polyTime eB_polyTime coreOf_polyTime xB_polyTime
  xPerp_polyTime t4With_polyTime iqsA_polyTime iqsA_spec canA_polyTime canA_spec

-- Step T4 with an algorithm of `transport:frames`, and the specification of the tensor reductions.
#assert_proved_modulo GroupIso.W13Glue.frA_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W13Glue.frA_spec [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W13Glue.t4A_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W13Glue.tSpec_t4A [GroupIso.W11Cogen.twoEnvCover_alg_same]

open GroupIso.W13Glue in
-- `Deep/W13Glue/Ker*`: the invariant `KerI` and its preservation by the children of the steps.
#assert_proved kerI_frame ch_one_mem kerI_root kerI_eq kerI_argFactorAll kerI_transFactor
  kerI_of_dims kerI_trivInst kerI_trivFib kerI_fibT mv_one' compF_one_shift mv_compF_id L_eq_one
  kerI_fibInst cocycleOK_childInst kerI_childInst kerI_qCall kerI_fCall kerOut_g1 kerI_rCall
  kerI_qCallG kerI_fCallG kerOut_g4 kerOut_g5 kerI_tCall kerI_ordinary kerI_augC kerI_qT
  kerOut_tStep child_kerI

open GroupIso.ThreeTensor.W3Deep in
-- `Deep/Steps`: Step G7 from its remaining alternatives, and Step G7 with the tensor reductions.
#assert_proved g7Hyp_of_in g7Loc_of_core origKids_congr g7Full_spec

-- The invariants along the run (through the solvability of the system of Step G6).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.reach_inv_ker [GroupIso.W11Deep.g6_cubic]

-- `g7_run`, reduced to `g7_core_run` (and, through Steps T1 and T4, the §6 sub-step of
-- `transport:degree-two-evaluation`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_run
  [GroupIso.ThreeTensor.W3Deep.g7_core_run, GroupIso.W11Deep.g6_cubic,
    GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_steps
  [GroupIso.ThreeTensor.W3Deep.g7_core_run, GroupIso.W11Deep.g6_cubic,
    GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_core_run,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
