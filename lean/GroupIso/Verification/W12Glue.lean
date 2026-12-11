import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 12, key `Glue`:

* `GroupIso.W11Deep.g2_exit` (Step G2 with the exit property of `tensor:degree-two-exit`) is proved from `W11DeepG2.step_G2_pres`. Its exit property
  `GroupIso.W11Deep.G2ExitOK` now assumes that the call lists its original spaces
  (`W11DeepG2.OrigListed`, `tensor:state`, `tensor:degree-two-exit`); `g2_exit` and `G2ExitOK` moved to
  `GroupIso/ThreeTensor/TTI2/Deep/G6/G2Exit.lean`.
* On the calls of a run of the dispatcher of `deep_steps_g8` this hypothesis is proved
  (`GroupIso.ThreeTensor.W3Deep.reach_tinv_origInv`) from the invariant `W12Glue.OrigInv`
  (`Deep/W12Glue/Orig.lean`): every call carries the original spaces of its parent (Steps G1, G4,
  G5 by their shapes, Steps G7 and T0–T4 by the new field `G7OK.orig`).
* `GroupIso.ThreeTensor.W3Deep.g7_steps` is proved from the remaining sub-step
  `GroupIso.ThreeTensor.W3Deep.g7_run` (Step G7 and Steps T0, T2–T4 with their local
  specifications `G7Loc`, `W12Glue.TSpec`, and the facts `RunOK` about the calls of a run: the
  restriction of the translations to the kernel, the action through the original spaces, and the
  cost lists), with the proved Step T1 (`W11DeepT.t1With`) and the proved local step of the tensor
  reductions (`W11DeepT.tStep`) plugged in (`Deep/W12Glue/G7.lean`). Step T1 uses an algorithm of
  `transport:degree-two-evaluation`, which rests on the sub-step
  `GroupIso.W11Cogen.twoEnvCover_alg_same` of §6.
-/

namespace GroupIso.Verification

-- Step G2 with its exit property.
#assert_proved GroupIso.W11Deep.g2_exit

open GroupIso.W12Glue in
-- `Deep/W12Glue/Orig`: the calls list their original spaces.
#assert_proved sum_456_le origSum_le_sum origListed_of_origInv origInv_of_zero origInv_root
  origInv_initChild origInv_resetChild origInv_of_carries origInv_trivFib child_origInv

open GroupIso.W12Glue in
-- `Deep/W12Glue/G7`: Step G7 with the tensor reductions, Step T1 plugged in.
#assert_proved end_one_comm glin_comm_of_eq_one centralQuotCard_le_one two_le_of_largeCl
  sameFrame_tCall SameFrame.trans SameFrame.book SameFrame.pOf SameFrame.d SameFrame.field
  SameFrame.grp SameFrame.init SameFrame.irr SameFrame.prim SameFrame.largeCl SameFrame.notPaper
  SameFrame.smaller SameFrame.imgCard SameFrame.origCard SameFrame.carries argFactor_of_all
  SameFrame.argFactorAll coreOf_polyTime g7Of_polyTime fib7Of_polyTime coreOf_ok tStep_origKids
  g7Of_ord

-- `Deep/Steps`: the congruence of `OrigKids`, and the run invariant (which uses the solvability
-- of the system of Step G6, `W11Deep.g6_solvable`, proved from `W11Deep.g6_cubic`).
#assert_proved GroupIso.ThreeTensor.W3Deep.origKids_congr
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.reach_tinv_origInv [GroupIso.W11Deep.g6_cubic]

-- `g7_steps`, reduced to `g7_run` (and, through Step T1, the §6 sub-step of
-- `transport:degree-two-evaluation`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_steps
  [GroupIso.ThreeTensor.W3Deep.g7_run, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g8
  [GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_run,
    GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_run,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
