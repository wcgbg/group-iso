import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 15, key `Glue`:

* `GroupIso.ThreeTensor.W3Deep.g7_core_run` is proved from the case analysis of
  `tensor:affine-reduction` with its charges (`GroupIso.W14G7P.g7_alt_paper`), Step T0 with Steps
  T2, T3 and its charges (`GroupIso.W14T23.t0_exists`, itself reduced to `W14T23.t2_test` and
  `W14T23.t3b_step`) and the new algorithmic sub-step `GroupIso.ThreeTensor.W3Deep.g7_run_facts`:
  the facts `RunCore` about the runs (the kernel translations, `tensor:restriction-c-r`, and the charges
  `W14Run.NuRun` of the lists along a segment, `tensor:g7-image-budget`) for any algorithms `alt`, `t0`
  meeting these local specifications. Since wave 16 `g7_run_facts` is itself proved modulo
  `GroupIso.W16RunFacts.kerComm_local` (through `kerTrans_local`) and
  `GroupIso.ThreeTensor.W3Deep.g7_nu_run` (see
  `Verification/W16RunFacts.lean`); the assertions below, which list `g7_run_facts` as a stop,
  remain correct.
* The local conditions of `g7_core_run` are proved (`TTI2/Deep/W15Glue/Local.lean`): the children
  of `W14G7P.coreOfAlt alt` keep the argument dimensions (`W15Glue.kidsDim_coreOfAlt`), and the
  charges `W14T23.T0Charge` bound the families of Step T0 by `p^{6c}`
  (`W15Glue.t0Count_of_charge`).
* `W14Run.NuRun.high` is restated in the weaker form `2c ≤ 256 (ν - ν')` of the charge
  `W14G7P.NuCharge` (`tensor:g7-image-budget`); the path argument `W14Run.segLists6_of_nu` is reproved
  with the potential constant `512` and the constant `1024` of `W7Deep.SegLists6` (`g7_run` takes
  `Cb = 1024`). The proved statements recorded in `Verification/W14Run.lean` are unchanged in name
  and still proved.
-/

namespace GroupIso.Verification

open GroupIso.W15Glue in
-- `Deep/W15Glue/Local`: the local conditions from the shapes and charges.
#assert_proved kidsDim_coreOfAlt pOf_permC minDim_permC t0Count_of_charge

-- `g7_core_run`, reduced to `g7_run_facts`, `g7_alt_paper`, `t2_test` and `t3b_step` (and, through
-- Step T4, the §6 sub-step `twoEnvCover_alg_same`, as recorded for `t0_exists`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_core_run
  [GroupIso.ThreeTensor.W3Deep.g7_run_facts, GroupIso.W14G7P.g7_alt_paper,
    GroupIso.W14T23.t2_test, GroupIso.W14T23.t3b_step, GroupIso.W11Cogen.twoEnvCover_alg_same]

-- `g7_run` and its consumers, through `g7_core_run`.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_run
  [GroupIso.ThreeTensor.W3Deep.g7_run_facts, GroupIso.W14G7P.g7_alt_paper,
    GroupIso.W14T23.t2_test, GroupIso.W14T23.t3b_step, GroupIso.W11Deep.g6_cubic,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
