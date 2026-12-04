import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 14, key `Run`:

* The measure `ν` of the distinct selected natural types (`tensor:tensor-details`) is defined
  (`GroupIso.W14Run.nu`, `TTI2/Deep/W14Run/Nu.lean`) from the types of the six occurrences (the
  arguments and their formal duals, `tensor:g7-image-budget`) for the selected classical product of
  Step G6 (`W14Run.SameType`).
* The path argument of `tensor:g7-image-budget` is proved
  (`W14Run.segLists6_of_nu`, `TTI2/Deep/W14Run/Path.lean`): from the counts of the lists of Steps
  G6, G7, T0–T4 (`W14Run.CountRun`), the argument dimensions of their children (`W14Run.DimRun`)
  and the charges `W14Run.NuRun` (types only merge; a list followed by another list in its
  segment is a high-rank choice paid by the decrease of `ν`), part (ii) of
  `tensor:recursive-call-bounds` holds for these lists (`W7Deep.SegLists6`, constant `512`; `1024`
  since wave 15, see `Verification/W15Glue.lean`).
* The local charges of the tensor reductions are proved (`TTI2/Deep/W14Run/Local.lean`): Step T1
  lists at most `p^{dim A₁}` images, Step T4 one coset (`W14Run.tStep_count`), and their children
  keep the argument dimensions (`W14Run.tStep_kidsDim`).
* `GroupIso.ThreeTensor.W3Deep.g7_core_run` is restated: the fields `lists_init`, `lists_reset` of
  `RunCore` are replaced by the charges `RunCore.nu`, and the local conditions
  `W14Run.KidsDim` (for `core`) and `W14Run.T0Count` (for `t0`) are added. `g7_run` proves the
  lists from them. The reductions recorded in `Verification/W13Glue.lean` (`g7_run`, `g7_steps`,
  `tensor_deep` modulo `g7_core_run`, `g6_cubic` and `twoEnvCover_alg_same`) are unchanged.
-/

namespace GroupIso.Verification

open GroupIso.W14Run in
-- `Deep/W14Run/Nu`: the measure `ν` and its elementary facts.
#assert_proved mem_reps card_reps_le reps_mono sum_occ_loss nu_le_of_reps_eq

open GroupIso.W14Run in
-- `Deep/W14Run/Path`: the path argument of `tensor:g7-image-budget`.
#assert_proved segPathW_reach tlen_of_two dim_le_ref dimSum_le_refSum minDim_le_minRef dimSum_mono
  lossSum_eq charge_le pInv_extend pOf_path kid_dim_le pInv_step pInv_of pInv_bound
  segLists6_of_nu

open GroupIso.W14Run in
-- `Deep/W14Run/Local`: the local charges of the tensor reductions.
#assert_proved t1_count t4With_count minDim_eq_d0 tStep_count tStep_kidsDim

-- `g7_run`, reduced to the restated `g7_core_run`.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_run
  [GroupIso.ThreeTensor.W3Deep.g7_core_run, GroupIso.W11Deep.g6_cubic,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
