import GroupIso.Deg2.W5Cl.Glue
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 8, key `ClTwo`:

* `W7ClTwo.two_model_ambient` (Steps C3–C4 of the classical solver in characteristic `2` on the
  coordinates of the target model, `family:projected-equation-construction`) is reduced
  (`W8ClTwo.two_model_ambient_of_steps`, `Deg2/W8ClTwo/Glue.lean`) to the scalar shifts
  `W8ClTwo.two_shifts` (algorithmic sub-step, `family:projected-equation-construction`) and the branches
  `W8ClTwo.two_branch` (`family:projected-equation-construction`): the answer is the list of the cosets of the branches
  `z = y + c` of the listed shifts, with the local denominator `W8ClTwo.locDen`
  (`Deg2/W8ClTwo/Defs.lean`).
* `W8ClTwo.two_branch` is proved (`Deg2/W8ClTwo/Steps.lean`) from the algorithmic sub-step
  `W8ClTwo.two_forms` (the form equations of a branch with the additive data of the `I_0`
  coordinates, `family:projected-equation-construction`, `Deg2/W8ClTwo/Forms.lean`) and the additive residual step
  `W8ClTwo.resAlg` (with `struct:additive-kernel`; `Residual*.lean`), which
  is proved: its polynomial time and its correctness. It uses `Cited.sims71_normalClosure`, already
  among the axioms of `GroupIso.headline`.

Wave 10 (`Verification/W10Shifts.lean`) restated the three steps: the branches use the branch
denominator `W8ClTwo.brDen` and the shifts are listed modulo `W8ClTwo.locDenA`; `two_forms` and
`two_branch` are proved, and so is `two_shifts` (with the algorithm `W10Shifts.shiftAlg2`), so the
characteristic-two ambient step is proved. The assertions below still hold.
-/

namespace GroupIso.Verification

-- `W8ClTwo/Defs`: the local denominator and the union of the branches.
#assert_proved GroupIso.W8ClTwo.sqLoc GroupIso.W8ClTwo.sqLoc_le_sqDen GroupIso.W8ClTwo.locDenS
  GroupIso.W8ClTwo.locDenS_le_den GroupIso.W8ClTwo.locDen GroupIso.W8ClTwo.locDen_le_den
  GroupIso.W8ClTwo.vget_add' GroupIso.W8ClTwo.unflat_add' GroupIso.W8ClTwo.branches_union'

-- `W8ClTwo/Glue`: the ambient step from the scalar shifts and the branches.
#assert_proved GroupIso.W8ClTwo.twoAmb GroupIso.W8ClTwo.twoAmb_polyTime

-- `W8ClTwo/Residual*`: the additive residual step.
#assert_proved GroupIso.W8ClTwo.resAlg GroupIso.W8ClTwo.resAlg_polyTime
  GroupIso.W8ClTwo.resAlg_spec GroupIso.W8ClTwo.resOut_polyTime GroupIso.W8ClTwo.akIn_polyTime
  GroupIso.W8ClTwo.permOfL_polyTime GroupIso.W8ClTwo.nPts_polyTime
  GroupIso.W8ClTwo.mulM_polyTime GroupIso.W8ClTwo.powPermL_polyTime
  GroupIso.W8ClTwo.prodLiftsL_polyTime GroupIso.W8ClTwo.colsL_polyTime
  GroupIso.W8ClTwo.unitIdx_polyTime GroupIso.W8ClTwo.matOfPermK_polyTime
  GroupIso.W8ClTwo.tupOfPermL_polyTime GroupIso.W8ClTwo.tupMulL_polyTime
  GroupIso.W8ClTwo.length_mulM_le GroupIso.W8ClTwo.mulM_rep GroupIso.W8ClTwo.range_rep
  GroupIso.W8ClTwo.powPermL_rep GroupIso.W8ClTwo.prodLifts_succ GroupIso.W8ClTwo.map_prodLifts
  GroupIso.W8ClTwo.prodLiftsL_rep GroupIso.W8ClTwo.wB_bound GroupIso.W8ClTwo.ιW
  GroupIso.W8ClTwo.ιW_injective GroupIso.W8ClTwo.permOfL_rep GroupIso.W8ClTwo.unitL_digit
  GroupIso.W8ClTwo.decVec_unitL GroupIso.W8ClTwo.matOfPermK_decode GroupIso.W8ClTwo.prL_Γw
  GroupIso.W8ClTwo.tupMulL_rep GroupIso.W8ClTwo.colsL_mulVec GroupIso.W8ClTwo.pow_ofAdd
  GroupIso.W8ClTwo.prodLifts_ofAdd GroupIso.W8ClTwo.forall₂_imp_mem

-- The reductions of the target.
#assert_proved_modulo GroupIso.W8ClTwo.two_branch [GroupIso.W8ClTwo.two_forms]
#assert_proved_modulo GroupIso.W8ClTwo.two_model_ambient_of_steps
  [GroupIso.W8ClTwo.two_shifts, GroupIso.W8ClTwo.two_forms]
#assert_proved_modulo GroupIso.W7ClTwo.two_model_ambient
  [GroupIso.W8ClTwo.two_shifts, GroupIso.W8ClTwo.two_forms]
#assert_proved_modulo GroupIso.W7ClTwo.cl_ambient_two_of_model
  [GroupIso.W8ClTwo.two_shifts, GroupIso.W8ClTwo.two_forms]
#assert_proved_modulo GroupIso.W5Cl.cl_ambient_two
  [GroupIso.W8ClTwo.two_shifts, GroupIso.W8ClTwo.two_forms]

end GroupIso.Verification
