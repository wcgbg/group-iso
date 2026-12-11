import GroupIso.Deg2.W5Cl.Glue
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 7, key `ClTwo`:

* `W5Cl.cl_ambient_two` (Steps C3–C4 of the classical solver in characteristic `2`, `family:projected-equation-construction`) is reduced (`W7ClTwo.cl_ambient_two_of_model`, `Deg2/W7ClTwo/Glue.lean`) to the
  algorithmic sub-step `W7ClTwo.two_model_ambient` (`Deg2/W7ClTwo/Model.lean`): the ambient step on
  the coordinates of the characteristic-two target model (`family:projected-equation-construction`), with cosets in the
  ambient group `W7ClTwo.qInv`.
* Proved: the ambient group `W7ClTwo.qInv` (the elements of `∏_i GL(V_i)` preserving every bilinear
  and every quadratic form on `W⁺` preserved by `D`; `family:projected-equation-construction`) and the
  index of `D` in it, `W7ClTwo.qInv_index_of_valid` (`family:derived-filter-construction`, with
  `family:classical-characters`), in every characteristic. In characteristic `2` it uses
  the description `Ω(Q) = ker Δ` of [Taylor92] (`Cited.taylor92_omega_two`), which
  `GroupIso.headline` now depends on.
* The helpers `W5Cl.sizeL`, `W5Cl.mdimL`, `W5Cl.modelVec` and `W5Cl.isoVia_iff` moved unchanged
  from `Deg2/W5Cl/Glue.lean` to `Deg2/W5Cl/ModelRead.lean`.
-/

namespace GroupIso.Verification

-- `W7ClTwo/QInv`: the ambient group `qInv` and the index of `D` in it (`family:derived-filter-construction`).
#assert_proved GroupIso.W7ClTwo.qf GroupIso.W7ClTwo.qf_mul_transpose GroupIso.W7ClTwo.PresQ
  GroupIso.W7ClTwo.DInvQ GroupIso.W7ClTwo.qInv GroupIso.W7ClTwo.grp_le_qInv
  GroupIso.W7ClTwo.qInv_le_gInv GroupIso.W7ClTwo.transpose_ιL_mul_ιL GroupIso.W7ClTwo.qf_single
  GroupIso.W7ClTwo.presQ_single_iff GroupIso.W7ClTwo.presQ_dual_iff
  GroupIso.W7ClTwo.mem_full_of_bform_q GroupIso.W7ClTwo.qformHom GroupIso.W7ClTwo.qf_qform
  GroupIso.W7ClTwo.dInvQ_qform GroupIso.W7ClTwo.tAct_quad GroupIso.W7ClTwo.exists_full_q
  GroupIso.W7ClTwo.qInv_index_of_valid

-- `W7ClTwo/Glue`: the characteristic-two ambient step from the target coordinates.
#assert_proved GroupIso.W7ClTwo.twoAm GroupIso.W7ClTwo.twoAm_polyTime

-- The reduction of the target.
#assert_proved_modulo GroupIso.W7ClTwo.cl_ambient_two_of_model
  [GroupIso.W7ClTwo.two_model_ambient]
#assert_proved_modulo GroupIso.W5Cl.cl_ambient_two [GroupIso.W7ClTwo.two_model_ambient]

end GroupIso.Verification
