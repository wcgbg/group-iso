import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 9, key `Deep`: Step G6 of `tensor:algorithm` (`tensor:G6`) is
constructed (`GroupIso/ThreeTensor/TTI2/Deep/G6/`): the selected classical product `D` of
`thm:large-component`(3) for the joint action of the current group on the three arguments
(`GroupIso.W9Deep.dG`), the invariant pairings `B_i = (V_j ⊗ V_l)^D` and the pairing submodule
`J(Z)` (`GroupIso.W9Deep.jBasis`, `tensor:pairing-map-its-parameters`), the change of origin `b`
(`GroupIso.W9Deep.bVec`, `tensor:G6`) and the translated comparison
`(tensor:origin-update)` (`GroupIso.W9Deep.tCall`). It is computed in polynomial time, and the
translated comparison is a valid call satisfying the invariant, with the transporter of the call
(the last assertion of `tensor:affine-normalization`, `tensor:change-origin-h`),
and, when its system is solvable, its listed translations lie in the span of `J(Z)`
(`GroupIso.W9Deep.tCall_c_mem_span`, `tensor:change-origin-h`).
`GroupIso.ThreeTensor.W3Deep.deep_steps_g6` is proved from these and the remaining sub-step
`GroupIso.ThreeTensor.W3Deep.deep_steps_g7` (Steps G2 (presentation), G7 and T0–T4 on the
translated comparison, the solvability of the system of Step G6, and the cost bound of the
candidate lists).
-/

namespace GroupIso.Verification

open GroupIso.W9Deep in
-- `G6/PolyTime`: polynomial time of the construction of Step G6.
#assert_proved jGens_polyTime jInst_polyTime jLC_polyTime lcAlg_polyTime dG_polyTime
  blkJ_polyTime kronJ_polyTime bRows_polyTime bSp_polyTime jPart_polyTime jBasis_polyTime
  lZ_polyTime sysMat_polyTime sysRhs_polyTime bVec_polyTime tInst_polyTime tCall_polyTime

open GroupIso.W9Deep in
-- `G6/Trans`: the translated comparison is valid, satisfies the invariant and has the
-- transporter of the call; the specifications of a local step transfer to the call.
#assert_proved spanVecs_units gData_rel cocycleOK_tInst tInst_valid trans_tInst tr_tInst
  tr_tCall tinv_tInst tinv_tCall splitOK_transfer locCorrect_transfer g5Keep_transfer
  carriesOrig_tCall imgCard_tCall origCard_tCall

open GroupIso.W9Deep in
-- `G6/Solve`: when the system of Step G6 is solvable, the translations after the change of origin
-- lie in the span of the listed vectors of `J(Z)`.
#assert_proved getD_flatMap_range wF_mem sysRow_dot tC_mem_span bVec_eq tCall_c_mem_span

-- The progress of the children transfers from the translated comparison to the call.
#assert_proved GroupIso.ThreeTensor.W3Deep.g5Shape_tCall

-- Steps G2 (presentation), G6, G7 and T0–T4, reduced to the sub-step after the origin update.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g6
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g7]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_after_g5
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g7]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g7]

end GroupIso.Verification
