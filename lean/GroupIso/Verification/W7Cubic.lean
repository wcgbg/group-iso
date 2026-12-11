import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.Verification.Audit

/-! Axiom audit for wave 7, key `Cubic`: the detection property of `cubic:detection`
(`cubic:detection`). `W4Cubic.cubic_targets_detect` is reduced to
`W4Cubic.target_simple_detect`, the same assertion for a simple subquotient of a single target
(the highest-weight argument of `cubic:detection`; since wave 8 proved modulo
`W8Cubic.fp_detect_two_one`, see `Verification/W8Cubic.lean`): a simple subquotient of the tensor
module of a head instance is isomorphic to a simple subquotient of one component of its
fixed-copies decomposition (`ThreeTensor/Alg3/W7Cubic/Subquot.lean`, `Shape.lean`); the components
of degree at most two are annihilated by every element of the group algebra annihilating `W₂`
(`W4Cubic.low_comp_ann`); a cubic component is a computed target
(`ThreeTensor/Alg3/W7Cubic/Target.lean`). -/

namespace GroupIso.Verification

-- `W7Cubic/Subquot.lean`: simple subquotients and their isomorphisms.
#assert_proved GroupIso.W7Cubic.Inv GroupIso.W7Cubic.SQ GroupIso.W7Cubic.SQIso
  GroupIso.W7Cubic.gact GroupIso.W7Cubic.Inv.sup GroupIso.W7Cubic.Inv.inf
  GroupIso.W7Cubic.inv_ker GroupIso.W7Cubic.inv_map GroupIso.W7Cubic.gact_mem
  GroupIso.W7Cubic.map_gact GroupIso.W7Cubic.sqIso_trans GroupIso.W7Cubic.sqIso_symm
  GroupIso.W7Cubic.SQ.of_sqIso GroupIso.W7Cubic.gact_sqIso GroupIso.W7Cubic.sqIso_of_equiv
  GroupIso.W7Cubic.inv_map_equiv GroupIso.W7Cubic.sq_split

-- `W7Cubic/Shape.lean`: simple subquotients of a tensor module come from its components.
#assert_proved GroupIso.W7Cubic.blockSum_mulVec_castAdd' GroupIso.W7Cubic.blockSum_mulVec_natAdd'
  GroupIso.W7Cubic.blockSum_apply_castAdd GroupIso.W7Cubic.blockSum_apply_natAdd
  GroupIso.W7Cubic.gact_toLin' GroupIso.W7Cubic.shapeAct GroupIso.W7Cubic.compAct
  GroupIso.W7Cubic.shape_component GroupIso.W7Cubic.comp_ann

-- `W7Cubic/Target.lean`: a cubic component of the head tensor module is a computed target.
#assert_proved GroupIso.W7Cubic.slotOf GroupIso.W7Cubic.tripOf GroupIso.W7Cubic.slotOf_mem
  GroupIso.W7Cubic.tripOf_mem GroupIso.W7Cubic.factorMat_zmod GroupIso.W7Cubic.slot_factor
  GroupIso.W7Cubic.tgt_L_kron GroupIso.W7Cubic.tgt_D_eq GroupIso.W7Cubic.comp_target_equiv

-- `CubicTgtMath.lean`: the components of degree at most two are annihilated.
#assert_proved GroupIso.W4Cubic.mem_catalog_of_lt GroupIso.W4Cubic.low_comp_ann

-- The target and its consumers.
#assert_proved_modulo GroupIso.W4Cubic.cubic_targets_detect [GroupIso.W4Cubic.target_simple_detect]
#assert_proved_modulo GroupIso.W4Cubic.targets_detect [GroupIso.W4Cubic.target_simple_detect]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.cubic_detection
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab,
    GroupIso.W4Cubic.target_simple_detect]

end GroupIso.Verification
