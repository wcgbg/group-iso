import GroupIso.MatrixGroup.LC.LocalSteps
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, key `Local`: the block action and lifts of item 1 of
`thm:large-component`, `GroupIso.MatrixGroup.LC.block_action` (`matrix:step-2-large-local-components-diagonal-links`, proof of `thm:group-1`, `app:matrix-operations`) and `GroupIso.MatrixGroup.LC.lift_gens` (`sec:matrix-group`, `app:matrix-operations`), both proved from the cited permutation-group operations
(`Cited.sims71_pointwiseStabilizer`, `Cited.sims71_order`, `Cited.sims71_membership`) in
`MatrixGroup/LC/LocalBlk*.lean` (namespace `GroupIso.MatrixGroup.W3Local`). The output format and
specification moved unchanged to `MatrixGroup/LC/LocalStepsDefs.lean`. -/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.MatrixGroup.LC.block_action GroupIso.MatrixGroup.LC.lift_gens
#assert_axioms GroupIso.MatrixGroup.LC.block_action
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.sims71_order,
    GroupIso.Cited.sims71_pointwiseStabilizer]
#assert_axioms GroupIso.MatrixGroup.LC.lift_gens
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.sims71_membership]

-- `LC/LocalBlkPerm`: the action of `H` on its blocks, and the disjoint union `F_p^d ⊔ blocks`.
#assert_proved GroupIso.MatrixGroup.W3Local.lSpanL GroupIso.MatrixGroup.W3Local.uSpanL
  GroupIso.MatrixGroup.W3Local.vecSpan_lSpanL GroupIso.MatrixGroup.W3Local.vecSpan_append'
  GroupIso.MatrixGroup.W3Local.vecSpan_uSpanL GroupIso.MatrixGroup.W3Local.exists_blockIdx
  GroupIso.MatrixGroup.W3Local.U_eq_of_idx GroupIso.MatrixGroup.W3Local.blockIdx_nodup
  GroupIso.MatrixGroup.W3Local.flag_mono GroupIso.MatrixGroup.W3Local.U_injective
  GroupIso.MatrixGroup.W3Local.exists_image GroupIso.MatrixGroup.W3Local.blkFun
  GroupIso.MatrixGroup.W3Local.blkFun_spec GroupIso.MatrixGroup.W3Local.blkFun_eq
  GroupIso.MatrixGroup.W3Local.blkFun_mul GroupIso.MatrixGroup.W3Local.blkFun_one
  GroupIso.MatrixGroup.W3Local.blkPermHom GroupIso.MatrixGroup.W3Local.blkPermHom_apply
  GroupIso.MatrixGroup.W3Local.blkPermHom_fix_iff GroupIso.MatrixGroup.W3Local.spanEqL
  GroupIso.MatrixGroup.W3Local.blkImgL GroupIso.MatrixGroup.W3Local.blkPerm
  GroupIso.MatrixGroup.W3Local.spanEqL_iff GroupIso.MatrixGroup.W3Local.vecSpan_map_mulVecF
  GroupIso.MatrixGroup.W3Local.find?_eq_some_of_unique GroupIso.MatrixGroup.W3Local.blkPerm_rep
  GroupIso.MatrixGroup.W3Local.pairL GroupIso.MatrixGroup.W3Local.sumPermHom
  GroupIso.MatrixGroup.W3Local.sumPermHom_injective GroupIso.MatrixGroup.W3Local.sumPermHom_left
  GroupIso.MatrixGroup.W3Local.sumPermHom_right GroupIso.MatrixGroup.W3Local.pairL_rep
  GroupIso.MatrixGroup.W3Local.pairHomN GroupIso.MatrixGroup.W3Local.pairHomN_injective
  GroupIso.MatrixGroup.W3Local.pairHomN_fix_iff

-- `LC/LocalBlkAlg`: the algorithms.
#assert_proved GroupIso.MatrixGroup.W3Local.basV GroupIso.MatrixGroup.W3Local.basL
  GroupIso.MatrixGroup.W3Local.blkMatL GroupIso.MatrixGroup.W3Local.stabGensL
  GroupIso.MatrixGroup.W3Local.stabGrp GroupIso.MatrixGroup.W3Local.stabLifts
  GroupIso.MatrixGroup.W3Local.blkMats GroupIso.MatrixGroup.W3Local.blkGrp
  GroupIso.MatrixGroup.W3Local.blockAlg GroupIso.MatrixGroup.W3Local.liftOne
  GroupIso.MatrixGroup.W3Local.liftAlg

-- `LC/LocalBlkSpec`: permutation groups, lifts and the linear algebra of one block.
#assert_proved GroupIso.MatrixGroup.W3Local.map_decPerm_of_forall₂
  GroupIso.MatrixGroup.W3Local.genGroup_eq_map GroupIso.MatrixGroup.W3Local.eval_stab_iff
  GroupIso.MatrixGroup.W3Local.eval_memb GroupIso.MatrixGroup.W3Local.forall₂_pmap
  GroupIso.MatrixGroup.W3Local.map_val_pmap GroupIso.MatrixGroup.W3Local.exists_isLift_of_isUnit
  GroupIso.MatrixGroup.W3Local.exists_forall₂_isLift
  GroupIso.MatrixGroup.W3Local.isUnit_det_of_isLift GroupIso.MatrixGroup.W3Local.mem_of_mem_getD
  GroupIso.MatrixGroup.W3Local.uSpanL_wf GroupIso.MatrixGroup.W3Local.span_basV
  GroupIso.MatrixGroup.W3Local.basOK_card GroupIso.MatrixGroup.W3Local.basOK_le
  GroupIso.MatrixGroup.W3Local.basL_basOK GroupIso.MatrixGroup.W3Local.basL_wf
  GroupIso.MatrixGroup.W3Local.decMat_blkMatL GroupIso.MatrixGroup.W3Local.blkMatL_rel
  GroupIso.MatrixGroup.W3Local.blkMatL_wf GroupIso.MatrixGroup.W3Local.blkMatL_isLift

-- `LC/LocalBlkCorrect`: the specifications of the algorithms.
#assert_proved GroupIso.MatrixGroup.W3Local.PSSpec GroupIso.MatrixGroup.W3Local.OrdSpec
  GroupIso.MatrixGroup.W3Local.MembSpecL GroupIso.MatrixGroup.W3Local.stabLifts_spec
  GroupIso.MatrixGroup.W3Local.blockAlg_spec GroupIso.MatrixGroup.W3Local.liftOne_spec
  GroupIso.MatrixGroup.W3Local.liftAlg_spec

-- `LC/LocalBlkPolyTime`: polynomial time.
#assert_proved GroupIso.MatrixGroup.W3Local.matTuple_polyTime
  GroupIso.MatrixGroup.W3Local.p_polyTime GroupIso.MatrixGroup.W3Local.d_polyTime
  GroupIso.MatrixGroup.W3Local.gens_polyTime GroupIso.MatrixGroup.W3Local.budget_polyTime
  GroupIso.MatrixGroup.W3Local.blockIdx_polyTime GroupIso.MatrixGroup.W3Local.lSpanL_polyTime
  GroupIso.MatrixGroup.W3Local.uSpanL_polyTime GroupIso.MatrixGroup.W3Local.spanEqL_polyTime
  GroupIso.MatrixGroup.W3Local.blkPerm_polyTime' GroupIso.MatrixGroup.W3Local.pairL_polyTime'
  GroupIso.MatrixGroup.W3Local.allVecs_polyTime' GroupIso.MatrixGroup.W3Local.vecPermL_polyTime'
  GroupIso.MatrixGroup.W3Local.normF_polyTime' GroupIso.MatrixGroup.W3Local.permGrp_polyTime'
  GroupIso.MatrixGroup.W3Local.addU_polyTime' GroupIso.MatrixGroup.W3Local.basL_polyTime'
  GroupIso.MatrixGroup.W3Local.blkMatL_polyTime' GroupIso.MatrixGroup.W3Local.stabGrp_polyTime
  GroupIso.MatrixGroup.W3Local.stabLifts_polyTime GroupIso.MatrixGroup.W3Local.blkMats_polyTime
  GroupIso.MatrixGroup.W3Local.blkGrp_polyTime' GroupIso.MatrixGroup.W3Local.blockAlg_polyTime
  GroupIso.MatrixGroup.W3Local.encQY GroupIso.MatrixGroup.W3Local.liftOne_polyTime
  GroupIso.MatrixGroup.W3Local.liftAlg_polyTime

end GroupIso.Verification
