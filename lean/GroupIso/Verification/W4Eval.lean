import GroupIso.Deg2.Ctrl.Main
import GroupIso.Verification.Audit

/-!
# Audit of wave 4, key `Eval`: `transport:tree-general` on the evaluation problem

`GroupIso.Deg2.W3Eval.tree_general_eval` (`transport:tree-general`, proof of `transport:tree-general`, and its use in the
proof of `transport:degree-two-evaluation`; moved, unchanged, to `Deg2/Ctrl/Tree.lean`)
is proved from

* `GroupIso.Deg2.W4Eval.solve_correct_inv` (`Deg2/Ctrl/EvalEngine.lean`, proved): the recursion
  `rewrite:common-algorithm` is correct when its local step is only known on the calls satisfying
  an invariant that the root call has and the steps preserve (here: at most two active factors per
  summand);
* `GroupIso.Deg2.W4Eval.eval_root` (proved): the root call, with the catalogue modules written in
  bases adapted to their summands and declared auxiliary (`Deg2/Ctrl/EvalRoot*.lean`,
  `EvalBasis.lean`, `EvalLine.lean`);
* `GroupIso.Deg2.W4Eval.step_flag_act` and `step_split_act` (proved): steps R1 and R3 keep at most
  two active factors per summand (`Deg2/Ctrl/EvalFlag.lean`, `EvalSplit.lean`);
* `GroupIso.Deg2.W4Eval.step_prepare_act`: step R2 keeps at most two active factors per summand
  (`Deg2/Ctrl/EvalPrep.lean`), proved modulo the sub-steps of step R2 that are already leaves of
  `GroupIso.headline` through `thm:deg2` (`W3Convert.conv_layers`, `W3Convert.conv_altPres` and
  `thm:alternating-dominant-actions`).

So `tree_general_eval` is no longer a leaf of `headline`, which gains no new leaf and no new cited
axiom.
-/

namespace GroupIso.Verification

-- The target and its sub-steps.
#assert_proved_modulo GroupIso.Deg2.W3Eval.tree_general_eval [GroupIso.Deg2.W4Eval.step_prepare_act]
#assert_proved_modulo GroupIso.Deg2.W4Eval.tree_general_eval [GroupIso.Deg2.W4Eval.step_prepare_act]
#assert_proved_modulo GroupIso.Deg2.W4Eval.step_prepare_act
  [GroupIso.Deg2.W3Convert.conv_layers, GroupIso.Deg2.W3Convert.conv_altPres,
    GroupIso.MatrixGroup.thm_alternating_dominant_actions]
#assert_proved_modulo GroupIso.Deg2.W4Eval.step_prepare_act'
  [GroupIso.Deg2.W3Convert.conv_layers, GroupIso.Deg2.W3Convert.conv_altPres,
    GroupIso.MatrixGroup.thm_alternating_dominant_actions]
#assert_proved_modulo GroupIso.Deg2.transport_degree_two_evaluation
  [GroupIso.Deg2.W4Eval.step_prepare_act, GroupIso.W4R4.local_eval_large]

-- `Deg2/Ctrl/EvalEngine.lean`.
#assert_proved GroupIso.Deg2.W4Eval.SplitInv GroupIso.Deg2.W4Eval.InvF GroupIso.Deg2.W4Eval.AlgsOKI
  GroupIso.Deg2.W4Eval.StepOKI GroupIso.Deg2.W4Eval.StepOKI.mono GroupIso.Deg2.W4Eval.stepOKI_ret
  GroupIso.Deg2.W4Eval.stepOKI_callQ GroupIso.Deg2.W4Eval.stepOKI_nextC
  GroupIso.Deg2.W4Eval.stepOKI_beginSplit GroupIso.Deg2.W4Eval.stepOKI_fibStep
  GroupIso.Deg2.W4Eval.stepOKI_local GroupIso.Deg2.W4Eval.stepOKI_start GroupIso.Deg2.W4Eval.RPreFI
  GroupIso.Deg2.W4Eval.stepOKI_resume GroupIso.Deg2.W4Eval.solve_correct_inv

-- `Deg2/Ctrl/EvalSplit.lean`.
#assert_proved GroupIso.Deg2.W4Eval.filter_length_eq_of_forall₂
  GroupIso.Deg2.W4Eval.activeLe2_lblCall GroupIso.Deg2.W4Eval.activeLe2_qsAlg
  GroupIso.Deg2.W4Eval.activeLe2_fsAlg

-- `Deg2/Ctrl/EvalFlag.lean`.
#assert_proved GroupIso.Deg2.W4Eval.activeLe2_gradeCall GroupIso.Deg2.W4Eval.activeLe2_findR1

-- `Deg2/Ctrl/EvalPrep.lean`.
#assert_proved GroupIso.Deg2.W4Eval.convOK_gen GroupIso.Deg2.W4Eval.filter_length_le_of_imp
  GroupIso.Deg2.W4Eval.activeLe2_dropCall GroupIso.Deg2.W4Eval.activeLe2_substCall
  GroupIso.Deg2.W4Eval.activeLe2_convAlg

-- `Deg2/Ctrl/EvalBasis.lean`.
#assert_proved GroupIso.Deg2.W4Eval.InvOK GroupIso.Deg2.W4Eval.biMat_mul_bMatI
  GroupIso.Deg2.W4Eval.conjRepI GroupIso.Deg2.W4Eval.conjRep_applyI GroupIso.Deg2.W4Eval.facOK_biI
  GroupIso.Deg2.W4Eval.facOK_bI GroupIso.Deg2.W4Eval.tM_mul_tInvMI
  GroupIso.Deg2.W4Eval.tInvM_mul_tMI GroupIso.Deg2.W4Eval.dec_tInvOfI GroupIso.Deg2.W4Eval.dec_tOfI
  GroupIso.Deg2.W4Eval.tInvM_injectiveI GroupIso.Deg2.W4Eval.tM_injectiveI
  GroupIso.Deg2.W4Eval.bcI_vec GroupIso.Deg2.W4Eval.bcI_span GroupIso.Deg2.W4Eval.bcI_N
  GroupIso.Deg2.W4Eval.bcI_P GroupIso.Deg2.W4Eval.bcI_c GroupIso.Deg2.W4Eval.bcI_x
  GroupIso.Deg2.W4Eval.bcI_y GroupIso.Deg2.W4Eval.bcI_rep GroupIso.Deg2.W4Eval.bcCall_DI
  GroupIso.Deg2.W4Eval.bcCall_HI GroupIso.Deg2.W4Eval.bcCall_mI GroupIso.Deg2.W4Eval.bcCall_dI
  GroupIso.Deg2.W4Eval.bcI_L GroupIso.Deg2.W4Eval.bcI_L_mulVec GroupIso.Deg2.W4Eval.bcI_cocycle
  GroupIso.Deg2.W4Eval.bcI_valid GroupIso.Deg2.W4Eval.bcI_trans

-- `Deg2/Ctrl/EvalRootDef.lean`.
#assert_proved GroupIso.Deg2.W4Eval.encLen_base_le GroupIso.Deg2.W4Eval.sumBases
  GroupIso.Deg2.W4Eval.evalPar GroupIso.Deg2.W4Eval.catBasis GroupIso.Deg2.W4Eval.adCat
  GroupIso.Deg2.W4Eval.adE GroupIso.Deg2.W4Eval.kindE GroupIso.Deg2.W4Eval.blocksE
  GroupIso.Deg2.W4Eval.bookE GroupIso.Deg2.W4Eval.instE GroupIso.Deg2.W4Eval.rootE

-- `Deg2/Ctrl/EvalRootPT.lean`.
#assert_proved GroupIso.Deg2.W4Eval.spanBasis_pt' GroupIso.Deg2.W4Eval.encAdIn
  GroupIso.Deg2.W4Eval.sumBases_pt GroupIso.Deg2.W4Eval.catBasis_pt GroupIso.Deg2.W4Eval.adCat_eq
  GroupIso.Deg2.W4Eval.adCat_pt GroupIso.Deg2.W4Eval.encEvT GroupIso.Deg2.W4Eval.evTuple_pt
  GroupIso.Deg2.W4Eval.base_pt GroupIso.Deg2.W4Eval.s_pt GroupIso.Deg2.W4Eval.catTuple_pt
  GroupIso.Deg2.W4Eval.cat_pt GroupIso.Deg2.W4Eval.nR_pt GroupIso.Deg2.W4Eval.summands_pt
  GroupIso.Deg2.W4Eval.baseP_pt GroupIso.Deg2.W4Eval.baseDims_pt GroupIso.Deg2.W4Eval.baseShape_pt
  GroupIso.Deg2.W4Eval.adE_pt GroupIso.Deg2.W4Eval.instE_pt GroupIso.Deg2.W4Eval.kindE_eq
  GroupIso.Deg2.W4Eval.kindE_pt GroupIso.Deg2.W4Eval.encBlIn GroupIso.Deg2.W4Eval.blocksE_eq
  GroupIso.Deg2.W4Eval.blocksE_pt GroupIso.Deg2.W4Eval.pos_eq GroupIso.Deg2.W4Eval.bookE_pt
  GroupIso.Deg2.W4Eval.rootE_pt

-- `Deg2/Ctrl/EvalRootInv.lean`.
#assert_proved GroupIso.Deg2.W4Eval.Rsum GroupIso.Deg2.W4Eval.length_spanBasis
  GroupIso.Deg2.W4Eval.sum_map_eq_sum_fin GroupIso.Deg2.W4Eval.sum_lengths
  GroupIso.Deg2.W4Eval.catBasis_length GroupIso.Deg2.W4Eval.spanVecs_le_of_sub
  GroupIso.Deg2.W4Eval.catBasis_span GroupIso.Deg2.W4Eval.catB GroupIso.Deg2.W4Eval.catB_unit
  GroupIso.Deg2.W4Eval.catB_col GroupIso.Deg2.W4Eval.flatten_getD GroupIso.Deg2.W4Eval.catBs
  GroupIso.Deg2.W4Eval.catBs_getD GroupIso.Deg2.W4Eval.catBs_length
  GroupIso.Deg2.W4Eval.catBs_take_succ GroupIso.Deg2.W4Eval.catBs_sum
  GroupIso.Deg2.W4Eval.catBasis_getD_of_inBlock GroupIso.Deg2.W4Eval.blockSub_map_catB
  GroupIso.Deg2.W4Eval.map_catB_inv GroupIso.Deg2.W4Eval.blockSub_map_conj_catB
  GroupIso.Deg2.W4Eval.rsum_inj GroupIso.Deg2.W4Eval.card_blockPart_le

-- `Deg2/Ctrl/EvalLine.lean`.
#assert_proved GroupIso.Deg2.W4Eval.IsSemi GroupIso.Deg2.W4Eval.isSemi_one
  GroupIso.Deg2.W4Eval.isSemi_mul GroupIso.Deg2.W4Eval.isSemi_pow
  GroupIso.Deg2.W4Eval.semilinear_closure GroupIso.Deg2.W4Eval.pow_pow_mod
  GroupIso.Deg2.W4Eval.card_semilinear_le GroupIso.Deg2.W4Eval.pow_mul_le_pow_two_mul

-- `Deg2/Ctrl/EvalRootPre.lean`.
#assert_proved GroupIso.Deg2.W4Eval.getD_range_map GroupIso.Deg2.W4Eval.getD_range_map_ge
  GroupIso.Deg2.W4Eval.nmod_rootE GroupIso.Deg2.W4Eval.d_rootE GroupIso.Deg2.W4Eval.kindOf_rootE
  GroupIso.Deg2.W4Eval.kindOf_rootE_ge GroupIso.Deg2.W4Eval.blocksOf_rootE
  GroupIso.Deg2.W4Eval.parentOf_rootE GroupIso.Deg2.W4Eval.shape_rootE
  GroupIso.Deg2.W4Eval.compLen_rootE GroupIso.Deg2.W4Eval.facOf_rootE
  GroupIso.Deg2.W4Eval.posList_rootE GroupIso.Deg2.W4Eval.posOf_rootE
  GroupIso.Deg2.W4Eval.usedB_rootCall_iff GroupIso.Deg2.W4Eval.adE_getD
  GroupIso.Deg2.W4Eval.cat_internal GroupIso.Deg2.W4Eval.invOK_adE

-- `Deg2/Ctrl/EvalRoot.lean`.
#assert_proved GroupIso.Deg2.W4Eval.inBlock_single GroupIso.Deg2.W4Eval.blockSub_single
  GroupIso.Deg2.W4Eval.blockPart_single GroupIso.Deg2.W4Eval.filter_length_le_of_imp'
  GroupIso.Deg2.W4Eval.bE GroupIso.Deg2.W4Eval.biE GroupIso.Deg2.W4Eval.bE_mul_biE
  GroupIso.Deg2.W4Eval.biE_mul_bE GroupIso.Deg2.W4Eval.rep_rootE GroupIso.Deg2.W4Eval.bE_cat
  GroupIso.Deg2.W4Eval.bE_other GroupIso.Deg2.W4Eval.cat_internal' GroupIso.Deg2.W4Eval.auxOK_rootE
  GroupIso.Deg2.W4Eval.kindE_le GroupIso.Deg2.W4Eval.kindOf_rootE_le
  GroupIso.Deg2.W4Eval.usedB_of_mem GroupIso.Deg2.W4Eval.bookOK_rootE
  GroupIso.Deg2.W4Eval.dimBudget_rootE GroupIso.Deg2.W4Eval.ssb_mono
  GroupIso.Deg2.W4Eval.hered_rootE GroupIso.Deg2.W4Eval.sizeOK_rootE GroupIso.Deg2.W4Eval.pre_rootE
  GroupIso.Deg2.W4Eval.activeLe2_rootE GroupIso.Deg2.W4Eval.spec_of_post_rootE

-- `Deg2/Ctrl/EvalSteps.lean`.
#assert_proved GroupIso.Deg2.W4Eval.eval_root GroupIso.Deg2.W4Eval.step_flag_act
  GroupIso.Deg2.W4Eval.step_split_act

-- `Deg2/Ctrl/Tree.lean`.
#assert_proved GroupIso.Deg2.W4Eval.bnum_le_of_pre GroupIso.Deg2.W4Eval.vOf_le_of_pre
  GroupIso.Deg2.W4Eval.pow_dims_le_of_pre GroupIso.Deg2.W4Eval.mOf_le_of_pre
  GroupIso.Deg2.W4Eval.wt_le_of_pre GroupIso.Deg2.W4Eval.capE GroupIso.Deg2.W4Eval.fuelF
  GroupIso.Deg2.W4Eval.fuelE GroupIso.Deg2.W4Eval.capE_polyTime GroupIso.Deg2.W4Eval.fuelF_polyTime
  GroupIso.Deg2.W4Eval.fuelE_polyTime GroupIso.Deg2.W4Eval.rootFrameE_polyTime
  GroupIso.Deg2.W4Eval.bounds_evalPar

end GroupIso.Verification
