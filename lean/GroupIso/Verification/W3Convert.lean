import GroupIso.Deg2.R2.ConvMain
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, key `Convert`: `GroupIso.Deg2.R2.convert` (steps
R2(d)–(e) of `rewrite:common-algorithm`, `rewrite:step-evaluate`, and Appendix `rewrite:conversion`), moved unchanged to `Deg2/R2/ConvMain.lean` and proved there from
`conv_presentations` (`Deg2/R2/ConvPresAt.lean`), through `conv_present`
(`Deg2/R2/ConvPresMain.lean`, with the proved test `movedB` of `Deg2/R2/ConvMoved.lean`), and the
proved steps `conv_drop`
(`Deg2/R2/ConvDropMain.lean`: the algorithm `dropCall`, its polynomial-time certificate and its
correctness) and `conv_subst` (`Deg2/R2/ConvSubst.lean`: the algorithm `substCall`, its
polynomial-time certificate, and its correctness through `transport:preimage-quotient`, the
dimension budget and `transport:hereditary`). `conv_presentations` rests on the algorithmic
sub-steps `conv_layers` (the layer of a converted factor and its blocks) and `conv_altPres` (the
auxiliary permutation module, case (iii)); the presentation by blocks (cases (i)–(ii)), the bounds
of its summand stabilizers and the joint section bound are proved. The only cited axiom used is
`gmp17_simpleSection_bound`, through `sectionBound_perm` (the block permutation image, `thm:alternating-dominant-actions`, in `factor_sectionBound`); `GroupIso.headline` already depends on it. -/

namespace GroupIso.Verification

-- The target, from its sub-steps.
#assert_proved_modulo GroupIso.Deg2.R2.convert [GroupIso.Deg2.W3Convert.conv_layers,
  GroupIso.Deg2.W3Convert.conv_altPres]
#assert_proved_modulo GroupIso.Deg2.W3Convert.conv_present [GroupIso.Deg2.W3Convert.conv_layers,
  GroupIso.Deg2.W3Convert.conv_altPres]
#assert_proved_modulo GroupIso.Deg2.W3Convert.conv_presentations
  [GroupIso.Deg2.W3Convert.conv_layers, GroupIso.Deg2.W3Convert.conv_altPres]

-- The presentations (`Deg2/R2/ConvLayer.lean`, `ConvRB.lean`, `ConvRBGeom.lean`,
-- `ConvBoundAux.lean`, `ConvBound.lean`, `ConvJointGens.lean`, `ConvJointOK.lean`,
-- `ConvFactorAbs.lean`, `ConvFactorSB.lean`, `ConvPresAt.lean`).
#assert_proved GroupIso.Deg2.W3Convert.altDeg_ge_iff GroupIso.Deg2.W3Convert.altLargeB_iff
  GroupIso.Deg2.W3Convert.presKer_eq_matKer
#assert_proved GroupIso.Deg2.W3Convert.rbPres_polyTime GroupIso.Deg2.W3Convert.PresOK.mono
  GroupIso.Deg2.W3Convert.rb_dotP_lt GroupIso.Deg2.W3Convert.wellFormed_matMulP'
  GroupIso.Deg2.W3Convert.unitV_wf' GroupIso.Deg2.W3Convert.spanVecs_unitsL
  GroupIso.Deg2.W3Convert.conjRep_apply GroupIso.Deg2.W3Convert.rbPres_ok
  GroupIso.Deg2.W3Convert.rbHyp_zero
#assert_proved GroupIso.Deg2.W3Convert.inf_block_eq GroupIso.Deg2.W3Convert.map_inf_block
  GroupIso.Deg2.W3Convert.glin_injective GroupIso.Deg2.W3Convert.glin_map_eq
  GroupIso.Deg2.W3Convert.blockSub_map_conj GroupIso.Deg2.W3Convert.blockSub_map_TiT
  GroupIso.Deg2.W3Convert.blockPart_eq_of_eqOn GroupIso.Deg2.W3Convert.rbHyp_layer
#assert_proved GroupIso.Deg2.W3Convert.blockIdx_eq GroupIso.Deg2.W3Convert.blockIdx_sIdx
  GroupIso.Deg2.W3Convert.relIndex_conj GroupIso.Deg2.W3Convert.relIndex_le_of_deleted
  GroupIso.Deg2.W3Convert.unselected_card GroupIso.Deg2.W3Convert.le_blockKer_of_not_moved
  GroupIso.Deg2.W3Convert.layer_bound
#assert_proved GroupIso.Deg2.W3Convert.vOf_le_origDim GroupIso.Deg2.W3Convert.jointGens_eq
  GroupIso.Deg2.W3Convert.ssb_of_sectionBound GroupIso.Deg2.W3Convert.exists_range_of_gens
  GroupIso.Deg2.W3Convert.ssb_quot_of_range
#assert_proved GroupIso.Deg2.W3Convert.ssb_inf GroupIso.Deg2.W3Convert.ssb_of_le
  GroupIso.Deg2.W3Convert.ssb_top GroupIso.Deg2.W3Convert.ssb_ker
  GroupIso.Deg2.W3Convert.matKer_normal GroupIso.Deg2.W3Convert.matKer_eq
  GroupIso.Deg2.W3Convert.ker_le_presKer_rb GroupIso.Deg2.W3Convert.assembled_sectionBound
  GroupIso.Deg2.W3Convert.factor_sectionBound GroupIso.Deg2.W3Convert.jointOK_of
#assert_proved GroupIso.Deg2.W3Convert.sectionBound_mono GroupIso.Deg2.W3Convert.sectionBound_pi
  GroupIso.Deg2.W3Convert.BlockSys.inj GroupIso.Deg2.W3Convert.BlockSys.img_spec
  GroupIso.Deg2.W3Convert.BlockSys.img_one GroupIso.Deg2.W3Convert.BlockSys.img_mul
  GroupIso.Deg2.W3Convert.BlockSys.mem_ker_perm' GroupIso.Deg2.W3Convert.mem_fixJ
  GroupIso.Deg2.W3Convert.fixJ_normal GroupIso.Deg2.W3Convert.sectionBound_fixJ
#assert_proved GroupIso.Deg2.W3Convert.ker_le_of_deleted GroupIso.Deg2.W3Convert.blockKer_normal_stab
  GroupIso.Deg2.W3Convert.sectionBound_of_deleted GroupIso.Deg2.W3Convert.block_item1_or_alt
  GroupIso.Deg2.W3Convert.block_sectionBound GroupIso.Deg2.W3Convert.mk_fixJ_eq
  GroupIso.Deg2.W3Convert.factor_sectionBound'
#assert_proved GroupIso.Deg2.W3Convert.offF_add GroupIso.Deg2.W3Convert.altDegF_eq
  GroupIso.Deg2.W3Convert.altLargeF_eq GroupIso.Deg2.W3Convert.nblocks_polyTime
  GroupIso.Deg2.W3Convert.offF_polyTime GroupIso.Deg2.W3Convert.altDegF_polyTime
  GroupIso.Deg2.W3Convert.altLargeF_polyTime GroupIso.Deg2.W3Convert.presAtOf_polyTime

-- The selection (`Deg2/R2/ConvMoved.lean`) and the assembled presentations
-- (`Deg2/R2/ConvPresMain.lean`).
#assert_proved GroupIso.Deg2.W3Convert.not_movedBy_iff GroupIso.Deg2.W3Convert.opc_conj'
  GroupIso.Deg2.W3Convert.isPGroup_opc GroupIso.Deg2.W3Convert.opc_le_fixSub
  GroupIso.Deg2.W3Convert.single_mem_blockSub GroupIso.Deg2.W3Convert.fix_blockSub
  GroupIso.Deg2.W3Convert.movedBy_liftGroup_iff GroupIso.Deg2.W3Convert.fixesB_iff
  GroupIso.Deg2.W3Convert.fixesB_polyTime GroupIso.Deg2.W3Convert.movedB_polyTime
  GroupIso.Deg2.W3Convert.movedB_eq_any GroupIso.Deg2.W3Convert.movedB_iff
  GroupIso.Deg2.W3Convert.presOf_polyTime GroupIso.Deg2.W3Convert.selPres_getD
  GroupIso.Deg2.W3Convert.selPres_getD_ge GroupIso.Deg2.W3Convert.presOf_eq

-- The drop step (`Deg2/R2/ConvDropDef.lean`, `ConvDropRel.lean`, `ConvDropOK.lean`,
-- `ConvDropMain.lean`).
#assert_proved GroupIso.Deg2.W3Convert.conv_drop GroupIso.Deg2.W3Convert.dropOK
  GroupIso.Deg2.W3Convert.dropCall_polyTime GroupIso.Deg2.W3Convert.dropTuple_polyTime
  GroupIso.Deg2.W3Convert.dropInst_eq GroupIso.Deg2.W3Convert.selV_polyTime
  GroupIso.Deg2.W3Convert.newIdx_polyTime GroupIso.Deg2.W3Convert.keepIdx_split
  GroupIso.Deg2.W3Convert.newIdx_spec GroupIso.Deg2.W3Convert.omD_mem
  GroupIso.Deg2.W3Convert.omD_newIdx GroupIso.Deg2.W3Convert.newIdx_omD
  GroupIso.Deg2.W3Convert.keepIdx_length_le GroupIso.Deg2.W3Convert.usedB_iff
  GroupIso.Deg2.W3Convert.fac_kept GroupIso.Deg2.W3Convert.newIdx_fac_lt
  GroupIso.Deg2.W3Convert.aux_kept GroupIso.Deg2.W3Convert.dropInst_dims_length
  GroupIso.Deg2.W3Convert.dropD_lt GroupIso.Deg2.W3Convert.dropD_ge
  GroupIso.Deg2.W3Convert.dropD_le GroupIso.Deg2.W3Convert.dropShape_cons
  GroupIso.Deg2.W3Convert.drop_compRel GroupIso.Deg2.W3Convert.drop_shapeRel
  GroupIso.Deg2.W3Convert.drop_d_fac GroupIso.Deg2.W3Convert.drop_compDim
  GroupIso.Deg2.W3Convert.dropInst_D GroupIso.Deg2.W3Convert.srcC_id
  GroupIso.Deg2.W3Convert.srcS_id GroupIso.Deg2.W3Convert.drop_selLt
  GroupIso.Deg2.W3Convert.drop_selInj GroupIso.Deg2.W3Convert.drop_rowStable
  GroupIso.Deg2.W3Convert.decMat_compF_id GroupIso.Deg2.W3Convert.dropReps_getD
  GroupIso.Deg2.W3Convert.drop_repOK GroupIso.Deg2.W3Convert.x_length
  GroupIso.Deg2.W3Convert.drop_srcL GroupIso.Deg2.W3Convert.drop_projHyp
#assert_proved GroupIso.Deg2.W3Convert.dropCall_fst GroupIso.Deg2.W3Convert.nmod_drop
  GroupIso.Deg2.W3Convert.book_getD GroupIso.Deg2.W3Convert.kindOf_drop
  GroupIso.Deg2.W3Convert.blocksOf_drop GroupIso.Deg2.W3Convert.parentOf_drop
  GroupIso.Deg2.W3Convert.dropFac_zero GroupIso.Deg2.W3Convert.facOf_drop
  GroupIso.Deg2.W3Convert.compLen_drop GroupIso.Deg2.W3Convert.shape_length_drop
  GroupIso.Deg2.W3Convert.facOf_mem GroupIso.Deg2.W3Convert.usedAt_drop
  GroupIso.Deg2.W3Convert.botAt_drop GroupIso.Deg2.W3Convert.usedB_drop
  GroupIso.Deg2.W3Convert.drop_bookOK GroupIso.Deg2.W3Convert.colOf_dropReps
  GroupIso.Deg2.W3Convert.hom_drop GroupIso.Deg2.W3Convert.drop_auxOK
  GroupIso.Deg2.W3Convert.drop_hered GroupIso.Deg2.W3Convert.classSup_image
  GroupIso.Deg2.W3Convert.drop_auxDim GroupIso.Deg2.W3Convert.drop_vOf_le
  GroupIso.Deg2.W3Convert.drop_sizeOK GroupIso.Deg2.W3Convert.drop_bDef
  GroupIso.Deg2.W3Convert.drop_valid GroupIso.Deg2.W3Convert.drop_pre
  GroupIso.Deg2.W3Convert.mOf_eq_drop GroupIso.Deg2.W3Convert.prL_range_injective
  GroupIso.Deg2.W3Convert.drop_pr_injective GroupIso.Deg2.W3Convert.drop_mOf
  GroupIso.Deg2.W3Convert.drop_tr

-- The substitution.
#assert_proved GroupIso.Deg2.W3Convert.conv_subst GroupIso.Deg2.W3Convert.substOK
  GroupIso.Deg2.W3Convert.subst_valid GroupIso.Deg2.W3Convert.subst_budget
  GroupIso.Deg2.W3Convert.subst_dimBudget GroupIso.Deg2.W3Convert.subst_hered
  GroupIso.Deg2.W3Convert.hom_eq_one_cast GroupIso.Deg2.W3Convert.mem_reduceOption_of_getD

-- `Deg2/R2/ConvAuxDim.lean`.
#assert_proved GroupIso.Deg2.W3Convert.classSup_congr GroupIso.Deg2.W3Convert.classSup_comp
  GroupIso.Deg2.W3Convert.classSup_eq_sum_of_subset GroupIso.Deg2.W3Convert.classSup_union_le
  GroupIso.Deg2.W3Convert.classSup_le_sum GroupIso.Deg2.W3Convert.auxDim_eq_classSup

-- `Deg2/R2/ConvHered.lean`.
#assert_proved GroupIso.Deg2.W3Convert.simpleSectionBound_extension
  GroupIso.Deg2.W3Convert.simpleSectionBound_prod
  GroupIso.Deg2.W3Convert.simpleSectionBound_of_ker_le'

-- `Deg2/R2/ConvPres.lean`: the presentations.
#assert_proved GroupIso.Deg2.W3Convert.presKer_normal GroupIso.Deg2.W3Convert.jointKer_normal

-- `Deg2/R2/ConvTensor.lean`.
#assert_proved GroupIso.Deg2.W3Convert.kronR_mul GroupIso.Deg2.W3Convert.blockSumR_mul
  GroupIso.Deg2.W3Convert.facMatR_mul GroupIso.Deg2.W3Convert.compMatR_mul
  GroupIso.Deg2.W3Convert.shapeMatR_mul GroupIso.Deg2.W3Convert.compMatR_one
  GroupIso.Deg2.W3Convert.shapeMatR_one GroupIso.Deg2.W3Convert.shapeMat_eq_shapeMatR

-- `Deg2/R2/ConvPull.lean`.
#assert_proved GroupIso.Deg2.W3Convert.mem_Z0 GroupIso.Deg2.W3Convert.mem_pullSub
  GroupIso.Deg2.W3Convert.pullSub_mono GroupIso.Deg2.W3Convert.pullSub_le_Z0
  GroupIso.Deg2.W3Convert.sigma_mem_pullSub GroupIso.Deg2.W3Convert.finrank_pullSub
  GroupIso.Deg2.W3Convert.pull_ησ_vec GroupIso.Deg2.W3Convert.pull_equiv_vec
  GroupIso.Deg2.W3Convert.pull_invariant GroupIso.Deg2.W3Convert.pull_P_le_N
  GroupIso.Deg2.W3Convert.pull_x_mem GroupIso.Deg2.W3Convert.pull_y_mem
  GroupIso.Deg2.W3Convert.pull_cocycle GroupIso.Deg2.W3Convert.pull_cocycle_back
  GroupIso.Deg2.W3Convert.pull_trans GroupIso.Deg2.W3Convert.pull_finrank

-- `Deg2/R2/ConvTensorL.lean`.
#assert_proved GroupIso.Deg2.W3Convert.mvR_fin GroupIso.Deg2.W3Convert.mvR_of_le_left
  GroupIso.Deg2.W3Convert.mvR_of_le_right GroupIso.Deg2.W3Convert.mvR_kronR
  GroupIso.Deg2.W3Convert.mvR_blockSumR GroupIso.Deg2.W3Convert.facEntryR_cast
  GroupIso.Deg2.W3Convert.mvR_of_one GroupIso.Deg2.W3Convert.compFoldR_spec
  GroupIso.Deg2.W3Convert.compEntryR_cast GroupIso.Deg2.W3Convert.shapeFoldR_left
  GroupIso.Deg2.W3Convert.shapeFoldR_spec GroupIso.Deg2.W3Convert.decMat_tensorMatR

-- `Deg2/R2/ConvTensorPT.lean`.
#assert_proved GroupIso.Deg2.W3Convert.facEntryR_polyTime
  GroupIso.Deg2.W3Convert.facEntryR_polyTime' GroupIso.Deg2.W3Convert.compStepRQ_polyTime
  GroupIso.Deg2.W3Convert.compEntryR_polyTime GroupIso.Deg2.W3Convert.compEntryR_polyTime'
  GroupIso.Deg2.W3Convert.compEntryR_le GroupIso.Deg2.W3Convert.shapeStepRQ_polyTime
  GroupIso.Deg2.W3Convert.shapeEntryR_polyTime GroupIso.Deg2.W3Convert.shapeEntryR_polyTime'
  GroupIso.Deg2.W3Convert.tensorMatR_polyTime GroupIso.Deg2.W3Convert.tensorMatR_polyTime'

-- `Deg2/R2/ConvSubstDef.lean`.
#assert_proved GroupIso.Deg2.W3Convert.bnumL_eq GroupIso.Deg2.W3Convert.matVecR_polyTime
  GroupIso.Deg2.W3Convert.matVecR_polyTime' GroupIso.Deg2.W3Convert.transL_polyTime
  GroupIso.Deg2.W3Convert.transL_polyTime' GroupIso.Deg2.W3Convert.getPres_polyTime
  GroupIso.Deg2.W3Convert.getPres_polyTime' GroupIso.Deg2.W3Convert.isSomePres_polyTime
  GroupIso.Deg2.W3Convert.isSomePres_polyTime' GroupIso.Deg2.W3Convert.nmod_polyTime
  GroupIso.Deg2.W3Convert.dimsF_polyTime GroupIso.Deg2.W3Convert.repsF_polyTime
  GroupIso.Deg2.W3Convert.shapeF_polyTime GroupIso.Deg2.W3Convert.PF_polyTime
  GroupIso.Deg2.W3Convert.NF_polyTime GroupIso.Deg2.W3Convert.cF_polyTime
  GroupIso.Deg2.W3Convert.xF_polyTime GroupIso.Deg2.W3Convert.yF_polyTime

-- `Deg2/R2/ConvSubstPT.lean`.
#assert_proved GroupIso.Deg2.W3Convert.dimsF'_polyTime GroupIso.Deg2.W3Convert.elimPres_polyTime'
  GroupIso.Deg2.W3Convert.presI_polyTime GroupIso.Deg2.W3Convert.dimsI_polyTime
  GroupIso.Deg2.W3Convert.pI_polyTime GroupIso.Deg2.W3Convert.rangeDims_polyTime
  GroupIso.Deg2.W3Convert.modList_polyTime GroupIso.Deg2.W3Convert.pF_polyTime
  GroupIso.Deg2.W3Convert.ndim_polyTime GroupIso.Deg2.W3Convert.dimsN_polyTime
  GroupIso.Deg2.W3Convert.repsN_polyTime GroupIso.Deg2.W3Convert.etaN_polyTime
  GroupIso.Deg2.W3Convert.etaD_polyTime GroupIso.Deg2.W3Convert.sigN_polyTime
  GroupIso.Deg2.W3Convert.sigD_polyTime GroupIso.Deg2.W3Convert.iotN_polyTime
  GroupIso.Deg2.W3Convert.iotD_polyTime GroupIso.Deg2.W3Convert.oldD_polyTime
  GroupIso.Deg2.W3Convert.shapeF'_polyTime GroupIso.Deg2.W3Convert.newDStep_polyTime
  GroupIso.Deg2.W3Convert.capN_polyTime GroupIso.Deg2.W3Convert.newD_eq
  GroupIso.Deg2.W3Convert.newD_polyTime GroupIso.Deg2.W3Convert.etaM_polyTime
  GroupIso.Deg2.W3Convert.sigM_polyTime GroupIso.Deg2.W3Convert.iotM_polyTime
  GroupIso.Deg2.W3Convert.sigV_polyTime GroupIso.Deg2.W3Convert.kerVs_polyTime
  GroupIso.Deg2.W3Convert.NN_polyTime GroupIso.Deg2.W3Convert.PN_polyTime
  GroupIso.Deg2.W3Convert.qtOfTuple_polyTime GroupIso.Deg2.W3Convert.instN_polyTime
  GroupIso.Deg2.W3Convert.kindsF_polyTime GroupIso.Deg2.W3Convert.parentsF_polyTime
  GroupIso.Deg2.W3Convert.firstAux_polyTime GroupIso.Deg2.W3Convert.book0_polyTime
  GroupIso.Deg2.W3Convert.substCall_polyTime

-- `Deg2/R2/ConvSubstMod.lean`.
#assert_proved GroupIso.Deg2.W3Convert.homOnGens_unique GroupIso.Deg2.W3Convert.homOnGens_congr
  GroupIso.Deg2.W3Convert.decMat_transL GroupIso.Deg2.W3Convert.spanVecs_eq_range
  GroupIso.Deg2.W3Convert.exists_mul_of_cols GroupIso.Deg2.W3Convert.col_mulVec
  GroupIso.Deg2.W3Convert.presRep GroupIso.Deg2.W3Convert.hom_inv_mul
  GroupIso.Deg2.W3Convert.hom_inv_eq GroupIso.Deg2.W3Convert.Y_mulVec_mem
  GroupIso.Deg2.W3Convert.K_mulVec GroupIso.Deg2.W3Convert.W_mulVec GroupIso.Deg2.W3Convert.QT_mem
  GroupIso.Deg2.W3Convert.col_mul GroupIso.Deg2.W3Convert.ext_cols
  GroupIso.Deg2.W3Convert.mem_range_col GroupIso.Deg2.W3Convert.Yc_range
  GroupIso.Deg2.W3Convert.Wc_range GroupIso.Deg2.W3Convert.pres_QS GroupIso.Deg2.W3Convert.modQS
  GroupIso.Deg2.W3Convert.modSQ GroupIso.Deg2.W3Convert.modS_range
  GroupIso.Deg2.W3Convert.modQT_range GroupIso.Deg2.W3Convert.modEquivN
  GroupIso.Deg2.W3Convert.modEquivD GroupIso.Deg2.W3Convert.modInvN GroupIso.Deg2.W3Convert.modInvD

-- `Deg2/R2/ConvSubstFam.lean`.
#assert_proved GroupIso.Deg2.W3Convert.dimsN_length GroupIso.Deg2.W3Convert.dN_lt
  GroupIso.Deg2.W3Convert.dN_ge GroupIso.Deg2.W3Convert.d_ge GroupIso.Deg2.W3Convert.dN_some
  GroupIso.Deg2.W3Convert.dN_none GroupIso.Deg2.W3Convert.getD_map_of_lt
  GroupIso.Deg2.W3Convert.modList_getD GroupIso.Deg2.W3Convert.mat_eq_of_rows_zero
  GroupIso.Deg2.W3Convert.mat_eq_of_cols_zero GroupIso.Deg2.W3Convert.idL_mul
  GroupIso.Deg2.W3Convert.idL_range GroupIso.Deg2.W3Convert.idL_equiv
  GroupIso.Deg2.W3Convert.idL_inv GroupIso.Deg2.W3Convert.pF_eq GroupIso.Deg2.W3Convert.etaN_getD
  GroupIso.Deg2.W3Convert.etaD_getD GroupIso.Deg2.W3Convert.sigN_getD
  GroupIso.Deg2.W3Convert.sigD_getD GroupIso.Deg2.W3Convert.iotN_getD
  GroupIso.Deg2.W3Convert.iotD_getD GroupIso.Deg2.W3Convert.famQS GroupIso.Deg2.W3Convert.famRange
  GroupIso.Deg2.W3Convert.repsN_getD GroupIso.Deg2.W3Convert.homN_conv
  GroupIso.Deg2.W3Convert.homN_kept GroupIso.Deg2.W3Convert.homF GroupIso.Deg2.W3Convert.famEquiv
  GroupIso.Deg2.W3Convert.famInv

-- `Deg2/R2/ConvSubstPull.lean`.
#assert_proved GroupIso.Deg2.W3Convert.decVec_matVecR GroupIso.Deg2.W3Convert.decVec_colL
  GroupIso.Deg2.W3Convert.spanVecs_append' GroupIso.Deg2.W3Convert.spanVecs_map'
  GroupIso.Deg2.W3Convert.dN_le GroupIso.Deg2.W3Convert.compDim_dN_le
  GroupIso.Deg2.W3Convert.compDim_le_cap GroupIso.Deg2.W3Convert.foldl_add_eq
  GroupIso.Deg2.W3Convert.newD_eq_D GroupIso.Deg2.W3Convert.oldD_eq_D
  GroupIso.Deg2.W3Convert.etaT_sigT GroupIso.Deg2.W3Convert.sigT_mem
  GroupIso.Deg2.W3Convert.L_eq_shapeMatR GroupIso.Deg2.W3Convert.LN_eq_shapeMatR
  GroupIso.Deg2.W3Convert.substEquiv GroupIso.Deg2.W3Convert.substInv
  GroupIso.Deg2.W3Convert.newD_eq_DN GroupIso.Deg2.W3Convert.oldD_eq_DO
  GroupIso.Deg2.W3Convert.decMat_etaM GroupIso.Deg2.W3Convert.decMat_sigM
  GroupIso.Deg2.W3Convert.decMat_iotM GroupIso.Deg2.W3Convert.decVec_sigV
  GroupIso.Deg2.W3Convert.decVec_kerV GroupIso.Deg2.W3Convert.spanVecs_kerVs

-- `Deg2/R2/ConvSubstOK.lean`.
#assert_proved GroupIso.Deg2.W3Convert.spanVecs_NN GroupIso.Deg2.W3Convert.spanVecs_PN
  GroupIso.Deg2.W3Convert.substPullHyp GroupIso.Deg2.W3Convert.exists_hom_cast
  GroupIso.Deg2.W3Convert.substRep

-- `Deg2/R2/ConvSubstMain.lean`.
#assert_proved GroupIso.Deg2.W3Convert.subst_sizeOK GroupIso.Deg2.W3Convert.subst_b_le
  GroupIso.Deg2.W3Convert.subst_bookOK GroupIso.Deg2.W3Convert.firstAux_spec
  GroupIso.Deg2.W3Convert.parentsN_getD GroupIso.Deg2.W3Convert.usedB_spec
  GroupIso.Deg2.W3Convert.subst_auxOK GroupIso.Deg2.W3Convert.blkProp_cast
  GroupIso.Deg2.W3Convert.presBlk
  GroupIso.Deg2.W3Convert.length_spanBasis_le GroupIso.Deg2.W3Convert.firstAux_le
  GroupIso.Deg2.W3Convert.blocksN_getD GroupIso.Deg2.W3Convert.length_le_sum_of_pos
#assert_proved GroupIso.Deg2.W3Convert.substCall_fst GroupIso.Deg2.W3Convert.kindsN_getD
  GroupIso.Deg2.W3Convert.nmod_substCall GroupIso.Deg2.W3Convert.kindOf_substCall
  GroupIso.Deg2.W3Convert.subst_v_eq GroupIso.Deg2.W3Convert.dotP_lt'
  GroupIso.Deg2.W3Convert.wf_matVecR GroupIso.Deg2.W3Convert.subst_reps_wf
  GroupIso.Deg2.W3Convert.subst_vecs_wf GroupIso.Deg2.W3Convert.sum_map_range
  GroupIso.Deg2.W3Convert.tr_substCall GroupIso.Deg2.W3Convert.mOf_substCall

-- `Deg2/R2/ConvMain.lean`: the assembled algorithm and the glue.
#assert_proved GroupIso.Deg2.W3Convert.idxs_polyTime
  GroupIso.Deg2.W3Convert.anyEq_polyTime GroupIso.Deg2.W3Convert.usedB_polyTime
  GroupIso.Deg2.W3Convert.delOf_polyTime GroupIso.Deg2.W3Convert.keepIdx_polyTime
  GroupIso.Deg2.W3Convert.presKeep_polyTime GroupIso.Deg2.W3Convert.convAlg_polyTime
  GroupIso.Deg2.W3Convert.mem_keepIdx GroupIso.Deg2.W3Convert.keepIdx_lt
  GroupIso.Deg2.W3Convert.keepIdx_nodup GroupIso.Deg2.W3Convert.keepIdx_inj
  GroupIso.Deg2.W3Convert.exists_keepIdx GroupIso.Deg2.W3Convert.presKeep_getD
  GroupIso.Deg2.W3Convert.presKeep_getD_of_le GroupIso.Deg2.W3Convert.delOf_getD
  GroupIso.Deg2.W3Convert.reduceOption_presKeep_sub GroupIso.Deg2.W3Convert.jointOK_mono
  GroupIso.Deg2.W3Convert.presOK_mono GroupIso.Deg2.W3Convert.colOf_drop

end GroupIso.Verification
