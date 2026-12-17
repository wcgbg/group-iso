import GroupIso.Deg2
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.Deg2`: every declaration recorded as proved in the map. -/

namespace GroupIso.Verification

-- `transport:hereditary` (persistence) and `transport:joint-core` (index and order bounds).
#assert_proved GroupIso.Deg2.IsSection.trans GroupIso.Deg2.transport_hereditary
  GroupIso.Deg2.SimpleSectionBound.subgroup GroupIso.Deg2.SimpleSectionBound.of_surjective
  GroupIso.Deg2.transport_joint_core_index GroupIso.Deg2.transport_joint_core_card

-- `transport:intersection` (reduction core).
#assert_proved GroupIso.Deg2.transport_intersection_core

-- `rewrite:common-algorithm` and `transport:quadratic-terminal` (mathematical cores).
#assert_proved GroupIso.Deg2.atrans_trivial_linear GroupIso.Deg2.atrans_center
  GroupIso.Deg2.atrans_pullback GroupIso.Deg2.trans_eq_iUnion_cosets

-- `transport:balanced`, `transport:tree` (cores).
#assert_proved GroupIso.Deg2.transport_balanced GroupIso.Deg2.transport_balanced_index
  GroupIso.Deg2.WTree.size_le
  GroupIso.Deg2.transport_tree_conversion GroupIso.Deg2.transport_tree_split

-- `evaluation:semilinear-line`.
#assert_proved GroupIso.Deg2.evaluation_semilinear_line_card

-- `rewrite:common-algorithm` (`Deg2/Alg/`): the fuelled machine with continuations.
#assert_proved GroupIso.Deg2.Alg.run_correct GroupIso.Deg2.Alg.run_polyTime
  GroupIso.Deg2.Alg.mstep_inv GroupIso.Deg2.Alg.mstep_polyTime

-- `rewrite:common-algorithm`: polynomial time of the local steps.
#assert_proved GroupIso.Deg2.Alg.steps_polyTime GroupIso.Deg2.Alg.zeroQ_polyTime
  GroupIso.Deg2.Alg.okFr_polyTime GroupIso.Deg2.Alg.okAns_polyTime
  GroupIso.Deg2.Alg.rootCall_polyTime GroupIso.Deg2.Alg.fuelOf_polyTime
  GroupIso.Deg2.Alg.permMulL_polyTime GroupIso.Deg2.Alg.permInvL_polyTime

-- Transporters of quotient tensor module instances.
#assert_proved GroupIso.Deg2.Alg.affine_coset GroupIso.Deg2.Alg.trans_coset
  GroupIso.Deg2.Alg.trans_of_le GroupIso.Deg2.Alg.rep_unique GroupIso.Deg2.Alg.cocycle_unique
  GroupIso.Deg2.Alg.trans_unique GroupIso.Deg2.Alg.tr_coset GroupIso.Deg2.Alg.tr_subset
  GroupIso.Deg2.Alg.tr_eq_grp GroupIso.Deg2.Alg.tr_eq_trans

-- Base case B1, succinct generating sets, and `transport:union` for split continuations.
#assert_proved GroupIso.Deg2.Alg.zeroQ_iff_le GroupIso.Deg2.Alg.mOf_eq_zero_iff
  GroupIso.Deg2.Alg.post_zero GroupIso.Deg2.Alg.compress_spec GroupIso.Deg2.Alg.log_card_le
  GroupIso.Deg2.Alg.accInv_skip GroupIso.Deg2.Alg.accInv_fib GroupIso.Deg2.Alg.post_final

-- `transport:tree`: the potential, the rules of the recursion, and correctness.
#assert_proved GroupIso.Deg2.Alg.split_R1 GroupIso.Deg2.Alg.split_R3 GroupIso.Deg2.Alg.loc_fibre
  GroupIso.Deg2.Alg.quot_le_Wq GroupIso.Deg2.Alg.fib_le_Wf GroupIso.Deg2.Alg.stepOK_start
  GroupIso.Deg2.Alg.stepOK_resume GroupIso.Deg2.Alg.solve_correct

-- The root call.
#assert_proved GroupIso.Deg2.Alg.pre_root GroupIso.Deg2.Alg.bounds_root
  GroupIso.Deg2.Alg.spec_of_post_root GroupIso.Deg2.Alg.wt_root_le

-- `transport:local-size`, the size part.
#assert_proved GroupIso.Deg2.Alg.frame_size GroupIso.Deg2.Alg.bnum_le GroupIso.Deg2.Alg.D_le
  GroupIso.Deg2.Alg.len_inst GroupIso.Deg2.Alg.len_book GroupIso.Deg2.Alg.len_ans

-- Steps R1 and R3 (`Deg2/Alg2/`): the quotient call, the fibre hypotheses, and the assembly of
-- the steps from their sub-steps.
#assert_proved GroupIso.Deg2.Alg2.pre_quotCall GroupIso.Deg2.Alg2.mOf_quotCall
  GroupIso.Deg2.Alg2.tr_subset_quotCall GroupIso.Deg2.Alg2.SubOK.P_le'
  GroupIso.Deg2.Alg2.SubOK.le_N' GroupIso.Deg2.Alg2.SubOK.inv' GroupIso.Deg2.Alg2.fix_mod
  GroupIso.Deg2.Alg2.mem_of_forall₂ GroupIso.Deg2.Alg2.fibHyp_of_post_quotCall
  GroupIso.Deg2.Alg2.quotCallT_eq GroupIso.Deg2.Alg2.qtmtOfTuple_polyTime
  GroupIso.Deg2.Alg2.quotCall_polyTime GroupIso.Deg2.Alg2.flagOf_polyTime
  GroupIso.Deg2.Alg2.q1Of_polyTime GroupIso.Deg2.Alg2.f1Of_polyTime GroupIso.Deg2.Alg2.mOf_eq'
  GroupIso.Deg2.Alg2.flag_split
#assert_proved GroupIso.Deg2.Alg2.bDef_eq_sum GroupIso.Deg2.Alg2.bnum_eq_sum
  GroupIso.Deg2.Alg2.bAt_le_bnum GroupIso.Deg2.Alg2.bnum_le_mul GroupIso.Deg2.Alg2.balanced_child
  GroupIso.Deg2.Alg2.selOf_polyTime GroupIso.Deg2.Alg2.splitOf_polyTime
  GroupIso.Deg2.Alg2.q3Of_polyTime GroupIso.Deg2.Alg2.f3Of_polyTime GroupIso.Deg2.Alg2.split_ok

-- The fibre call (`transport:fiber` in step R1(e), `Deg2/Alg2/Fib*.lean`, `Deg2/Alg2/Fp*.lean`).
#assert_proved GroupIso.Deg2.Alg2.fibre_call GroupIso.Deg2.Alg2.fibCall_ok
  GroupIso.Deg2.Alg2.fibCall_polyTime GroupIso.Deg2.Alg2.simpleSectionBound_of_le
  GroupIso.Deg2.Alg2.fibInst_valid GroupIso.Deg2.Alg2.fibInst_trans GroupIso.Deg2.Alg2.resRep_ok
  GroupIso.Deg2.Alg2.resCh_ok GroupIso.Deg2.Alg2.elemData_rel GroupIso.Deg2.Alg2.L_mem_iff
  GroupIso.Deg2.Alg2.decVec_affSub GroupIso.Deg2.Alg2.qnf_elemData
  GroupIso.Deg2.Alg2.fibInst_polyTime GroupIso.Deg2.Alg2.elemData_polyTime
#assert_proved GroupIso.Deg2.Alg2.qEval_single GroupIso.Deg2.Alg2.qEval_rel
  GroupIso.Deg2.Alg2.qGenData_rel GroupIso.Deg2.Alg2.qRel_one GroupIso.Deg2.Alg2.qRel_mul
  GroupIso.Deg2.Alg2.qRel_inv GroupIso.Deg2.Alg2.decMat_tensorMatQ GroupIso.Deg2.Alg2.size_BQ
  GroupIso.Deg2.Alg2.qEvalS_polyTime GroupIso.Deg2.Alg2.FpA.decMat_tensorMatP
  GroupIso.Deg2.Alg2.FpA.factorMat_twist GroupIso.Deg2.Alg2.FpA.decMat_matInvP
  GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime GroupIso.Deg2.Alg2.FpA.matInvP_polyTime

-- Step R4 for two positions (`Deg2/R4/`): the call of a coset, the union of the coset answers,
-- and the assembly of `transport:quadratic-terminal`.
#assert_proved GroupIso.Deg2.R4.solsOf_polyTime GroupIso.Deg2.R4.headW_polyTime
  GroupIso.Deg2.R4.allGens_polyTime GroupIso.Deg2.R4.quots_polyTime
  GroupIso.Deg2.R4.unionSols_polyTime GroupIso.Deg2.R4.unionAns_polyTime
  GroupIso.Deg2.R4.post_unionSols GroupIso.Deg2.R4.solsOf_ok
#assert_proved GroupIso.Deg2.R4.nBasis_polyTime GroupIso.Deg2.R4.resCall_polyTime
  GroupIso.Deg2.R4.subOK_nBasis GroupIso.Deg2.R4.mem_span_nBasis GroupIso.Deg2.R4.fibHyp_nBasis
  GroupIso.Deg2.R4.coreGrp_resCall
#assert_proved GroupIso.Deg2.R4.cosetAns_polyTime GroupIso.Deg2.R4.termAlg_polyTime
  GroupIso.Deg2.R4.termAlg_post

-- `transport:joint-core` for a prepared call (`D × 1 ≤ J` and the index bound), given the
-- quasisimplicity of the classical factors.
#assert_proved GroupIso.Deg2.R4.quasisimple_not_comm GroupIso.Deg2.R4.quasisimple_sep
  GroupIso.Deg2.R4.prepared_joint_core
#assert_proved GroupIso.Deg2.R4.sum_take_mono GroupIso.Deg2.R4.inBlock_unique
  GroupIso.Deg2.R4.inBlock_start GroupIso.Deg2.R4.sum_take_le_sum GroupIso.Deg2.R4.exists_inBlock
  GroupIso.Deg2.R4.mem_blockSub GroupIso.Deg2.R4.blockSub_inj GroupIso.Deg2.R4.eq_of_blockPart
  GroupIso.Deg2.R4.blkTgt_eq GroupIso.Deg2.R4.auxImage_val GroupIso.Deg2.R4.auxImage_one
  GroupIso.Deg2.R4.auxImage_blk GroupIso.Deg2.R4.auxPerm_apply GroupIso.Deg2.R4.auxImage_card_le
  GroupIso.Deg2.R4.auxCount_le_bnum GroupIso.Deg2.R4.prepared_core_exists

-- Step R4(a): the coset enumeration, and the coset representatives and generators from
-- `joint_gens` and `coset_reps`.
#assert_proved GroupIso.Deg2.R4.inSub_polyTime GroupIso.Deg2.R4.inSub_polyTime'
  GroupIso.Deg2.R4.cands_polyTime GroupIso.Deg2.R4.isNewC_polyTime
  GroupIso.Deg2.R4.newC_polyTime GroupIso.Deg2.R4.cosDone_polyTime
  GroupIso.Deg2.R4.cosStep_polyTime GroupIso.Deg2.R4.inSub_iff GroupIso.Deg2.R4.cosInv_init
  GroupIso.Deg2.R4.CosInv.length_le GroupIso.Deg2.R4.newC_spec GroupIso.Deg2.R4.cosInv_step
  GroupIso.Deg2.R4.cover_of_done GroupIso.Deg2.R4.mem_permMulL
  GroupIso.Deg2.R4.entry_le_encCosIn GroupIso.Deg2.R4.cosReps_spec GroupIso.Deg2.R4.coset_reps
#assert_proved GroupIso.Deg2.R4.cbudOf_polyTime GroupIso.Deg2.R4.jointOf_polyTime
  GroupIso.Deg2.R4.pow_le_budget GroupIso.Deg2.R4.jointOut_jointOf

-- Steps L1 and L3 of `quadratic:completion` (`Deg2/R4b/`): the kernel of the factor action as a
-- pointwise stabilizer, the call modulo `P + c(K)`, and the restoration of the complete answer.
#assert_proved GroupIso.Deg2.R4b.glPermK_injective GroupIso.Deg2.R4b.pairHomK_injective
  GroupIso.Deg2.R4b.pairHomK_natAdd GroupIso.Deg2.R4b.pairHomK_fix_iff
  GroupIso.Deg2.R4b.pairPermK_rep GroupIso.Deg2.R4b.projL_rep GroupIso.Deg2.R4b.vecPermK_polyTime
  GroupIso.Deg2.R4b.pairPermK_polyTime GroupIso.Deg2.R4b.projL_polyTime
#assert_proved GroupIso.Deg2.R4b.dimSum_eq GroupIso.Deg2.R4b.shapeMat_sumShape_eq_one
  GroupIso.Deg2.R4b.shapeDim_sumShape GroupIso.Deg2.R4b.bdHom_eq_one_iff
  GroupIso.Deg2.R4b.decMat_bdGen GroupIso.Deg2.R4b.jointGens_rep GroupIso.Deg2.R4b.jointGrp_G
  GroupIso.Deg2.R4b.pointwiseStab_eq GroupIso.Deg2.R4b.kerGens_spec
#assert_proved GroupIso.Deg2.R4b.L_ker GroupIso.Deg2.R4b.L_ch_ker GroupIso.Deg2.R4b.kerC_rel
  GroupIso.Deg2.R4b.span_newP GroupIso.Deg2.R4b.ch_mem_newP GroupIso.Deg2.R4b.newP_le_N
  GroupIso.Deg2.R4b.newP_inv GroupIso.Deg2.R4b.subOK_newP GroupIso.Deg2.R4b.pre_tkOf
  GroupIso.Deg2.R4b.coreGrp_tkOf GroupIso.Deg2.R4b.kerFree_tkOf
#assert_proved GroupIso.Deg2.R4b.mem_spanVecs_iff_annL GroupIso.Deg2.R4b.mem_Psp_iff_piU
  GroupIso.Deg2.R4b.decVec_projP GroupIso.Deg2.R4b.akInst_valid GroupIso.Deg2.R4b.corrK_spec
  GroupIso.Deg2.R4b.mod_mul_of GroupIso.Deg2.R4b.mod_corr GroupIso.Deg2.R4b.piU_mem_of_newP
  GroupIso.Deg2.R4b.fixL_spec GroupIso.Deg2.R4b.back_spec GroupIso.Deg2.R4b.post_tkBack
  GroupIso.Deg2.R4b.trans_kernel_spec
#assert_proved GroupIso.Deg2.R4b.dimSum_polyTime GroupIso.Deg2.R4b.jointGens_polyTime
  GroupIso.Deg2.R4b.jointGrp_polyTime GroupIso.Deg2.R4b.kerGens_polyTime
  GroupIso.Deg2.R4b.newP_polyTime GroupIso.Deg2.R4b.tkOf_polyTime
  GroupIso.Deg2.R4b.akInst_polyTime GroupIso.Deg2.R4b.corrK_polyTime
  GroupIso.Deg2.R4b.fixL_polyTime GroupIso.Deg2.R4b.tkBack_polyTime GroupIso.Deg2.R4.trans_kernel

-- The classical factors in the stable range are quasisimple (`Deg2/R4b/Quasisimple.lean`), which
-- discharges the hypothesis `hq` of `transport:joint-core` for a prepared call.
#assert_proved GroupIso.Deg2.R4b.isClassical_SL GroupIso.Deg2.R4b.isClassical_Sp
  GroupIso.Deg2.R4b.isClassical_SU GroupIso.Deg2.R4b.isClassical_Omega
  GroupIso.Deg2.R4b.isClassical_group GroupIso.Deg2.R4b.classicalFactor_quasisimple
  GroupIso.Deg2.R4b.prepared_joint_core_cited GroupIso.Deg2.R4b.prepared_core_exists_cited

-- Step R2: classical factors from classical matrix groups (the bridge from
-- `thm:large-component`(4) to `def:explicit-classical-central-product`).
#assert_proved GroupIso.Deg2.R2.encElt_length GroupIso.Deg2.R2.encElt_lt
  GroupIso.Deg2.R2.dec_encElt GroupIso.Deg2.R2.encMat_wf GroupIso.Deg2.R2.decMat_encMat
  GroupIso.Deg2.R2.finite_K GroupIso.Deg2.R2.forall₂_enc GroupIso.Deg2.R2.group_gens
  GroupIso.Deg2.R2.exists_gens GroupIso.Deg2.R2.mat_eq_of_dot GroupIso.Deg2.R2.dot_mulVec_mulVec
  GroupIso.Deg2.R2.dot_mulVec_mulVec' GroupIso.Deg2.R2.isometry_iff
  GroupIso.Deg2.R2.dot_self_eq_zero GroupIso.Deg2.R2.involution_eq GroupIso.Deg2.R2.factorData_SL
  GroupIso.Deg2.R2.factorData_Sp GroupIso.Deg2.R2.factorData_Omega
  GroupIso.Deg2.R2.factorData_SU GroupIso.Deg2.R2.classicalFactor_exists
#assert_proved GroupIso.Deg2.R2.cpOf_get GroupIso.Deg2.R2.vecEquiv_natAct
  GroupIso.Deg2.R2.facEquiv_symm_apply GroupIso.Deg2.R2.coverHom_surjective
  GroupIso.Deg2.R2.natMat_coverHom

-- Step R2: the classical groups in the stable range are not alternating modulo their centres
-- (`classical_nonalternating`, `transport:structural-guarantees-recursive-data`; `Deg2/R2b/`).
#assert_proved GroupIso.Deg2.R2b.mul_le_pow_self GroupIso.Deg2.R2b.stabCompl_smul_val
  GroupIso.Deg2.R2b.card_pow_le_of_faithful GroupIso.Deg2.R2b.factorial_gt
#assert_proved GroupIso.Deg2.R2b.nonalternating_of_embedding
#assert_proved GroupIso.Deg2.R2b.cv_mulVec GroupIso.Deg2.R2b.hf_mulVec GroupIso.Deg2.R2b.cv_single
  GroupIso.Deg2.R2b.isometry_of_hf GroupIso.Deg2.R2b.colM_mulVec GroupIso.Deg2.R2b.rowM_mulVec
  GroupIso.Deg2.R2b.rowM_mul_colM GroupIso.Deg2.R2b.radN_mulVec GroupIso.Deg2.R2b.radN_add
  GroupIso.Deg2.R2b.radN_zero GroupIso.Deg2.R2b.rowM_mul_colM_eq_zero
  GroupIso.Deg2.R2b.radN_mul_radN GroupIso.Deg2.R2b.radX_val GroupIso.Deg2.R2b.radX_mulVec
  GroupIso.Deg2.R2b.radX_mul GroupIso.Deg2.R2b.radX_zero GroupIso.Deg2.R2b.det_radX
  GroupIso.Deg2.R2b.radX_isometry GroupIso.Deg2.R2b.radX_isometry_mat
  GroupIso.Deg2.R2b.radN_mulVec_dual GroupIso.Deg2.R2b.coeff_eq_zero_of_dual
  GroupIso.Deg2.R2b.radN_eq_zero GroupIso.Deg2.R2b.radX_injective GroupIso.Deg2.R2b.hf_sum_dual
  GroupIso.Deg2.R2b.radX_comm GroupIso.Deg2.R2b.skewS_isSkew GroupIso.Deg2.R2b.skewS_add
  GroupIso.Deg2.R2b.skewS_zero GroupIso.Deg2.R2b.skewS_apply_lt GroupIso.Deg2.R2b.skewS_injective
  GroupIso.Deg2.R2b.skewS_diag GroupIso.Deg2.R2b.two_mul_card_pairs
#assert_proved GroupIso.Deg2.R2b.exists_le_finrank_eq GroupIso.Deg2.R2b.exists_large_ts
  GroupIso.Deg2.R2b.mem_orth GroupIso.Deg2.R2b.finrank_orth GroupIso.Deg2.R2b.exists_dual
  GroupIso.Deg2.R2b.adjF_dual GroupIso.Deg2.R2b.hf_adjF GroupIso.Deg2.R2b.hf_adjF_ne
  GroupIso.Deg2.R2b.hf_adjF_self
#assert_proved GroupIso.Deg2.R2b.exists_hyp_family GroupIso.Deg2.R2b.ts_sup_span
  GroupIso.Deg2.R2b.exists_witt_hf GroupIso.Deg2.R2b.pairs_bounds GroupIso.Deg2.R2b.witR_isSkew
  GroupIso.Deg2.R2b.witR_diag GroupIso.Deg2.R2b.witR_mul GroupIso.Deg2.R2b.nonalt_of_family
#assert_proved GroupIso.Deg2.R2b.cv_id GroupIso.Deg2.R2b.hf_id GroupIso.Deg2.R2b.dot_self_alt
  GroupIso.Deg2.R2b.sp_hsym GroupIso.Deg2.R2b.map_id_eq GroupIso.Deg2.R2b.sp_nonalt
#assert_proved GroupIso.Deg2.R2b.norm_surj GroupIso.Deg2.R2b.su_isotropic GroupIso.Deg2.R2b.su_hsym
  GroupIso.Deg2.R2b.su_nonalt
#assert_proved GroupIso.Deg2.R2b.pol_eq GroupIso.Deg2.R2b.pol_comm GroupIso.Deg2.R2b.quad_add
  GroupIso.Deg2.R2b.quad_smul GroupIso.Deg2.R2b.quad_neg GroupIso.Deg2.R2b.quad_zero
  GroupIso.Deg2.R2b.pol_self GroupIso.Deg2.R2b.quad_sub GroupIso.Deg2.R2b.quad_sum_eq_zero
  GroupIso.Deg2.R2b.exists_singular_three GroupIso.Deg2.R2b.omega_witt
  GroupIso.Deg2.R2b.pol_eq_zero_of_ts GroupIso.Deg2.R2b.omega_family GroupIso.Deg2.R2b.sieg_mulVec
  GroupIso.Deg2.R2b.mat_ext_mulVec GroupIso.Deg2.R2b.sieg_quad GroupIso.Deg2.R2b.sieg_mul_sieg_neg
  GroupIso.Deg2.R2b.sieg_neg_mul_sieg GroupIso.Deg2.R2b.siegGL_mem GroupIso.Deg2.R2b.elemS_skew
  GroupIso.Deg2.R2b.radN_elem GroupIso.Deg2.R2b.radX_elem_mulVec GroupIso.Deg2.R2b.radX_elem_orth
  GroupIso.Deg2.R2b.omega_comm GroupIso.Deg2.R2b.exists_third GroupIso.Deg2.R2b.omega_elem_mem
  GroupIso.Deg2.R2b.alt_eq_sum GroupIso.Deg2.R2b.omega_rad_mem GroupIso.Deg2.R2b.omega_nonalt
#assert_proved GroupIso.Deg2.R2b.slN_add GroupIso.Deg2.R2b.slN_zero GroupIso.Deg2.R2b.slN_mul
  GroupIso.Deg2.R2b.slN_diag GroupIso.Deg2.R2b.slX_mul GroupIso.Deg2.R2b.slX_zero
  GroupIso.Deg2.R2b.det_slX GroupIso.Deg2.R2b.sl_bound GroupIso.Deg2.R2b.sl_nonalt
#assert_proved GroupIso.Deg2.R2b.classical_nonalternating'

-- Step R2: the joint matrix image (R2(a)) and the assembly with the §5 algorithms.
#assert_proved GroupIso.Deg2.R2.jpOf_polyTime GroupIso.Deg2.R2.adim_polyTime
  GroupIso.Deg2.R2.adim_polyTime' GroupIso.Deg2.R2.off_polyTime GroupIso.Deg2.R2.off_polyTime'
  GroupIso.Deg2.R2.vv_polyTime GroupIso.Deg2.R2.vv_polyTime' GroupIso.Deg2.R2.owner_polyTime
  GroupIso.Deg2.R2.owner_polyTime' GroupIso.Deg2.R2.blk_polyTime GroupIso.Deg2.R2.blk_polyTime'
  GroupIso.Deg2.R2.entry_polyTime GroupIso.Deg2.R2.entry_polyTime'
  GroupIso.Deg2.R2.mat_polyTime GroupIso.Deg2.R2.gens_polyTime
  GroupIso.Deg2.R2.matOfTuple_polyTime GroupIso.Deg2.R2.jointInst_polyTime
  GroupIso.Deg2.R2.isUnit_of_rank GroupIso.Deg2.R2.entry_lt GroupIso.Deg2.R2.mat_wf
  GroupIso.Deg2.R2.gens_matOK GroupIso.Deg2.R2.jointInst_valid
#assert_proved GroupIso.Deg2.R2.lcOfTuple_polyTime GroupIso.Deg2.R2.adOfTuple_polyTime
  GroupIso.Deg2.R2.lcInst_polyTime GroupIso.Deg2.R2.adInst_polyTime
  GroupIso.Deg2.R2.prepOf_polyTime

-- Reductions: steps R1, R2 and R4 of `rewrite:common-algorithm`, and `thm:deg2` (R3 is proved).
#assert_proved_modulo GroupIso.Deg2.Alg.step_flag [GroupIso.Deg2.Alg2.flag_find]
#assert_proved GroupIso.Deg2.R2.classical_nonalternating GroupIso.Deg2.R2.prepared_of_data
#assert_proved GroupIso.Deg2.R2.selected_classical GroupIso.Deg2.R2.prepared_of_kept
#assert_proved_modulo GroupIso.Deg2.Alg.step_prepare
  [GroupIso.Deg2.R2.convert, GroupIso.MatrixGroup.thm_alternating_dominant_actions]
#assert_proved_modulo GroupIso.Deg2.R4.joint_core [GroupIso.Deg2.R4.joint_gens]
#assert_proved_modulo GroupIso.Deg2.R4.core_reduce [GroupIso.Deg2.R4.classical_reduce]
#assert_proved_modulo GroupIso.Deg2.Alg.quadratic_terminal
  [GroupIso.Deg2.R4.joint_gens, GroupIso.Deg2.R4.classical_reduce,
    GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.Deg2.thm_deg2
  [GroupIso.Deg2.Alg2.flag_find, GroupIso.Deg2.R2.convert,
    GroupIso.MatrixGroup.thm_alternating_dominant_actions, GroupIso.Deg2.R4.joint_gens,
    GroupIso.Deg2.R4.classical_reduce, GroupIso.Deg2.prop_deg2_classical]

-- Step R1(a)–(b) `flag_find` (`Deg2/R1/*.lean`).
#assert_proved GroupIso.Deg2.R1.flagSingle_trans GroupIso.Deg2.R1.kapC_lt GroupIso.Deg2.R1.kapS_lt
  GroupIso.Deg2.R1.kapC_le_of_mv GroupIso.Deg2.R1.kapS_le_of_mv GroupIso.Deg2.R1.kapOf_eq
  GroupIso.Deg2.R1.mem_kerSub GroupIso.Deg2.R1.length_spanBasis GroupIso.Deg2.R1.mem_Z
  GroupIso.Deg2.R1.factor_support GroupIso.Deg2.R1.L_support GroupIso.Deg2.R1.Z_inv
  GroupIso.Deg2.R1.Z_zero GroupIso.Deg2.R1.Z_top GroupIso.Deg2.R1.wOf_span
  GroupIso.Deg2.R1.wOf_length GroupIso.Deg2.R1.midθ_ok GroupIso.Deg2.R1.jumpθ_ok
  GroupIso.Deg2.R1.jumpθ_isSome
#assert_proved GroupIso.Deg2.R1.conjRep GroupIso.Deg2.R1.bc_rep GroupIso.Deg2.R1.bc_L
  GroupIso.Deg2.R1.bc_cocycle GroupIso.Deg2.R1.bc_valid GroupIso.Deg2.R1.bc_trans
  GroupIso.Deg2.R1.bc_pre GroupIso.Deg2.R1.bc_tr GroupIso.Deg2.R1.bc_mOf
  GroupIso.Deg2.R1.bc_adapted GroupIso.Deg2.R1.bcCall_ok GroupIso.Deg2.R1.bcCall_mid
#assert_proved GroupIso.Deg2.R1.kapC_srcC GroupIso.Deg2.R1.srcC_surj GroupIso.Deg2.R1.kapS_eq_iff
  GroupIso.Deg2.R1.compAt_eq GroupIso.Deg2.R1.gCompRel GroupIso.Deg2.R1.gSelGrade
  GroupIso.Deg2.R1.gSrc_eq GroupIso.Deg2.R1.kap_gsrc GroupIso.Deg2.R1.gsrc_surj
  GroupIso.Deg2.R1.compF_mul_of GroupIso.Deg2.R1.triHom GroupIso.Deg2.R1.gRep
  GroupIso.Deg2.R1.grade_projHyp GroupIso.Deg2.R1.grade_bookOK GroupIso.Deg2.R1.grade_nonempty
  GroupIso.Deg2.R1.grade_vOf_le GroupIso.Deg2.R1.grade_auxDim_le GroupIso.Deg2.R1.grade_bDef_le
  GroupIso.Deg2.R1.grade_irred GroupIso.Deg2.R1.grade_auxOK GroupIso.Deg2.R1.grade_hered
  GroupIso.Deg2.R1.grade_pre GroupIso.Deg2.R1.grade_inj GroupIso.Deg2.R1.grade_tr
  GroupIso.Deg2.R1.grade_mOf GroupIso.Deg2.R1.gradeCall_ok' GroupIso.Deg2.R1.gradeCall_ok
#assert_proved GroupIso.Deg2.R1.tri_of_inv GroupIso.Deg2.R1.irr_of_flag
  GroupIso.Deg2.R1.linIndep_append_mod GroupIso.Deg2.R1.adBasis_inv GroupIso.Deg2.R1.inv_of_gens
  GroupIso.Deg2.R1.flag_inv_rep GroupIso.Deg2.R1.flagOf_spec GroupIso.Deg2.R1.adBasis_length
  GroupIso.Deg2.R1.bM_unit GroupIso.Deg2.R1.map_cSub_eq GroupIso.Deg2.R1.adData_ok'
  GroupIso.Deg2.R1.adData_ok GroupIso.Deg2.R1.findR1_spec
#assert_proved GroupIso.Deg2.R1.PT.adData_pt GroupIso.Deg2.R1.PT.bcCall_pt
  GroupIso.Deg2.R1.PT.levsOf_pt GroupIso.Deg2.R1.PT.kaps_pt GroupIso.Deg2.R1.PT.sdOf_pt
  GroupIso.Deg2.R1.PT.midS_pt GroupIso.Deg2.R1.PT.jumpS_pt GroupIso.Deg2.R1.PT.midθ_eq
  GroupIso.Deg2.R1.PT.jumpθ_eq GroupIso.Deg2.R1.PT.caW_pt GroupIso.Deg2.R1.PT.digW_pt
  GroupIso.Deg2.R1.PT.gModsX_pt GroupIso.Deg2.R1.PT.gSrcX_pt GroupIso.Deg2.R1.PT.gMods_eq
  GroupIso.Deg2.R1.PT.gSrc_eq GroupIso.Deg2.R1.PT.gInst_eq GroupIso.Deg2.R1.PT.gradeCall_pt
  GroupIso.Deg2.R1.PT.findR1_eq GroupIso.Deg2.R1.PT.findR1_pt
#assert_proved GroupIso.Deg2.R1.findR1_polyTime GroupIso.Deg2.R1.flag_find'
  GroupIso.Deg2.Alg2.flag_find GroupIso.Deg2.Alg.step_flag
#assert_proved_modulo GroupIso.Deg2.thm_deg2
  [GroupIso.Deg2.Alg.step_prepare, GroupIso.Deg2.R4.joint_gens, GroupIso.Deg2.R4.trans_kernel,
    GroupIso.Deg2.R4.classical_reduce, GroupIso.Deg2.prop_deg2_classical]

-- Step R3(b) `sel_stab` (`Deg2/Alg3/Stab*.lean`).
#assert_proved GroupIso.Deg2.Alg3.sel_stab GroupIso.Deg2.Alg3.Stab.stabAlg_ok
  GroupIso.Deg2.Alg3.Stab.stabAlg_polyTime GroupIso.Deg2.Alg3.Stab.stab_ans
  GroupIso.Deg2.Alg3.Stab.cover_of GroupIso.Deg2.Alg3.Stab.stabIn_of
  GroupIso.Deg2.Alg3.Stab.repsOut_mem GroupIso.Deg2.Alg3.Stab.repsOut_length_le
  GroupIso.Deg2.Alg3.Stab.exists_actOK GroupIso.Deg2.Alg3.Stab.ssI_valid
  GroupIso.Deg2.Alg3.Stab.two_pow_le_capOf GroupIso.Deg2.Alg3.Stab.exists_act
  GroupIso.Deg2.Alg3.Stab.genPerm_spec GroupIso.Deg2.Alg3.Stab.imgBlk_eq
  GroupIso.Deg2.Alg3.Stab.blockSub_inj GroupIso.Deg2.Alg3.Stab.mem_lbl
  GroupIso.Deg2.Alg3.Stab.length_lbl GroupIso.Deg2.Alg3.Stab.lbl_nodup
  GroupIso.Deg2.Alg3.Stab.selPos_spec GroupIso.Deg2.Alg3.Stab.mask_of_sorted
  GroupIso.Deg2.Alg3.Stab.lt_two_pow_of_popc

-- Coordinate projections, compressions, restrictions and label projections
-- (`Deg2/Alg3/Proj, SrcCL, Compress, Cover, CompHom, Corr, Lbl*`).
#assert_proved GroupIso.Deg2.Alg3.projInst_valid GroupIso.Deg2.Alg3.projInst_trans
  GroupIso.Deg2.Alg3.srcFold_spec GroupIso.Deg2.Alg3.mv_compMat_srcC
  GroupIso.Deg2.Alg3.mv_shapeMat_srcS GroupIso.Deg2.Alg3.shapeMat_support
  GroupIso.Deg2.Alg3.srcS_inj GroupIso.Deg2.Alg3.srcS_lt GroupIso.Deg2.Alg3.prL_mulVec
  GroupIso.Deg2.Alg3.walk_spec GroupIso.Deg2.Alg3.recRel_range GroupIso.Deg2.Alg3.srcS_cover2
  GroupIso.Deg2.Alg3.srcCL_cover2 GroupIso.Deg2.Alg3.compF_mul GroupIso.Deg2.Alg3.facComp_compHom
  GroupIso.Deg2.Alg3.withData_valid GroupIso.Deg2.Alg3.withData_trans
#assert_proved GroupIso.Deg2.Alg3.recRel_plan GroupIso.Deg2.Alg3.srcList_eq
  GroupIso.Deg2.Alg3.newDC_eq GroupIso.Deg2.Alg3.selBlock_plan GroupIso.Deg2.Alg3.lblInst_projHyp
  GroupIso.Deg2.Alg3.lblCall_tr GroupIso.Deg2.Alg3.lblCall_mOf GroupIso.Deg2.Alg3.lbl_cover
  GroupIso.Deg2.Alg3.lbl_ker_inf GroupIso.Deg2.Alg3.lbl_equiv GroupIso.Deg2.Alg3.lbl_ker_inv
  GroupIso.Deg2.Alg3.lblCall_pre GroupIso.Deg2.Alg3.lblCall_bnum GroupIso.Deg2.Alg3.lblCall_vOf
  GroupIso.Deg2.Alg3.lblCall_polyTime GroupIso.Deg2.Alg3.lp_bookOK GroupIso.Deg2.Alg3.lp_auxOK
  GroupIso.Deg2.Alg3.lp_hered GroupIso.Deg2.Alg3.lp_budget GroupIso.Deg2.Alg3.validOver_basis
  GroupIso.Deg2.Alg3.simpleSectionBound_of_ker_le GroupIso.Deg2.Alg3.dims_sum_le

-- Steps R3(c)–(d) `sel_children` (`Deg2/Alg3/Child*.lean`), and step R3.
#assert_proved GroupIso.Deg2.Alg3.kerCombos_spec GroupIso.Deg2.Alg3.movedV_spec
  GroupIso.Deg2.Alg3.corrCall_ok GroupIso.Deg2.Alg3.faOf_spec GroupIso.Deg2.Alg3.qsAlg_polyTime
  GroupIso.Deg2.Alg3.fsAlg_polyTime GroupIso.Deg2.Alg3.rep_fibCall GroupIso.Deg2.Alg3.blkStab_A
  GroupIso.Deg2.Alg3.blkStab_compl GroupIso.Deg2.Alg3.rn_map GroupIso.Deg2.Alg3.fibHyp_of_post_lbl
  GroupIso.Deg2.Alg3.quot_ok GroupIso.Deg2.Alg3.fib_ok GroupIso.Deg2.Alg3.childOK
  GroupIso.Deg2.Alg3.sel_children
#assert_proved GroupIso.Deg2.Alg2.sel_stab GroupIso.Deg2.Alg2.sel_children
  GroupIso.Deg2.Alg2.step_split' GroupIso.Deg2.Alg.step_split

-- `prop:deg2-classical` (`Deg2/Cl/`): the interfaces of the classical solver, Step C5
-- (`cl_residual`, the residual degree-one transporter), and the assembly from the steps.
#assert_proved GroupIso.Deg2.Cl.joint_apply GroupIso.Deg2.Cl.joint_mem GroupIso.Deg2.Cl.kap_apply
  GroupIso.Deg2.Cl.q_tup GroupIso.Deg2.Cl.q_p GroupIso.Deg2.Cl.q_m GroupIso.Deg2.Cl.q_gens
  GroupIso.Deg2.Cl.q_dims GroupIso.Deg2.Cl.q_reps GroupIso.Deg2.Cl.q_shape GroupIso.Deg2.Cl.q_P
  GroupIso.Deg2.Cl.q_N GroupIso.Deg2.Cl.q_c GroupIso.Deg2.Cl.q_x GroupIso.Deg2.Cl.q_y
  GroupIso.Deg2.Cl.q_budget GroupIso.Deg2.Cl.o_tup GroupIso.Deg2.Cl.o_dimI GroupIso.Deg2.Cl.o_actI
  GroupIso.Deg2.Cl.o_AI GroupIso.Deg2.Cl.o_BI GroupIso.Deg2.Cl.o_dimE GroupIso.Deg2.Cl.o_actE
  GroupIso.Deg2.Cl.o_AE GroupIso.Deg2.Cl.o_BE GroupIso.Deg2.Cl.o_iota GroupIso.Deg2.Cl.o_pi
  GroupIso.Deg2.Cl.o_ker GroupIso.Deg2.Cl.q_p' GroupIso.Deg2.Cl.q_m' GroupIso.Deg2.Cl.q_gens'
  GroupIso.Deg2.Cl.q_dims' GroupIso.Deg2.Cl.q_reps' GroupIso.Deg2.Cl.q_shape' GroupIso.Deg2.Cl.q_c'
  GroupIso.Deg2.Cl.q_x' GroupIso.Deg2.Cl.q_y' GroupIso.Deg2.Cl.q_budget' GroupIso.Deg2.Cl.o_dimI'
  GroupIso.Deg2.Cl.o_BI' GroupIso.Deg2.Cl.o_dimE' GroupIso.Deg2.Cl.o_actE' GroupIso.Deg2.Cl.o_AE'
  GroupIso.Deg2.Cl.o_BE' GroupIso.Deg2.Cl.o_iota' GroupIso.Deg2.Cl.o_pi' GroupIso.Deg2.Cl.o_ker'
  GroupIso.Deg2.Cl.toRR_polyTime GroupIso.Deg2.Cl.ptE_polyTime' GroupIso.Deg2.Cl.boff_eq
  GroupIso.Deg2.Cl.bτ_val GroupIso.Deg2.Cl.boff_succ GroupIso.Deg2.Cl.boff_mono
  GroupIso.Deg2.Cl.boff_add_le GroupIso.Deg2.Cl.bdiag_apply GroupIso.Deg2.Cl.bdiag_mul
  GroupIso.Deg2.Cl.bdiag_one GroupIso.Deg2.Cl.sum_bτ GroupIso.Deg2.Cl.bdiag_mulVec
  GroupIso.Deg2.Cl.copyBlk_mul GroupIso.Deg2.Cl.copyBlk_one GroupIso.Deg2.Cl.copyBlk_apply_ne
  GroupIso.Deg2.Cl.copyBlk_apply GroupIso.Deg2.Cl.swapIdx_val GroupIso.Deg2.Cl.copyBlk_swap
  GroupIso.Deg2.Cl.bdiag_copy_Zsub GroupIso.Deg2.Cl.kU_eq_elim GroupIso.Deg2.Cl.getKS_polyTime
  GroupIso.Deg2.Cl.kTy_polyTime GroupIso.Deg2.Cl.kMu_polyTime GroupIso.Deg2.Cl.kEmb_polyTime
  GroupIso.Deg2.Cl.kU_polyTime GroupIso.Deg2.Cl.trP_polyTime GroupIso.Deg2.Cl.tyMat_polyTime
  GroupIso.Deg2.Cl.kN_polyTime GroupIso.Deg2.Cl.kOff_polyTime GroupIso.Deg2.Cl.kDim_polyTime
  GroupIso.Deg2.Cl.copyEnt_polyTime GroupIso.Deg2.Cl.getKS_polyTime' GroupIso.Deg2.Cl.kTy_polyTime'
  GroupIso.Deg2.Cl.kMu_polyTime' GroupIso.Deg2.Cl.kEmb_polyTime' GroupIso.Deg2.Cl.kU_polyTime'
  GroupIso.Deg2.Cl.tyMat_polyTime' GroupIso.Deg2.Cl.kN_polyTime' GroupIso.Deg2.Cl.kOff_polyTime'
  GroupIso.Deg2.Cl.kDim_polyTime' GroupIso.Deg2.Cl.copyEnt_polyTime'
  GroupIso.Deg2.Cl.resRow_polyTime GroupIso.Deg2.Cl.resBlock_polyTime GroupIso.Deg2.Cl.resL_polyTime
  GroupIso.Deg2.Cl.kcCol_polyTime GroupIso.Deg2.Cl.kcBlock_polyTime
  GroupIso.Deg2.Cl.kerCols_polyTime GroupIso.Deg2.Cl.crdL_polyTime GroupIso.Deg2.Cl.affP_polyTime
  GroupIso.Deg2.Cl.extP_polyTime GroupIso.Deg2.Cl.iotaDiff_polyTime GroupIso.Deg2.Cl.bBlock_polyTime
  GroupIso.Deg2.Cl.boundsL_polyTime GroupIso.Deg2.Cl.flagL_polyTime GroupIso.Deg2.Cl.affP_polyTime'
  GroupIso.Deg2.Cl.extP_polyTime' GroupIso.Deg2.Cl.iotaDiff_polyTime'
  GroupIso.Deg2.Cl.crdL_polyTime' GroupIso.Deg2.Cl.resL_polyTime' GroupIso.Deg2.Cl.kerCols_polyTime'
  GroupIso.Deg2.Cl.boundsL_polyTime' GroupIso.Deg2.Cl.flagL_polyTime'
  GroupIso.Deg2.Cl.matOps_evalL_polyTime' GroupIso.Deg2.Cl.affJ_polyTime
  GroupIso.Deg2.Cl.repsE_polyTime GroupIso.Deg2.Cl.msOf_polyTime GroupIso.Deg2.Cl.affE_polyTime
  GroupIso.Deg2.Cl.targetL_polyTime GroupIso.Deg2.Cl.resAT_tuple_polyTime
  GroupIso.Deg2.Cl.resAT_polyTime GroupIso.Deg2.Cl.resAlg_polyTime GroupIso.Deg2.Cl.sum_map_range
  GroupIso.Deg2.Cl.getD_flatMap_range GroupIso.Deg2.Cl.length_flatMap_range
  GroupIso.Deg2.Cl.decMat_affP GroupIso.Deg2.Cl.decVec_extP GroupIso.Deg2.Cl.decVec_headP
  GroupIso.Deg2.Cl.decVec_iotaDiff GroupIso.Deg2.Cl.decMat_trP GroupIso.Deg2.Cl.nK_eq
  GroupIso.Deg2.Cl.nn_nK GroupIso.Deg2.Cl.sum_take_map GroupIso.Deg2.Cl.kOff_eq
  GroupIso.Deg2.Cl.kDim_eq GroupIso.Deg2.Cl.nn_lt GroupIso.Deg2.Cl.udK_pos GroupIso.Deg2.Cl.getD_bτ
  GroupIso.Deg2.Cl.decMat_resL GroupIso.Deg2.Cl.zz_add GroupIso.Deg2.Cl.zz_sub
  GroupIso.Deg2.Cl.embZ_add GroupIso.Deg2.Cl.embZ_sub GroupIso.Deg2.Cl.zz_bdiag
  GroupIso.Deg2.Cl.decVec_kerCols GroupIso.Deg2.Cl.embZ_sum GroupIso.Deg2.Cl.embZ_equivariant
  GroupIso.Deg2.Cl.ker_clauses_getD GroupIso.Deg2.Cl.embZ_surj GroupIso.Deg2.Cl.embZ_inj
  GroupIso.Deg2.Cl.permRep_decPerm' GroupIso.Deg2.Cl.gensH_map GroupIso.Deg2.Cl.gensH_length
  GroupIso.Deg2.Cl.gensH_getElem GroupIso.Deg2.Cl.eval_gensH GroupIso.Deg2.Cl.reps_forall₂
  GroupIso.Deg2.Cl.repsE_spec GroupIso.Deg2.Cl.L_mul GroupIso.Deg2.Cl.L_one
  GroupIso.Deg2.Cl.L_inv_mul GroupIso.Deg2.Cl.L_mul_inv GroupIso.Deg2.Cl.L_mem_P
  GroupIso.Deg2.Cl.L_mem_N GroupIso.Deg2.Cl.ch_one_mem GroupIso.Deg2.Cl.affMat_isUnit
  GroupIso.Deg2.Cl.affMat_inv' GroupIso.Deg2.Cl.affE_spec GroupIso.Deg2.Cl.Tiles.append
  GroupIso.Deg2.Cl.Tiles.copies GroupIso.Deg2.Cl.Tiles.mem_le GroupIso.Deg2.Cl.Tiles.le
  GroupIso.Deg2.Cl.Tiles.getElem GroupIso.Deg2.Cl.Tiles.getLast GroupIso.Deg2.Cl.kU_le
  GroupIso.Deg2.Cl.kOff_succ GroupIso.Deg2.Cl.tiles_bBlock GroupIso.Deg2.Cl.tiles_boundsL
  GroupIso.Deg2.Cl.mem_boundsL GroupIso.Deg2.Cl.decVec_unitV GroupIso.Deg2.Cl.spanVecs_units
  GroupIso.Deg2.Cl.forall_mem_of_gens GroupIso.Deg2.Cl.repM_kap GroupIso.Deg2.Cl.mapsOK_of_spec
  GroupIso.Deg2.Cl.decVec_ptE GroupIso.Deg2.Cl.kap_gen GroupIso.Deg2.Cl.proj_equivariant
  GroupIso.Deg2.Cl.origin_all GroupIso.Deg2.Cl.hom_eq_of_gens GroupIso.Deg2.Cl.decMat_tyMat
  GroupIso.Deg2.Cl.primeDec GroupIso.Deg2.Cl.φP_injective GroupIso.Deg2.Cl.primeDecVec
  GroupIso.Deg2.Cl.primeDecMat GroupIso.Deg2.Cl.prime_deg GroupIso.Deg2.Cl.length_kerCols
  GroupIso.Deg2.Cl.colMat_kerCols GroupIso.Deg2.Cl.crdL_eq GroupIso.Deg2.Cl.blkOf_eq
  GroupIso.Deg2.Cl.blkOf_one GroupIso.Deg2.Cl.blkOf_mul GroupIso.Deg2.Cl.LZ_apply
  GroupIso.Deg2.Cl.Stab_mul GroupIso.Deg2.Cl.δv_ker GroupIso.Deg2.Cl.δC_spec
  GroupIso.Deg2.Cl.δC_cocycle GroupIso.Deg2.Cl.δC_eq_iff GroupIso.Deg2.Cl.Zsub_lt
  GroupIso.Deg2.Cl.finrank_Zsub_le GroupIso.Deg2.Cl.resL_wf GroupIso.Deg2.Cl.crdL_wf
  GroupIso.Deg2.Cl.zeros_wf GroupIso.Deg2.Cl.unitV_wf GroupIso.Deg2.Cl.primeDec0
  GroupIso.Deg2.Cl.primeDec1 GroupIso.Deg2.Cl.Qj_resAT GroupIso.Deg2.Cl.forall₂_permRep_unique
  GroupIso.Deg2.Cl.eval_outputs GroupIso.Deg2.Cl.LA_apply GroupIso.Deg2.Cl.LA_Zsub
  GroupIso.Deg2.Cl.map_mulVec_φ GroupIso.Deg2.Cl.eval_succ GroupIso.Deg2.Cl.linOK_LA
  GroupIso.Deg2.Cl.chA_mul GroupIso.Deg2.Cl.chA_gen GroupIso.Deg2.Cl.cocOK_chA
  GroupIso.Deg2.Cl.linOK_eq GroupIso.Deg2.Cl.resAT_validFq GroupIso.Deg2.Cl.target_ker
  GroupIso.Deg2.Cl.trans_sub GroupIso.Deg2.Cl.stab_of_coset GroupIso.Deg2.Cl.decVec_targetL
  GroupIso.Deg2.Cl.resAlg_spec GroupIso.Deg2.Cl.cl_residual GroupIso.Deg2.Cl.ptE_mem
  GroupIso.Deg2.Cl.qtmt_polyTime
#assert_proved GroupIso.Deg2.Cl.originAlg_polyTime GroupIso.Deg2.Cl.colA_polyTime
  GroupIso.Deg2.Cl.colABlk_polyTime GroupIso.Deg2.Cl.colB_polyTime GroupIso.Deg2.Cl.colBBlk_polyTime
  GroupIso.Deg2.Cl.rhsO_polyTime GroupIso.Deg2.Cl.decVec_flatMap_blk GroupIso.Deg2.Cl.blk_colA
  GroupIso.Deg2.Cl.blk_colB GroupIso.Deg2.Cl.blk_rhsO GroupIso.Deg2.Cl.blk_colMat
  GroupIso.Deg2.Cl.eq_of_blk GroupIso.Deg2.Cl.length_colsA GroupIso.Deg2.Cl.length_colsB
  GroupIso.Deg2.Cl.blk_colsA GroupIso.Deg2.Cl.blk_colsB_mem GroupIso.Deg2.Cl.originOK_of_solve

-- The setup promises `cl_good` and Step C2 `origin_solvable` (`Deg2/Cl2/`).
#assert_proved GroupIso.Deg2.Cl2.eq_of_forall_dot GroupIso.Deg2.Cl2.dot_mulVec_mulVec
  GroupIso.Deg2.Cl2.card_K GroupIso.Deg2.Cl2.bij_frob GroupIso.Deg2.Cl2.sigmaE_apply
  GroupIso.Deg2.Cl2.sigmaE_sigmaE GroupIso.Deg2.Cl2.sigmaE_ne_refl GroupIso.Deg2.Cl2.quadQ_apply
  GroupIso.Deg2.Cl2.oG_quadQ GroupIso.Deg2.Cl2.spG_formMat GroupIso.Deg2.Cl2.sigma_mulVec
  GroupIso.Deg2.Cl2.uG_sigma GroupIso.Deg2.Cl2.toClForm_derived GroupIso.Deg2.Cl2.exists_sub_finrank
  GroupIso.Deg2.Cl2.herm_single GroupIso.Deg2.Cl2.toClForm_valid GroupIso.Deg2.Cl2.toClForm_stable
  GroupIso.Deg2.Cl2.charP_K GroupIso.Deg2.Cl2.toClFactor_derived GroupIso.Deg2.Cl2.toClFactor_valid
  GroupIso.Deg2.Cl2.group_classical GroupIso.Deg2.Cl2.group_perfect'
  GroupIso.Deg2.Cl2.group_perfect
#assert_proved GroupIso.Deg2.Cl2.dualHomR_val GroupIso.Deg2.Cl2.dualHomR_dualHomR
  GroupIso.Deg2.Cl2.det_dualHomR GroupIso.Deg2.Cl2.thetaOf_mem GroupIso.Deg2.Cl2.thetaOf_surj
  GroupIso.Deg2.Cl2.invT_mul_of_iso GroupIso.Deg2.Cl2.herm_iso GroupIso.Deg2.Cl2.polar_eq
  GroupIso.Deg2.Cl2.orth_iso GroupIso.Deg2.Cl2.Lmap_rel GroupIso.Deg2.Cl2.Lmap_inj
  GroupIso.Deg2.Cl2.Lmap_bij GroupIso.Deg2.Cl2.kap_gen' GroupIso.Deg2.Cl2.kap_surj
  GroupIso.Deg2.Cl2.repM_kap'
#assert_proved GroupIso.Deg2.Cl2.matrix_eq_of_mulVec GroupIso.Deg2.Cl2.witness_of_rel
  GroupIso.Deg2.Cl2.factorOf_lt GroupIso.Deg2.Cl2.factor_valid GroupIso.Deg2.Cl2.factor_stable
  GroupIso.Deg2.Cl2.jOf_inj GroupIso.Deg2.Cl2.fsOf_derived GroupIso.Deg2.Cl2.fsOf_stable
  GroupIso.Deg2.Cl2.rOf_apply GroupIso.Deg2.Cl2.rOf_surj GroupIso.Deg2.Cl2.lEquiv_rel
  GroupIso.Deg2.Cl2.act_rel GroupIso.Deg2.Cl2.classical_witness GroupIso.Deg2.Cl2.deg_one
  GroupIso.Deg2.Cl2.rr_valid GroupIso.Deg2.Cl2.L_eq_one GroupIso.Deg2.Cl2.good_ker
  GroupIso.Deg2.Cl2.good_of_valid GroupIso.Deg2.Cl.cl_good
#assert_proved GroupIso.Deg2.Cl2.ch_fibre GroupIso.Deg2.Cl2.pushCoc_kap
  GroupIso.Deg2.Cl2.pushCoc_cocycle GroupIso.Deg2.Cl2.colMat_mulVec_sum
  GroupIso.Deg2.Cl2.blk_colsB_eq GroupIso.Deg2.Cl2.origin_solvable'
  GroupIso.Deg2.Cl.origin_solvable GroupIso.Deg2.Cl.originAlg_spec GroupIso.Deg2.Cl.cl_origin
-- The supplied coordinates (`Deg2/Cl2/Coords.lean`) and the merge data read off from them
-- (`Deg2/Cl2/MergeData.lean`, `Deg2/Cl2/MergeDataPolyTime.lean`).
#assert_proved GroupIso.Deg2.ClassicalFactor.coordMap GroupIso.Deg2.ClassicalQTMTInst.twistOf
  GroupIso.Deg2.ClassicalQTMTInst.coordOf GroupIso.Deg2.ClassicalQTMTInst.ActionOK
  GroupIso.Deg2.ClassicalQTMTInst.Valid GroupIso.Deg2.Cl2.MergeOK GroupIso.Deg2.Cl2.DualPair
#assert_proved GroupIso.Deg2.Cl2.coordMap_self GroupIso.Deg2.Cl2.coordMap_add
  GroupIso.Deg2.Cl2.coordMap_zero GroupIso.Deg2.Cl2.coordHom GroupIso.Deg2.Cl2.coordHom_apply
  GroupIso.Deg2.Cl2.coordMap_smul GroupIso.Deg2.Cl2.coordMap_sum GroupIso.Deg2.Cl2.frobR
  GroupIso.Deg2.Cl2.frobR_apply GroupIso.Deg2.Cl2.frobV GroupIso.Deg2.Cl2.frobV_apply
  GroupIso.Deg2.Cl2.frobV_mulVec
#assert_proved GroupIso.Deg2.Cl2.entN GroupIso.Deg2.Cl2.colElt GroupIso.Deg2.Cl2.colVecF
  GroupIso.Deg2.Cl2.pairMat GroupIso.Deg2.Cl2.twC GroupIso.Deg2.Cl2.mTup GroupIso.Deg2.Cl2.pairB
  GroupIso.Deg2.Cl2.fieldT GroupIso.Deg2.Cl2.natT GroupIso.Deg2.Cl2.pairT GroupIso.Deg2.Cl2.mdT
  GroupIso.Deg2.Cl2.mdAlg GroupIso.Deg2.Cl2.dec_powE' GroupIso.Deg2.Cl2.dec_frobE
  GroupIso.Deg2.Cl2.dotE_eq_rd GroupIso.Deg2.Cl2.decFp_rd GroupIso.Deg2.Cl2.dec_colElt
  GroupIso.Deg2.Cl2.dot_mulVec_rect GroupIso.Deg2.Cl2.eq_of_dot_rect GroupIso.Deg2.Cl2.pairB₂
  GroupIso.Deg2.Cl2.pair_spec GroupIso.Deg2.Cl2.mem_mdT GroupIso.Deg2.Cl2.mdT_nodup
  GroupIso.Deg2.Cl2.dualPair_iff GroupIso.Deg2.Cl2.pair_unique GroupIso.Deg2.Cl2.mdAlg_spec
  GroupIso.Deg2.Cl2.colElt_polyTime GroupIso.Deg2.Cl2.colElt_polyTime'
  GroupIso.Deg2.Cl2.colVecF_polyTime GroupIso.Deg2.Cl2.colVecF_polyTime'
  GroupIso.Deg2.Cl2.pairMat_polyTime GroupIso.Deg2.Cl2.pairMat_polyTime'
  GroupIso.Deg2.Cl2.mdT_polyTime GroupIso.Deg2.Cl2.factors_tup GroupIso.Deg2.Cl2.mTup_polyTime
  GroupIso.Deg2.Cl2.mdAlg_polyTime GroupIso.Deg2.Cl2.merge_data GroupIso.Deg2.Cl2.encMTup
  GroupIso.Deg2.Cl2.encCFTup GroupIso.Deg2.Cl2.encCQTup
#assert_proved GroupIso.Deg2.Cl.cl_merge
#assert_proved_modulo GroupIso.Deg2.prop_deg2_classical
  [GroupIso.Classical.family_representation_reduction, GroupIso.Deg2.Cl.cl_projected]

-- Section results recorded as `proved` in the formalization map.
#assert_proved GroupIso.Deg2.thm_deg2 GroupIso.Deg2.prop_deg2_classical
  GroupIso.Deg2.transport_intersection GroupIso.Deg2.Alg.recursion_template
  GroupIso.Deg2.transport_frames GroupIso.Deg2.transport_degree_two_evaluation
  GroupIso.Deg2.Alg.quadratic_terminal

end GroupIso.Verification
