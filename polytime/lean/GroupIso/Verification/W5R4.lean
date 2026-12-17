import GroupIso.Deg2.R4b.Reduce
import GroupIso.Deg2.Ctrl.Main
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key `R4`: Step L2 of `quadratic:completion` (with the proof of `transport:quadratic-terminal`) and the threshold constant
of `transport:degree-two-evaluation`.

* `GroupIso.Deg2.W3R4.classical_instance_mats` is proved from the algorithmic sub-step
  `GroupIso.W5R4.core_recognition` (the recognition of the classical factors of a core call with
  natural coordinates and the decomposition of its active factor modules into labelled natural and
  dual modules, `Deg2/R4b/W5Recog.lean`): the expansion of the tensor module along the pieces of
  the factor modules, the coordinate change, the permutation presentation of the cover with
  `C = 1`, and their polynomial time are proved (`Deg2/R4b/W5*.lean`). `InstMats` and
  `fullImage` moved, unchanged, to `Deg2/R4b/MatsDefs.lean`.
* `GroupIso.Deg2.transport_degree_two_evaluation` uses `W4R4.local_eval_large`, through the
  restated `W3Eval.tree_general_eval` (which now provides a threshold constant `C_* ≥ C`), so it no
  longer uses `W3R4.classical_gens_gap`; neither `classical_gens_gap` nor
  `W4Bridge.classical_gens_normal_gap` is on the path of `GroupIso.headline`. -/

namespace GroupIso.Verification

-- `Deg2/R4b/W5Recog.lean`: the definitions of the recognition sub-step.
#assert_proved GroupIso.W5R4.RecOut GroupIso.W5R4.RecOut.equivTuple GroupIso.W5R4.RecOut.enc
  GroupIso.W5R4.labOf GroupIso.W5R4.ldimOf GroupIso.W5R4.pieceSizes GroupIso.W5R4.ngens
  GroupIso.W5R4.RecSpec

-- `Deg2/R4b/W5Split.lean`: consecutive blocks, the expansion of a tensor module along the pieces
-- of its factor modules, the source map and the entries of the expanded matrix.
#assert_proved GroupIso.W5R4.offs GroupIso.W5R4.pieceOf GroupIso.W5R4.offs_cons_succ
  GroupIso.W5R4.offs_succ GroupIso.W5R4.offs_le_sum GroupIso.W5R4.offs_add_le
  GroupIso.W5R4.offs_mono GroupIso.W5R4.pieceOf_offs GroupIso.W5R4.exists_offs
  GroupIso.W5R4.sum_map_mul GroupIso.W5R4.offs_map_mul GroupIso.W5R4.sum_map_mul_left
  GroupIso.W5R4.offs_map_mul_left GroupIso.W5R4.BlockDiagMV GroupIso.W5R4.shapeDim_flatten
  GroupIso.W5R4.mv_shapeMat_flatten GroupIso.W5R4.mv_shapeMat_single GroupIso.W5R4.mv_kron_one_right
  GroupIso.W5R4.map_range_getD GroupIso.W5R4.szs GroupIso.W5R4.pcF GroupIso.W5R4.expC
  GroupIso.W5R4.expS GroupIso.W5R4.srcC GroupIso.W5R4.srcS GroupIso.W5R4.PzOK
  GroupIso.W5R4.length_szs GroupIso.W5R4.getD_szs GroupIso.W5R4.compDim_pcF
  GroupIso.W5R4.compDim_append GroupIso.W5R4.inner GroupIso.W5R4.expC_two
  GroupIso.W5R4.shapeDim_inner GroupIso.W5R4.shapeDim_expC GroupIso.W5R4.pcF_length
  GroupIso.W5R4.mem_pcF GroupIso.W5R4.mem_expC GroupIso.W5R4.mem_expS GroupIso.W5R4.encC
  GroupIso.W5R4.srcC_enc GroupIso.W5R4.exists_encC GroupIso.W5R4.BDf GroupIso.W5R4.mv_pc_append
  GroupIso.W5R4.expC_one GroupIso.W5R4.inner_eq GroupIso.W5R4.map_shapeDim_one
  GroupIso.W5R4.mv_expC_one GroupIso.W5R4.map_shapeDim_inner GroupIso.W5R4.map_shapeDim_inner2
  GroupIso.W5R4.mv_expC_two GroupIso.W5R4.srcC_lt GroupIso.W5R4.mv_expC GroupIso.W5R4.shapeDim_expS
  GroupIso.W5R4.map_shapeDim_expC GroupIso.W5R4.map_shapeDim_single GroupIso.W5R4.flatten_single
  GroupIso.W5R4.srcS_offs GroupIso.W5R4.getD_map_compDim GroupIso.W5R4.srcS_lt GroupIso.W5R4.mv_expS
  GroupIso.W5R4.offs_add_inj GroupIso.W5R4.bdf_one GroupIso.W5R4.srcS_inj

-- `Deg2/R4b/W5Comp.lean`: the computable forms of the expansion and of the source map.
#assert_proved GroupIso.W5R4.offsL GroupIso.W5R4.pieceL GroupIso.W5R4.take_succ_sum
  GroupIso.W5R4.offsL_eq GroupIso.W5R4.pieceL_eq GroupIso.W5R4.Par GroupIso.W5R4.Tri
  GroupIso.W5R4.toTri GroupIso.W5R4.mapLd GroupIso.W5R4.szF GroupIso.W5R4.labAt GroupIso.W5R4.pcT
  GroupIso.W5R4.exp1 GroupIso.W5R4.exp2r GroupIso.W5R4.exp2 GroupIso.W5R4.expCT GroupIso.W5R4.expST
  GroupIso.W5R4.facIdx GroupIso.W5R4.dimAt GroupIso.W5R4.cdT GroupIso.W5R4.cdL GroupIso.W5R4.S2
  GroupIso.W5R4.s2t GroupIso.W5R4.s2k1 GroupIso.W5R4.s2st GroupIso.W5R4.s2s GroupIso.W5R4.s2r
  GroupIso.W5R4.s2k2 GroupIso.W5R4.src2 GroupIso.W5R4.srcCT GroupIso.W5R4.srcSF

-- `Deg2/R4b/W5Inst.lean`: the instance of Step L2 from the recognition, and the computable forms.
#assert_proved GroupIso.W5R4.pzOf GroupIso.W5R4.adOf GroupIso.W5R4.T0 GroupIso.W5R4.parOf
  GroupIso.W5R4.srcL GroupIso.W5R4.Tm GroupIso.W5R4.mvT GroupIso.W5R4.instQ GroupIso.W5R4.instC
  GroupIso.W5R4.buildOut GroupIso.W5R4.szF_eq GroupIso.W5R4.length_pzOf GroupIso.W5R4.pcT_eq
  GroupIso.W5R4.expCT_eq GroupIso.W5R4.expST_eq GroupIso.W5R4.cdT_eq GroupIso.W5R4.srcCT_eq
  GroupIso.W5R4.srcSF_eq

-- `Deg2/R4b/W5Spec.lean`: the coordinate change intertwines the actions.
#assert_proved GroupIso.W5R4.szs_pzOf GroupIso.W5R4.pzOK_pzOf GroupIso.W5R4.shape_len
  GroupIso.W5R4.shape_idx GroupIso.W5R4.shape_pz GroupIso.W5R4.instQ_d GroupIso.W5R4.instQ_D
  GroupIso.W5R4.srcS_lt' GroupIso.W5R4.sigE GroupIso.W5R4.sigE_apply GroupIso.W5R4.invOK_adOf
  GroupIso.W5R4.biMat_adOf GroupIso.W5R4.bMat_adOf GroupIso.W5R4.dec_T0 GroupIso.W5R4.dec_Tm
  GroupIso.W5R4.blockDiag_transpose GroupIso.W5R4.blockDiag_one_rep GroupIso.W5R4.map_pow_zmod
  GroupIso.W5R4.factorMat_zmod GroupIso.W5R4.actFam_aux GroupIso.W5R4.Tm_intertwine

-- `Deg2/R4b/W5Group.lean`: the cover as the permutation group of the instance.
#assert_proved GroupIso.W5R4.offs_genOffset GroupIso.W5R4.getD_gensLen GroupIso.W5R4.genOffset_lt
  GroupIso.W5R4.exists_genOffset GroupIso.W5R4.gensOK_iff GroupIso.W5R4.exists_gen
  GroupIso.W5R4.factor_closure GroupIso.W5R4.FG GroupIso.W5R4.cover_closure GroupIso.W5R4.actFam_mul
  GroupIso.W5R4.actFam_one GroupIso.W5R4.actFam_inj GroupIso.W5R4.bdM GroupIso.W5R4.bdM_injective
  GroupIso.W5R4.exists_piI

-- `Deg2/R4b/W5Main.lean`: Step L2 from the recognition meets `InstMats`.
#assert_proved GroupIso.W5R4.decVec_matVecP_cast GroupIso.W5R4.spanVecs_map_cast
  GroupIso.W5R4.degree_le' GroupIso.W5R4.mem_vecs_instQ GroupIso.W5R4.instMats_buildOut

-- `Deg2/R4b/W5PolyTime.lean`: polynomial time.
#assert_proved GroupIso.W5R4.dimSum_polyTime' GroupIso.W5R4.offsL_polyTime
  GroupIso.W5R4.offsL_polyTime' GroupIso.W5R4.pieceL_polyTime GroupIso.W5R4.encPar
  GroupIso.W5R4.encTri GroupIso.W5R4.pieceL_polyTime' GroupIso.W5R4.mapLd_polyTime
  GroupIso.W5R4.mapLd_polyTime' GroupIso.W5R4.szF_polyTime GroupIso.W5R4.szF_polyTime'
  GroupIso.W5R4.labAt_polyTime GroupIso.W5R4.labAt_polyTime' GroupIso.W5R4.pcT_polyTime
  GroupIso.W5R4.pcT_polyTime' GroupIso.W5R4.exp1_polyTime GroupIso.W5R4.exp2r_polyTime
  GroupIso.W5R4.exp2_polyTime GroupIso.W5R4.exp1_polyTime' GroupIso.W5R4.exp2_polyTime'
  GroupIso.W5R4.expCT_polyTime GroupIso.W5R4.expST_polyTime GroupIso.W5R4.facIdx_polyTime
  GroupIso.W5R4.facIdx_polyTime' GroupIso.W5R4.dimAt_polyTime GroupIso.W5R4.dimAt_polyTime'
  GroupIso.W5R4.cdT_polyTime GroupIso.W5R4.cdL_polyTime GroupIso.W5R4.encS2
  GroupIso.W5R4.s2t_polyTime GroupIso.W5R4.s2t_polyTime' GroupIso.W5R4.s2k1_polyTime
  GroupIso.W5R4.s2k1_polyTime' GroupIso.W5R4.s2st_polyTime GroupIso.W5R4.s2st_polyTime'
  GroupIso.W5R4.s2s_polyTime GroupIso.W5R4.s2s_polyTime' GroupIso.W5R4.s2r_polyTime
  GroupIso.W5R4.s2r_polyTime' GroupIso.W5R4.s2k2_polyTime GroupIso.W5R4.s2k2_polyTime'
  GroupIso.W5R4.src2_polyTime GroupIso.W5R4.src2_polyTime' GroupIso.W5R4.cdL_polyTime'
  GroupIso.W5R4.srcCT_polyTime GroupIso.W5R4.srcCT_polyTime' GroupIso.W5R4.srcSF_polyTime
  GroupIso.W5R4.recTuple_polyTime GroupIso.W5R4.rcp_polyTime GroupIso.W5R4.rlabs_polyTime
  GroupIso.W5R4.rldims_polyTime GroupIso.W5R4.rlcoords_polyTime GroupIso.W5R4.rbl_polyTime
  GroupIso.W5R4.rE_polyTime GroupIso.W5R4.rEinv_polyTime GroupIso.W5R4.rRg_polyTime
  GroupIso.W5R4.rXs_polyTime GroupIso.W5R4.encIn GroupIso.W5R4.qtup_polyTime
  GroupIso.W5R4.q1_polyTime GroupIso.W5R4.q2_polyTime GroupIso.W5R4.kinds_polyTime
  GroupIso.W5R4.parOf_polyTime GroupIso.W5R4.eSel GroupIso.W5R4.eList GroupIso.W5R4.eSel_polyTime
  GroupIso.W5R4.eList_polyTime GroupIso.W5R4.T0_eq GroupIso.W5R4.T0_polyTime
  GroupIso.W5R4.xlen_polyTime GroupIso.W5R4.shT_polyTime GroupIso.W5R4.srcL_polyTime
  GroupIso.W5R4.Tm_polyTime GroupIso.W5R4.mvT_polyTime GroupIso.W5R4.instQT
  GroupIso.W5R4.instQ_tuple GroupIso.W5R4.instQT_polyTime GroupIso.W5R4.instQ_polyTime
  GroupIso.W5R4.encCT GroupIso.W5R4.instC_polyTime GroupIso.W5R4.buildOut_polyTime

-- The targets, modulo the remaining algorithmic sub-step.
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_instance_mats [GroupIso.W5R4.core_recognition]
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_instance [GroupIso.W5R4.core_recognition]
#assert_proved_modulo GroupIso.Deg2.R4.classical_reduce [GroupIso.W5R4.core_recognition]
#assert_proved_modulo GroupIso.Deg2.R4.core_reduce [GroupIso.W5R4.core_recognition]

-- `transport:degree-two-evaluation` without `classical_gens_gap`.
#assert_proved_modulo GroupIso.Deg2.W3Eval.tree_general_eval [GroupIso.Deg2.W4Eval.step_prepare_act]
#assert_proved_modulo GroupIso.Deg2.transport_degree_two_evaluation
  [GroupIso.Deg2.W4Eval.step_prepare_act, GroupIso.Deg2.R4.classical_reduce,
    GroupIso.Deg2.prop_deg2_classical]

end GroupIso.Verification
