import GroupIso.MatrixGroup.LC.FacMain
import GroupIso.Verification.Audit

/-! Axiom audit for wave 2 of step P5, `app:matrix-links` (`matrix:local-structural-input-its-construction`): the explicit
factors of the central product (`MatrixGroup/LinksAbstract.lean`), the block steps
(`MatrixGroup/LC/FacBlock.lean`), the existence (`MatrixGroup/LC/FacExist.lean`) and the
algorithm with its polynomial time and correctness (`MatrixGroup/LC/FacAlgo.lean`,
`MatrixGroup/LC/FacCorrect.lean`, `MatrixGroup/LC/FacTest.lean`, `MatrixGroup/LC/FacPerm.lean`,
`MatrixGroup/LC/FacDerived.lean`, `MatrixGroup/LC/FacCent*.lean`, `MatrixGroup/LC/FacMblk*.lean`,
`MatrixGroup/LC/FacMain.lean`). -/

namespace GroupIso.Verification

-- `LinksAbstract`: the subdirect-product argument, explicitly.
#assert_proved GroupIso.MatrixGroup.LCLinks.NormIn
  GroupIso.MatrixGroup.LCLinks.mem_sup_iff_of_normalizes
  GroupIso.MatrixGroup.LCLinks.comm_mul_central GroupIso.MatrixGroup.LCLinks.centralMod_of_mem'
  GroupIso.MatrixGroup.LCLinks.commutator_le_of_decomp GroupIso.MatrixGroup.LCLinks.sup_comm_le
  GroupIso.MatrixGroup.LCLinks.sup_inf_le GroupIso.MatrixGroup.LCLinks.comm_le_inf
  GroupIso.MatrixGroup.LCLinks.NormIn.inf GroupIso.MatrixGroup.LCLinks.NormIn.sup
  GroupIso.MatrixGroup.LCLinks.mem_inf_iInf GroupIso.MatrixGroup.LCLinks.normIn_inf_iInf
  GroupIso.MatrixGroup.LCLinks.le_iInf_sup GroupIso.MatrixGroup.LCLinks.commutator_self_le
  GroupIso.MatrixGroup.LCLinks.isQuasisimple_of_surj GroupIso.MatrixGroup.LCLinks.cen_of_mem_K
  GroupIso.MatrixGroup.LCLinks.jker GroupIso.MatrixGroup.LCLinks.mem_jker
  GroupIso.MatrixGroup.LCLinks.J GroupIso.MatrixGroup.LCLinks.mem_J
  GroupIso.MatrixGroup.LCLinks.jker_le GroupIso.MatrixGroup.LCLinks.O_le_jker
  GroupIso.MatrixGroup.LCLinks.jker_anti GroupIso.MatrixGroup.LCLinks.cen_conj
  GroupIso.MatrixGroup.LCLinks.jker_normIn GroupIso.MatrixGroup.LCLinks.comm_mem_O
  GroupIso.MatrixGroup.LCLinks.Z0_central GroupIso.MatrixGroup.LCLinks.NC
  GroupIso.MatrixGroup.LCLinks.J_eq_M_of_not_NC GroupIso.MatrixGroup.LCLinks.NC_of_J_ne
  GroupIso.MatrixGroup.LCLinks.J_ne_M GroupIso.MatrixGroup.LCLinks.nc_quasisimple
  GroupIso.MatrixGroup.LCLinks.nc_cover GroupIso.MatrixGroup.LCLinks.nc_surj
  GroupIso.MatrixGroup.LCLinks.nc_perfect GroupIso.MatrixGroup.LCLinks.M_le_comm_sup_J
  GroupIso.MatrixGroup.LCLinks.jker_max GroupIso.MatrixGroup.LCLinks.J_eq_of_le
  GroupIso.MatrixGroup.LCLinks.M_le_J_sup GroupIso.MatrixGroup.LCLinks.Z0
  GroupIso.MatrixGroup.LCLinks.R GroupIso.MatrixGroup.LCLinks.Q
  GroupIso.MatrixGroup.LCLinks.R_cen GroupIso.MatrixGroup.LCLinks.R_inf_J_le
  GroupIso.MatrixGroup.LCLinks.R_sup_J GroupIso.MatrixGroup.LCLinks.R_le_comm_sup_Z0
  GroupIso.MatrixGroup.LCLinks.inf_iInf_insert GroupIso.MatrixGroup.LCLinks.inf_iInf_univ
  GroupIso.MatrixGroup.LCLinks.crt_step GroupIso.MatrixGroup.LCLinks.M_le_sup_R_Z0
  GroupIso.MatrixGroup.LCLinks.M_le_sup_commR_Z0 GroupIso.MatrixGroup.LCLinks.M_le_comm_sup_Z0
  GroupIso.MatrixGroup.LCLinks.Q_le_R GroupIso.MatrixGroup.LCLinks.Q_le_M
  GroupIso.MatrixGroup.LCLinks.Q_le_K GroupIso.MatrixGroup.LCLinks.Q_sup_K
  GroupIso.MatrixGroup.LCLinks.Q_le_comm_sup_O GroupIso.MatrixGroup.LCLinks.Q_quasisimpleMod
  GroupIso.MatrixGroup.LCLinks.Q_commute GroupIso.MatrixGroup.LCLinks.sup_Q
  GroupIso.MatrixGroup.LCLinks.R_congr GroupIso.MatrixGroup.LCLinks.Q_congr
  GroupIso.MatrixGroup.LCLinks.comm_normIn GroupIso.MatrixGroup.LCLinks.index_le
-- The statements moved from `CentralProduct`, now proved.
#assert_proved GroupIso.MatrixGroup.links_subdirect_perfect GroupIso.MatrixGroup.links_index
  GroupIso.MatrixGroup.links_factors

-- `LC/FacBlock`: the block steps.
#assert_proved GroupIso.MatrixGroup.LCLinks.exists_blockIdx GroupIso.MatrixGroup.LCLinks.U_eq_of_idx
  GroupIso.MatrixGroup.LCLinks.L_eq_of_idx GroupIso.MatrixGroup.LCLinks.decomp_finrank
  GroupIso.MatrixGroup.LCLinks.sum_list_range GroupIso.MatrixGroup.LCLinks.sum_flatMap
  GroupIso.MatrixGroup.LCLinks.sum_range_tsub_of_le GroupIso.MatrixGroup.LCLinks.exists_basOK
  GroupIso.MatrixGroup.LCLinks.exists_basOK_block GroupIso.MatrixGroup.LCLinks.blockImg
  GroupIso.MatrixGroup.LCLinks.eq_of_blockImg_eq GroupIso.MatrixGroup.LCLinks.blockImgEquiv
  GroupIso.MatrixGroup.LCLinks.blockImg_props GroupIso.MatrixGroup.LCLinks.blockImg_relIndex
  GroupIso.MatrixGroup.LCLinks.conj_mem_stab GroupIso.MatrixGroup.LCLinks.conj_mem_blockKer
  GroupIso.MatrixGroup.LCLinks.isQuasisimpleMod_map GroupIso.MatrixGroup.LCLinks.relIndex_map_equiv
  GroupIso.MatrixGroup.LCLinks.exists_conj_block GroupIso.MatrixGroup.LCLinks.conj_localS_le
#assert_proved GroupIso.MatrixGroup.flag_dim_sum GroupIso.MatrixGroup.flag_faithful
  GroupIso.MatrixGroup.links_mblk_index GroupIso.MatrixGroup.links_center_card
  GroupIso.MatrixGroup.links_mblk_normal

-- `LC/FacExist`: the setting and the existence of the central product.
#assert_proved GroupIso.MatrixGroup.LCLinks.LsOf GroupIso.MatrixGroup.LCLinks.KsOf
  GroupIso.MatrixGroup.LCLinks.opc_conj GroupIso.MatrixGroup.LCLinks.opc_le
  GroupIso.MatrixGroup.LCLinks.mblk_le GroupIso.MatrixGroup.LCLinks.facSetting
  GroupIso.MatrixGroup.LCLinks.central_normal GroupIso.MatrixGroup.LCLinks.central_index
  GroupIso.MatrixGroup.app_matrix_links_exists

-- `LC/FacAlgo`: the algorithm and its polynomial time.
#assert_proved GroupIso.MatrixGroup.LCLinks.tOf GroupIso.MatrixGroup.LCLinks.cenAll
  GroupIso.MatrixGroup.LCLinks.ncOf GroupIso.MatrixGroup.LCLinks.jGens
  GroupIso.MatrixGroup.LCLinks.clsOf GroupIso.MatrixGroup.LCLinks.repsOf
  GroupIso.MatrixGroup.LCLinks.rGens GroupIso.MatrixGroup.LCLinks.qGens
  GroupIso.MatrixGroup.LCLinks.factorOf GroupIso.MatrixGroup.LCLinks.facAlg
  GroupIso.MatrixGroup.LCLinks.linksTuple_polyTime GroupIso.MatrixGroup.LCLinks.linksBase_polyTime
  GroupIso.MatrixGroup.LCLinks.tOf_polyTime GroupIso.MatrixGroup.LCLinks.matBase_polyTime
  GroupIso.MatrixGroup.LCLinks.range_tOf_polyTime GroupIso.MatrixGroup.LCLinks.cenAll_polyTime
  GroupIso.MatrixGroup.LCLinks.ncOf_polyTime GroupIso.MatrixGroup.LCLinks.jGens_polyTime
  GroupIso.MatrixGroup.LCLinks.clsOf_polyTime GroupIso.MatrixGroup.LCLinks.repsOf_polyTime
  GroupIso.MatrixGroup.LCLinks.rGens_polyTime GroupIso.MatrixGroup.LCLinks.qGens_polyTime
  GroupIso.MatrixGroup.LCLinks.factorOf_polyTime GroupIso.MatrixGroup.LCLinks.facAlg_polyTime

-- `LC/FacCorrect`: correctness from the specifications of the sub-algorithms.
#assert_proved GroupIso.MatrixGroup.LCLinks.Cen GroupIso.MatrixGroup.LCLinks.SubSpec
  GroupIso.MatrixGroup.LCLinks.setting_of GroupIso.MatrixGroup.LCLinks.cenAll_iff
  GroupIso.MatrixGroup.LCLinks.mem_ncOf GroupIso.MatrixGroup.LCLinks.jGens_spec
  GroupIso.MatrixGroup.LCLinks.cen_iff_J GroupIso.MatrixGroup.LCLinks.mem_clsOf
  GroupIso.MatrixGroup.LCLinks.clsOf_sub GroupIso.MatrixGroup.LCLinks.clsOf_congr
  GroupIso.MatrixGroup.LCLinks.mem_repsOf GroupIso.MatrixGroup.LCLinks.self_mem_clsOf
  GroupIso.MatrixGroup.LCLinks.rGens_spec GroupIso.MatrixGroup.LCLinks.qGens_spec
  GroupIso.MatrixGroup.LCLinks.zGens_spec GroupIso.MatrixGroup.LCLinks.headD_mem_of_mem
  GroupIso.MatrixGroup.LCLinks.facAlg_spec

-- `LC/FacTest`: the centrality test (`fac_central_test`, moved from `LC/FacSteps`).
#assert_proved GroupIso.MatrixGroup.LCLinks.subVecF GroupIso.MatrixGroup.LCLinks.uSpan
  GroupIso.MatrixGroup.LCLinks.sgOf GroupIso.MatrixGroup.LCLinks.commTest
  GroupIso.MatrixGroup.LCLinks.cenTest GroupIso.MatrixGroup.LCLinks.subVecF_polyTime
  GroupIso.MatrixGroup.LCLinks.uSpan_polyTime GroupIso.MatrixGroup.LCLinks.sgOf_polyTime
  GroupIso.MatrixGroup.LCLinks.commTest_polyTime GroupIso.MatrixGroup.LCLinks.cenTest_polyTime
  GroupIso.MatrixGroup.LCLinks.subVecF_dec GroupIso.MatrixGroup.LCLinks.vecSpan_uSpan
  GroupIso.MatrixGroup.LCLinks.commTest_iff GroupIso.MatrixGroup.LCLinks.centralMod_closure_sup
  GroupIso.MatrixGroup.LCLinks.comm_mem_blockKer_iff GroupIso.MatrixGroup.LCLinks.cenTest_spec
  GroupIso.MatrixGroup.LCLinks.fac_central_test

-- `LC/FacPerm`: matrix groups as permutation groups on their vectors, straight-line programs
-- evaluated on matrices, and the group theory of derived subgroups.
#assert_proved GroupIso.MatrixGroup.LCLinks.normalIn_le_normalizer
  GroupIso.MatrixGroup.LCLinks.comm_closure_le GroupIso.MatrixGroup.LCLinks.comm_le_self
  GroupIso.MatrixGroup.LCLinks.normalIn_comm GroupIso.MatrixGroup.LCLinks.conjClosureIn_comm_eq
  GroupIso.MatrixGroup.LCLinks.comm_sup_eq GroupIso.MatrixGroup.LCLinks.map_conjClosureIn
  GroupIso.MatrixGroup.LCLinks.IsLift GroupIso.MatrixGroup.LCLinks.isLift_unique
  GroupIso.MatrixGroup.LCLinks.exists_forall₂_lifts GroupIso.MatrixGroup.LCLinks.forall₂_mem_left
  GroupIso.MatrixGroup.LCLinks.forall₂_mem_right GroupIso.MatrixGroup.LCLinks.matGroup_eq_closure
  GroupIso.MatrixGroup.LCLinks.vecPermL GroupIso.MatrixGroup.LCLinks.glinPerm
  GroupIso.MatrixGroup.LCLinks.glinPerm_injective GroupIso.MatrixGroup.LCLinks.vecEquivL
  GroupIso.MatrixGroup.LCLinks.vecHom GroupIso.MatrixGroup.LCLinks.vecHom_injective
  GroupIso.MatrixGroup.LCLinks.vecHom_apply GroupIso.MatrixGroup.LCLinks.vecPermL_rep
  GroupIso.MatrixGroup.LCLinks.zeroF GroupIso.MatrixGroup.LCLinks.normF
  GroupIso.MatrixGroup.LCLinks.matOpsF GroupIso.MatrixGroup.LCLinks.zeroF_dec
  GroupIso.MatrixGroup.LCLinks.normF_dec GroupIso.MatrixGroup.LCLinks.normF_wf
  GroupIso.MatrixGroup.LCLinks.psiM GroupIso.MatrixGroup.LCLinks.isLift_iff
  GroupIso.MatrixGroup.LCLinks.isLift_normF GroupIso.MatrixGroup.LCLinks.liftsOK_normF_of_isLift
  GroupIso.MatrixGroup.LCLinks.matOpsF_evalL_spec GroupIso.MatrixGroup.LCLinks.vecPermL_polyTime
  GroupIso.MatrixGroup.LCLinks.length_normF_le GroupIso.MatrixGroup.LCLinks.normF_polyTime
  GroupIso.MatrixGroup.LCLinks.matOpsF_evalL_polyTime

-- `LC/FacDerived`: the derived subgroup modulo `O_p(H)` (`fac_derived`, moved from
-- `LC/FacSteps`).
#assert_proved GroupIso.MatrixGroup.LCLinks.derGrp GroupIso.MatrixGroup.LCLinks.derRels
  GroupIso.MatrixGroup.LCLinks.derAlg GroupIso.MatrixGroup.LCLinks.map_decPerm_of_forall₂
  GroupIso.MatrixGroup.LCLinks.NCSpecL GroupIso.MatrixGroup.LCLinks.derAlg_spec
  GroupIso.MatrixGroup.LCLinks.encDer GroupIso.MatrixGroup.LCLinks.derP_polyTime
  GroupIso.MatrixGroup.LCLinks.derD_polyTime GroupIso.MatrixGroup.LCLinks.derBudget_polyTime
  GroupIso.MatrixGroup.LCLinks.derGens_polyTime GroupIso.MatrixGroup.LCLinks.derM_polyTime
  GroupIso.MatrixGroup.LCLinks.derGrp_polyTime GroupIso.MatrixGroup.LCLinks.rels_polyTime
  GroupIso.MatrixGroup.LCLinks.derRels_polyTime GroupIso.MatrixGroup.LCLinks.derAlg_polyTime
  GroupIso.MatrixGroup.LCLinks.fac_derived

-- `LC/FacCent*`: the central elements of the local components (`fac_central`, moved from
-- `LC/FacSteps`): the centre of the commutant, block coordinates, pairs and the pointwise
-- stabiliser, compression, correctness and polynomial time.
#assert_proved GroupIso.MatrixGroup.LCLinks.CommS GroupIso.MatrixGroup.LCLinks.CenterS
  GroupIso.MatrixGroup.LCLinks.isInvariant_iSup GroupIso.MatrixGroup.LCLinks.iSup_simple_eq_top
  GroupIso.MatrixGroup.LCLinks.eq_zero_of_center GroupIso.MatrixGroup.LCLinks.finrank_center_le
  GroupIso.MatrixGroup.LCLinks.cBas GroupIso.MatrixGroup.LCLinks.cBlk
  GroupIso.MatrixGroup.LCLinks.eMats GroupIso.MatrixGroup.LCLinks.fVecs
  GroupIso.MatrixGroup.LCLinks.fAll GroupIso.MatrixGroup.LCLinks.fUnits
  GroupIso.MatrixGroup.LCLinks.pairL GroupIso.MatrixGroup.LCLinks.pOf
  GroupIso.MatrixGroup.LCLinks.dOf GroupIso.MatrixGroup.LCLinks.bdOf
  GroupIso.MatrixGroup.LCLinks.bOf GroupIso.MatrixGroup.LCLinks.nOf
  GroupIso.MatrixGroup.LCLinks.blkOf GroupIso.MatrixGroup.LCLinks.ysOf
  GroupIso.MatrixGroup.LCLinks.zsOf GroupIso.MatrixGroup.LCLinks.n1Of
  GroupIso.MatrixGroup.LCLinks.n2Of GroupIso.MatrixGroup.LCLinks.gensOf
  GroupIso.MatrixGroup.LCLinks.grpOf GroupIso.MatrixGroup.LCLinks.ptsOf
  GroupIso.MatrixGroup.LCLinks.liftsOf GroupIso.MatrixGroup.LCLinks.rawOf
  GroupIso.MatrixGroup.LCLinks.compress GroupIso.MatrixGroup.LCLinks.centStep
  GroupIso.MatrixGroup.LCLinks.centAlg GroupIso.MatrixGroup.LCLinks.basOf
  GroupIso.MatrixGroup.LCLinks.span_basOf GroupIso.MatrixGroup.LCLinks.cBas_basOK
  GroupIso.MatrixGroup.LCLinks.cBlk_isLift GroupIso.MatrixGroup.LCLinks.mem_eSpan_iff
  GroupIso.MatrixGroup.LCLinks.commSub GroupIso.MatrixGroup.LCLinks.mem_fSpan_iff
  GroupIso.MatrixGroup.LCLinks.comm_of_mem_fSpan
  GroupIso.MatrixGroup.LCLinks.fVecs_linearIndependent GroupIso.MatrixGroup.LCLinks.centOf
  GroupIso.MatrixGroup.LCLinks.fVecs_length_le GroupIso.MatrixGroup.LCLinks.combo_mem_span
  GroupIso.MatrixGroup.LCLinks.mem_fAll GroupIso.MatrixGroup.LCLinks.isUnit_of_rank
  GroupIso.MatrixGroup.LCLinks.mem_fUnits GroupIso.MatrixGroup.LCLinks.exists_fUnits
  GroupIso.MatrixGroup.LCLinks.sumPermHom GroupIso.MatrixGroup.LCLinks.sumPermHom_injective
  GroupIso.MatrixGroup.LCLinks.sumPermHom_left GroupIso.MatrixGroup.LCLinks.sumPermHom_right
  GroupIso.MatrixGroup.LCLinks.pairL_rep GroupIso.MatrixGroup.LCLinks.pairHomL
  GroupIso.MatrixGroup.LCLinks.pairHomL_injective GroupIso.MatrixGroup.LCLinks.pairL_rep_pair
  GroupIso.MatrixGroup.LCLinks.pairL_rep_one GroupIso.MatrixGroup.LCLinks.pairHomL_fixes_iff
  GroupIso.MatrixGroup.LCLinks.pairsOf GroupIso.MatrixGroup.LCLinks.pairSet
  GroupIso.MatrixGroup.LCLinks.comm_closures GroupIso.MatrixGroup.LCLinks.closure_pairs_le
  GroupIso.MatrixGroup.LCLinks.pair_mem_closure GroupIso.MatrixGroup.LCLinks.one_pair_mem_closure
  GroupIso.MatrixGroup.LCLinks.pairs_stab_iff GroupIso.MatrixGroup.LCLinks.localS_eq_sup
  GroupIso.MatrixGroup.LCLinks.sgOf_lifts GroupIso.MatrixGroup.LCLinks.psiOf
  GroupIso.MatrixGroup.LCLinks.ysL GroupIso.MatrixGroup.LCLinks.ysL_lifts
  GroupIso.MatrixGroup.LCLinks.sbar GroupIso.MatrixGroup.LCLinks.mem_sbar_of_localS
  GroupIso.MatrixGroup.LCLinks.exists_localS_of_mem_sbar GroupIso.MatrixGroup.LCLinks.sbar_normal
  GroupIso.MatrixGroup.LCLinks.sbar_le_range GroupIso.MatrixGroup.LCLinks.range_primitive
  GroupIso.MatrixGroup.LCLinks.finite_glin GroupIso.MatrixGroup.LCLinks.sbar_semisimple
  GroupIso.MatrixGroup.LCLinks.sbar_homogeneous GroupIso.MatrixGroup.LCLinks.cen_iff_comm
  GroupIso.MatrixGroup.LCLinks.exists_isLift_of_isUnit
  GroupIso.MatrixGroup.LCLinks.exists_forall₂_isLift GroupIso.MatrixGroup.LCLinks.comm_matGroup
  GroupIso.MatrixGroup.LCLinks.exists_fUnits_of_central GroupIso.MatrixGroup.LCLinks.cBas_length_le
  GroupIso.MatrixGroup.LCLinks.log_card_le' GroupIso.MatrixGroup.LCLinks.forall₂_getD'
  GroupIso.MatrixGroup.LCLinks.SCSpec GroupIso.MatrixGroup.LCLinks.compress_spec
  GroupIso.MatrixGroup.LCLinks.PSSpec GroupIso.MatrixGroup.LCLinks.forall₂_pmap
  GroupIso.MatrixGroup.LCLinks.map_val_pmap GroupIso.MatrixGroup.LCLinks.CenJ
  GroupIso.MatrixGroup.LCLinks.stOf GroupIso.MatrixGroup.LCLinks.mblk_le_localS
  GroupIso.MatrixGroup.LCLinks.rawOf_spec GroupIso.MatrixGroup.LCLinks.cenSub
  GroupIso.MatrixGroup.LCLinks.centStep_spec GroupIso.MatrixGroup.LCLinks.centAlg_spec
  GroupIso.MatrixGroup.LCLinks.cBas_polyTime' GroupIso.MatrixGroup.LCLinks.cBlk_polyTime'
  GroupIso.MatrixGroup.LCLinks.pairs_polyTime' GroupIso.MatrixGroup.LCLinks.eMats_polyTime'
  GroupIso.MatrixGroup.LCLinks.fVecs_polyTime' GroupIso.MatrixGroup.LCLinks.allVecs_polyTime
  GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' GroupIso.MatrixGroup.LCLinks.mulU_polyTime'
  GroupIso.MatrixGroup.LCLinks.fAll_polyTime' GroupIso.MatrixGroup.LCLinks.fUnits_polyTime'
  GroupIso.MatrixGroup.LCLinks.pairL_polyTime GroupIso.MatrixGroup.LCLinks.pairL_polyTime'
  GroupIso.MatrixGroup.LCLinks.vecPermL_polyTime' GroupIso.MatrixGroup.LCLinks.normF_polyTime'
  GroupIso.MatrixGroup.LCLinks.permGrp_polyTime' GroupIso.MatrixGroup.LCLinks.compress_polyTime'
  GroupIso.MatrixGroup.LCLinks.addU_polyTime' GroupIso.MatrixGroup.LCLinks.encJj
  GroupIso.MatrixGroup.LCLinks.jJ_polyTime GroupIso.MatrixGroup.LCLinks.jp_polyTime
  GroupIso.MatrixGroup.LCLinks.jd_polyTime GroupIso.MatrixGroup.LCLinks.jbd_polyTime
  GroupIso.MatrixGroup.LCLinks.jo_polyTime GroupIso.MatrixGroup.LCLinks.jloc_polyTime
  GroupIso.MatrixGroup.LCLinks.jn_polyTime GroupIso.MatrixGroup.LCLinks.ysOf_polyTime
  GroupIso.MatrixGroup.LCLinks.zsOf_polyTime GroupIso.MatrixGroup.LCLinks.n1Of_polyTime
  GroupIso.MatrixGroup.LCLinks.n2Of_polyTime GroupIso.MatrixGroup.LCLinks.ptsOf_polyTime
  GroupIso.MatrixGroup.LCLinks.gens2_polyTime GroupIso.MatrixGroup.LCLinks.lifts2_polyTime
  GroupIso.MatrixGroup.LCLinks.gen1_polyTime GroupIso.MatrixGroup.LCLinks.encCS
  GroupIso.MatrixGroup.LCLinks.centStep_polyTime GroupIso.MatrixGroup.LCLinks.length_compress_le
  GroupIso.MatrixGroup.LCLinks.foldl_size_le GroupIso.MatrixGroup.LCLinks.encCA
  GroupIso.MatrixGroup.LCLinks.centAlg_polyTime GroupIso.MatrixGroup.LCLinks.fac_central

-- `LC/FacMblk*`: generators of `M_blk` (`fac_mblk`, moved from `LC/FacSteps`): the action on
-- the blocks, `N_blk`, preimages under the block homomorphisms, correctness and polynomial time.
#assert_proved GroupIso.MatrixGroup.LCLinks.closure_pairs_le_norm
  GroupIso.MatrixGroup.LCLinks.pairs_stab_iff_norm GroupIso.MatrixGroup.LCLinks.spanEqL
  GroupIso.MatrixGroup.LCLinks.blkImgL GroupIso.MatrixGroup.LCLinks.blkPerm
  GroupIso.MatrixGroup.LCLinks.flag_mono GroupIso.MatrixGroup.LCLinks.spanEqL_iff
  GroupIso.MatrixGroup.LCLinks.vecSpan_map_mulVecF GroupIso.MatrixGroup.LCLinks.blockIdx_nodup
  GroupIso.MatrixGroup.LCLinks.U_injective GroupIso.MatrixGroup.LCLinks.exists_image
  GroupIso.MatrixGroup.LCLinks.blkFun GroupIso.MatrixGroup.LCLinks.blkFun_spec
  GroupIso.MatrixGroup.LCLinks.blkFun_eq GroupIso.MatrixGroup.LCLinks.blkFun_mul
  GroupIso.MatrixGroup.LCLinks.blkFun_one GroupIso.MatrixGroup.LCLinks.blkPermHom
  GroupIso.MatrixGroup.LCLinks.blkPermHom_apply GroupIso.MatrixGroup.LCLinks.blkPermHom_eq_one_iff
  GroupIso.MatrixGroup.LCLinks.find?_eq_some_of_unique GroupIso.MatrixGroup.LCLinks.blkPerm_rep
  GroupIso.MatrixGroup.LCLinks.nGensL GroupIso.MatrixGroup.LCLinks.nGrp
  GroupIso.MatrixGroup.LCLinks.nPts GroupIso.MatrixGroup.LCLinks.nRaw
  GroupIso.MatrixGroup.LCLinks.nGens GroupIso.MatrixGroup.LCLinks.mGensOf
  GroupIso.MatrixGroup.LCLinks.mGrpOf GroupIso.MatrixGroup.LCLinks.mLiftsOf
  GroupIso.MatrixGroup.LCLinks.mRawOf GroupIso.MatrixGroup.LCLinks.mStep
  GroupIso.MatrixGroup.LCLinks.mblkAlg GroupIso.MatrixGroup.LCLinks.pairHomN
  GroupIso.MatrixGroup.LCLinks.pairHomN_injective GroupIso.MatrixGroup.LCLinks.pairHomN_fixes_iff
  GroupIso.MatrixGroup.LCLinks.map_val_pmap' GroupIso.MatrixGroup.LCLinks.nRaw_spec
  GroupIso.MatrixGroup.LCLinks.forall₂_const_map GroupIso.MatrixGroup.LCLinks.mRawOf_spec
  GroupIso.MatrixGroup.LCLinks.opc_le_nblk GroupIso.MatrixGroup.LCLinks.nGens_spec
  GroupIso.MatrixGroup.LCLinks.mStep_spec GroupIso.MatrixGroup.LCLinks.mFold_spec
  GroupIso.MatrixGroup.LCLinks.mblkAlg_spec GroupIso.MatrixGroup.LCLinks.spanEqL_polyTime
  GroupIso.MatrixGroup.LCLinks.blkPerm_polyTime' GroupIso.MatrixGroup.LCLinks.nGens_polyTime
  GroupIso.MatrixGroup.LCLinks.mgens2_polyTime GroupIso.MatrixGroup.LCLinks.mlifts2_polyTime
  GroupIso.MatrixGroup.LCLinks.mStep_polyTime GroupIso.MatrixGroup.LCLinks.mblkAlg_polyTime
  GroupIso.MatrixGroup.LCLinks.fac_mblk

-- `app:matrix-links`, the construction: proved, from cited axioms only.
#assert_proved GroupIso.MatrixGroup.app_matrix_links

end GroupIso.Verification
