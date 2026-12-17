import GroupIso.Deg2.R4b.Reduce
import GroupIso.Deg2.W4Bridge.NormalCore
import GroupIso.Deg2.W6R4.Main
import GroupIso.Verification.Audit

/-! Axiom audit for wave 6, key `R4`: Step L2 of `quadratic:completion` (`quadratic:step-classical`, with
the proof of `transport:quadratic-terminal`).

* `GroupIso.W5R4.core_recognition` is proved (`W6R4.core_recognition_proof`) with the explicit
  recognition algorithm `W6R4.rcg` (`Deg2/W6R4/Alg.lean`) and its polynomial time
  (`W6R4.rcg_polyTime`, from `Cited.sims71_membership` and `Cited.sims71_order`, both already on
  the path of `GroupIso.headline`), and the correctness of the algorithm, `W6R4.rec_spec`; all
  proved, with no new axiom.
* Proved ingredients of the correctness: the natural modules of a core call form a system of
  blocks (`W6R4.blk_reps`, `W6R4.blk_system`); the same-factor test groups them by factors
  (`W6R4.same_iff_fac`); natural coordinates in the stable range (`W6R4.NatHyp64.natCoords_spec`,
  with the Witt index transported, `W6R4.transport_classical_w`, and duals,
  `W6R4.classical_dual`); the classical factors of the output are valid and stable with the image
  of `H` as their group (`W6R4.factor_spec`); isomorphisms of natural modules dualize
  (`W6R4.dual_iso`).
* The correctness `W6R4.rec_spec` (`Deg2/W6R4/Main.lean`): the setting (`Setup.lean`), the labels
  and the intertwiners of the natural modules (`Labels.lean`), the dual coordinates (`DualAbs.lean`,
  `DualCoords.lean`), the pieces of the factor modules (`BlockMV.lean`, `Pieces.lean`), the
  coordinates of the argument spaces (`LabCoords.lean`), the cover map and its kernel
  (`Cover.lean`, `Kernel.lean`), and the fields of `RecSpec` (`Lin.lean`, `LinParts.lean`,
  `GensBD.lean`, `LinMain.lean`, `Struct.lean`).
* `RecOut`, `RecSpec` and the auxiliary definitions moved, unchanged, from `Deg2/R4b/W5Recog.lean`
  to `Deg2/R4b/W5RecogDefs.lean`.
* Off the path of `GroupIso.headline`: `W3R4.classical_gens_gap` was proved from
  `W4Bridge.classical_gens_normal_gap` (the same computation with the normality of `D`), which
  moved, unchanged with `W4Bridge.ClassGensN`, from `Deg2/W4Bridge/NormalCore.lean` to
  `Deg2/W4Bridge/NormalGap.lean` (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`). Since wave 8 both are deleted
  (their consumers are stated for every `C_* ≥ C₂`) and `ClassGensN` is back in
  `Deg2/W4Bridge/NormalCore.lean` (`Verification/W8Gap.lean`). -/

namespace GroupIso.Verification

-- `Deg2/W6R4/Alg.lean`: the recognition algorithm.
#assert_proved GroupIso.W6R4.nbk GroupIso.W6R4.blk GroupIso.W6R4.ndk GroupIso.W6R4.dmod
  GroupIso.W6R4.ngen GroupIso.W6R4.gmk GroupIso.W6R4.bdEnt GroupIso.W6R4.bdPair
  GroupIso.W6R4.pairMats GroupIso.W6R4.same GroupIso.W6R4.repOf GroupIso.W6R4.reps
  GroupIso.W6R4.nfac GroupIso.W6R4.jOf GroupIso.W6R4.repJ GroupIso.W6R4.ncOf GroupIso.W6R4.cfMk
  GroupIso.W6R4.facOf GroupIso.W6R4.cpOf GroupIso.W6R4.homPairs GroupIso.W6R4.homB
  GroupIso.W6R4.isNat GroupIso.W6R4.labB GroupIso.W6R4.eqLab GroupIso.W6R4.lbk GroupIso.W6R4.labBlks
  GroupIso.W6R4.labIdx GroupIso.W6R4.transposeK GroupIso.W6R4.fldOf GroupIso.W6R4.adim
  GroupIso.W6R4.fdimOf GroupIso.W6R4.natG GroupIso.W6R4.tgtMat GroupIso.W6R4.srcMat
  GroupIso.W6R4.coordSys GroupIso.W6R4.commBk GroupIso.W6R4.natE GroupIso.W6R4.dualE
  GroupIso.W6R4.lcoordOf GroupIso.W6R4.yOf GroupIso.W6R4.pieceVecs GroupIso.W6R4.modBlks
  GroupIso.W6R4.EinvOf GroupIso.W6R4.EOf GroupIso.W6R4.gensIdx GroupIso.W6R4.rgMat
  GroupIso.W6R4.RgOf GroupIso.W6R4.pszs GroupIso.W6R4.pmats GroupIso.W6R4.pinvs GroupIso.W6R4.bdBlk
  GroupIso.W6R4.modMat GroupIso.W6R4.xsMat GroupIso.W6R4.recOf GroupIso.W6R4.rcg

-- `Deg2/W6R4/PolyTime.lean`: its polynomial time.
#assert_proved GroupIso.W6R4.natBlocks_polyTime' GroupIso.W6R4.matOn_polyTime'
  GroupIso.W6R4.permOf_polyTime' GroupIso.W6R4.natCoords_polyTime' GroupIso.W6R4.formAlg_polyTime'
  GroupIso.W6R4.sumShapeT_polyTime' GroupIso.W6R4.dimSum_polyTime'' GroupIso.W6R4.nbk_polyTime
  GroupIso.W6R4.blk_polyTime GroupIso.W6R4.nbk_polyTime' GroupIso.W6R4.blk_polyTime'
  GroupIso.W6R4.ndk_polyTime GroupIso.W6R4.dmod_polyTime GroupIso.W6R4.ngen_polyTime
  GroupIso.W6R4.ndk_polyTime' GroupIso.W6R4.dmod_polyTime' GroupIso.W6R4.ngen_polyTime'
  GroupIso.W6R4.gmk_polyTime GroupIso.W6R4.gmk_polyTime' GroupIso.W6R4.cfMk_polyTime
  GroupIso.W6R4.cpMk_polyTime GroupIso.W6R4.recMk_polyTime GroupIso.W6R4.ord_comp
  GroupIso.W6R4.bdEnt_polyTime GroupIso.W6R4.bdEnt_polyTime' GroupIso.W6R4.bdPair_polyTime
  GroupIso.W6R4.bdPair_polyTime' GroupIso.W6R4.pairMats_polyTime GroupIso.W6R4.same_polyTime
  GroupIso.W6R4.repOf_polyTime GroupIso.W6R4.reps_polyTime GroupIso.W6R4.nfac_polyTime
  GroupIso.W6R4.repJ_polyTime GroupIso.W6R4.jOf_polyTime GroupIso.W6R4.ncOf_polyTime
  GroupIso.W6R4.facOf_polyTime GroupIso.W6R4.cpOf_polyTime GroupIso.W6R4.homPairs_polyTime
  GroupIso.W6R4.homB_polyTime GroupIso.W6R4.homB_polyTime' GroupIso.W6R4.isNat_polyTime
  GroupIso.W6R4.labB_polyTime GroupIso.W6R4.lbk_polyTime GroupIso.W6R4.labBlks_polyTime
  GroupIso.W6R4.labIdx_polyTime GroupIso.W6R4.transposeK_polyTime GroupIso.W6R4.transposeK_polyTime'
  GroupIso.W6R4.fdimOf_polyTime GroupIso.W6R4.tgtMat_polyTime GroupIso.W6R4.coordSys_polyTime
  GroupIso.W6R4.dualE_polyTime GroupIso.W6R4.natE_polyTime GroupIso.W6R4.lcoordOf_polyTime
  GroupIso.W6R4.yOf_polyTime GroupIso.W6R4.pieceVecs_polyTime GroupIso.W6R4.modBlks_polyTime
  GroupIso.W6R4.modBlks_polyTime' GroupIso.W6R4.EinvOf_polyTime GroupIso.W6R4.EOf_polyTime
  GroupIso.W6R4.gensIdx_polyTime GroupIso.W6R4.rgMat_polyTime GroupIso.W6R4.RgOf_polyTime
  GroupIso.W6R4.pszs_polyTime GroupIso.W6R4.pmats_polyTime GroupIso.W6R4.pinvs_polyTime
  GroupIso.W6R4.bdBlk_polyTime GroupIso.W6R4.modMat_polyTime GroupIso.W6R4.xsMat_polyTime
  GroupIso.W6R4.recOf_polyTime GroupIso.W6R4.rcg_polyTime

-- `Deg2/W6R4/Lists.lean`: list bookkeeping (labels, representatives, generator indexing).
#assert_proved GroupIso.W6R4.mem_filter_range GroupIso.W6R4.headD_map_succ
  GroupIso.W6R4.head_filter_range GroupIso.W6R4.head_filter_range_self GroupIso.W6R4.head_filter_idx
  GroupIso.W6R4.eqLab_iff GroupIso.W6R4.lbk_spec GroupIso.W6R4.lbk_eq_of_labB GroupIso.W6R4.lbk_lbk
  GroupIso.W6R4.mem_labBlks GroupIso.W6R4.lbk_mem_labBlks GroupIso.W6R4.labBlks_nodup
  GroupIso.W6R4.labIdx_spec GroupIso.W6R4.labs_nodup GroupIso.W6R4.getD_labBlks_lt
  GroupIso.W6R4.lbk_getD_labBlks GroupIso.W6R4.labIdx_getD_labBlks GroupIso.W6R4.repOf_spec
  GroupIso.W6R4.repOf_eq_of GroupIso.W6R4.repOf_lt GroupIso.W6R4.repOf_repOf GroupIso.W6R4.mem_reps
  GroupIso.W6R4.reps_nodup GroupIso.W6R4.repOf_mem_reps GroupIso.W6R4.jOf_spec GroupIso.W6R4.repJ_lt
  GroupIso.W6R4.repOf_repJ GroupIso.W6R4.jOf_repJ GroupIso.W6R4.repJ_injective
  GroupIso.W6R4.length_gensIdx GroupIso.W6R4.flatMap_range_pairs GroupIso.W6R4.getD_gensIdx

-- `Deg2/W6R4/Transport.lean`: transport of classical groups with their Witt index.
#assert_proved GroupIso.W6R4.semiMap GroupIso.W6R4.semiMap_add GroupIso.W6R4.semiMap_smul
  GroupIso.W6R4.semiMap_zero GroupIso.W6R4.semiMap_injective GroupIso.W6R4.exists_image_sub
  GroupIso.W6R4.mulVec_inv_semiMap GroupIso.W6R4.dot_map GroupIso.W6R4.dot_congr_semi
  GroupIso.W6R4.transport_classical_w

-- `Deg2/W6R4/Dual.lean`: the dual of a classical group is classical.
#assert_proved GroupIso.W6R4.invT GroupIso.W6R4.invT_val GroupIso.W6R4.invT_invT
  GroupIso.W6R4.map_congr_on GroupIso.W6R4.invT_eq_conj GroupIso.W6R4.transport_refl_apply
  GroupIso.W6R4.matrix_eq_of_forms' GroupIso.W6R4.transport_apply GroupIso.W6R4.polar_preserved
  GroupIso.W6R4.classical_dual

-- `Deg2/W6R4/NatCoords64.lean`: natural coordinates in the stable range.
#assert_proved GroupIso.W6R4.NatHyp64 GroupIso.W6R4.NatHyp64.chyp
  GroupIso.W6R4.NatHyp64.natCoords_spec

-- `Deg2/W6R4/Blocks.lean`: systems of blocks, irreducibility, kernel criterion, Schur.
#assert_proved GroupIso.W6R4.natActD_mul' GroupIso.W6R4.natActD_one' GroupIso.W6R4.natActDHom
  GroupIso.W6R4.natActD_eq_one_iff GroupIso.W6R4.natActD_mulSingle_ne
  GroupIso.W6R4.natActD_mulSingle_same GroupIso.W6R4.factor_nontrivial GroupIso.W6R4.IrredA
  GroupIso.W6R4.schur GroupIso.W6R4.BlkSys GroupIso.W6R4.BlkSys.actA GroupIso.W6R4.BlkSys.actA_apply
  GroupIso.W6R4.BlkSys.irred GroupIso.W6R4.BlkSys.trivial_iff GroupIso.W6R4.BlkSys.ker_iff
  GroupIso.W6R4.BlkSys.iso_of_eq

-- `Deg2/W6R4/Semilinear.lean`: isomorphisms of natural modules are semilinear and dualize.
#assert_proved GroupIso.W6R4.exists_scalar GroupIso.W6R4.smul_cancel GroupIso.W6R4.dual_iso

-- `Deg2/W6R4/Sem.lean`: the natural modules of a core call as a block system.
#assert_proved GroupIso.W6R4.xOf GroupIso.W6R4.le_H GroupIso.W6R4.coreSub_gens GroupIso.W6R4.dmod_eq
  GroupIso.W6R4.ngen_eq GroupIso.W6R4.blk_mem GroupIso.W6R4.gmk_getD GroupIso.W6R4.x1_eq
  GroupIso.W6R4.genH GroupIso.W6R4.blk_reps GroupIso.W6R4.blk_system

-- `Deg2/W6R4/Order.lean`: the same-factor test.
#assert_proved GroupIso.W6R4.toGL GroupIso.W6R4.toGL_val GroupIso.W6R4.toGL_eq_one
  GroupIso.W6R4.genL_eq_range GroupIso.W6R4.card_range_toGL GroupIso.W6R4.index_eq_iff_ker
  GroupIso.W6R4.pairMat GroupIso.W6R4.decMat_bdPair GroupIso.W6R4.pairMat_mul
  GroupIso.W6R4.pairMat_one GroupIso.W6R4.pairHom GroupIso.W6R4.pairHom_apply
  GroupIso.W6R4.pairMat_eq_one GroupIso.W6R4.isLift_of_dec GroupIso.W6R4.card_genL
  GroupIso.W6R4.ker_toGL GroupIso.W6R4.bool_eq_iff GroupIso.W6R4.pairMats_getD
  GroupIso.W6R4.same_iff_ker

-- `Deg2/W6R4/NatMatWF.lean`: well-formed natural matrices.
#assert_proved GroupIso.W6R4.natMat_rows GroupIso.W6R4.natMat_wf

-- `Deg2/W6R4/Factor.lean`: grouping and natural coordinates of a block.
#assert_proved GroupIso.W6R4.two_le_sum GroupIso.W6R4.ndk_eq_getD GroupIso.W6R4.pair_budget
  GroupIso.W6R4.same_iff_fac GroupIso.W6R4.natActD_eq_natRep GroupIso.W6R4.natCoords_block

-- `Deg2/W6R4/Factor2.lean`: the classical factors of the recognition output.
#assert_proved GroupIso.W6R4.natCoords_eq GroupIso.W6R4.formAlg_some'
  GroupIso.W6R4.range_eq_closure_gens GroupIso.W6R4.factor_spec

-- `Deg2/W6R4/Setup.lean`: the setting of the correctness proof.
#assert_proved GroupIso.W6R4.blockRep_colM GroupIso.W6R4.colK GroupIso.W6R4.BlkFacts
  GroupIso.W6R4.blk_reps_colM GroupIso.W6R4.BlkData GroupIso.W6R4.Setup GroupIso.W6R4.exists_setup
  GroupIso.W6R4.factor_spec_at GroupIso.W6R4.Setup.x GroupIso.W6R4.Setup.x1
  GroupIso.W6R4.Setup.gens_rep GroupIso.W6R4.Setup.gmk_wf GroupIso.W6R4.Setup.gmk_entry
  GroupIso.W6R4.Setup.ndk_budget GroupIso.W6R4.Setup.hdec GroupIso.W6R4.Setup.hS
  GroupIso.W6R4.Setup.fac

-- `Deg2/W6R4/Labels.lean`: labels and intertwiners.
#assert_proved GroupIso.W6R4.mem_spanVecs_of_mem' GroupIso.W6R4.spanVecs_nil''
  GroupIso.W6R4.interBasis_sol GroupIso.W6R4.interBasis_ne_zero GroupIso.W6R4.interBasis_ne_nil
  GroupIso.W6R4.matOfAdd GroupIso.W6R4.matOfAdd_mulVec GroupIso.W6R4.matOfAdd_inter
  GroupIso.W6R4.matOfAdd_ne_zero GroupIso.W6R4.dim_eq_of_bij GroupIso.W6R4.forall_of_gens
  GroupIso.W6R4.inter_of_gens GroupIso.W6R4.Setup.genH_exists GroupIso.W6R4.Setup.homB_iff
  GroupIso.W6R4.Setup.homB_eq GroupIso.W6R4.Setup.homB_sol GroupIso.W6R4.Setup.homB_ne_nil
  GroupIso.W6R4.Setup.homB_head_ne GroupIso.W6R4.Setup.inter_bij GroupIso.W6R4.Setup.ndk_pos
  GroupIso.W6R4.Setup.facF GroupIso.W6R4.Setup.jOf_facts GroupIso.W6R4.Setup.isNat_iff
  GroupIso.W6R4.Setup.isNat_of GroupIso.W6R4.Setup.isNat_rep GroupIso.W6R4.Setup.mat_of_iso
  GroupIso.W6R4.Setup.jOf_eq GroupIso.W6R4.Setup.jOf_repOf GroupIso.W6R4.Setup.compose
  GroupIso.W6R4.Setup.iso_of_labB GroupIso.W6R4.Setup.Ymat GroupIso.W6R4.Setup.yOf_spec
  GroupIso.W6R4.Setup.ndk_lbk GroupIso.W6R4.Setup.labB_rep GroupIso.W6R4.Setup.lbk_nat

-- `Deg2/W6R4/DualAbs.lean`: existence of dual coordinates.
#assert_proved GroupIso.W6R4.dual_coords_exist

-- `Deg2/W6R4/DualCoords.lean`: the dual coordinates of the algorithm.
#assert_proved GroupIso.W6R4.iotaF GroupIso.W6R4.coordMap_eq_iota GroupIso.W6R4.iotaF_eq_flat
  GroupIso.W6R4.iotaF_add GroupIso.W6R4.iotaF_bij GroupIso.W6R4.iotaF_expand
  GroupIso.W6R4.decMat_transposeK GroupIso.W6R4.Setup.dual_ne GroupIso.W6R4.Setup.dual_exists
  GroupIso.W6R4.Setup.srcMat_dec GroupIso.W6R4.Setup.coordSys_iff
  GroupIso.W6R4.Setup.coordSys_ne_nil GroupIso.W6R4.Setup.iotaF_zero GroupIso.W6R4.Setup.dualE_spec

-- `Deg2/W6R4/BlockMV.lean`: block-diagonal matrices in coordinates.
#assert_proved GroupIso.W6R4.offs_inj GroupIso.W6R4.offs_add_lt GroupIso.W6R4.mv_of_lt
  GroupIso.W6R4.blockDiag_of_cols GroupIso.W6R4.blockDiag_unique GroupIso.W6R4.shapeDim_sumShape'
  GroupIso.W6R4.mv_reindex_finCongr GroupIso.W6R4.blockDiag_shapeMat
  GroupIso.W6R4.blockDiag_tensorMatP GroupIso.W6R4.decMat_tensorMatP_bdMat

-- `Deg2/W6R4/Pieces.lean`: the pieces of the factor modules.
#assert_proved GroupIso.W6R4.flatMap_getD_offs GroupIso.W6R4.mulVecF_colsMatR
  GroupIso.W6R4.Setup.mem_modBlks GroupIso.W6R4.Setup.active_iff GroupIso.W6R4.Setup.sum_ndk_modBlks
  GroupIso.W6R4.Setup.pszs_eq GroupIso.W6R4.Setup.sum_pszs GroupIso.W6R4.Setup.ndk_le
  GroupIso.W6R4.Setup.Pm GroupIso.W6R4.Setup.colI GroupIso.W6R4.Setup.Ck
  GroupIso.W6R4.Setup.pieceVec_dec GroupIso.W6R4.Setup.Pm_col GroupIso.W6R4.Setup.Pm_col_vec
  GroupIso.W6R4.Setup.pszs_getD GroupIso.W6R4.Setup.colI_inter GroupIso.W6R4.Setup.Ck_inter
  GroupIso.W6R4.Setup.Pm_isUnit GroupIso.W6R4.Setup.Pm_blockDiag

-- `Deg2/W6R4/LabCoords.lean`: the coordinates of the argument spaces.
#assert_proved GroupIso.W6R4.Setup.PsiOK GroupIso.W6R4.Setup.lab_coords
  GroupIso.W6R4.Setup.N_eq_of_psi GroupIso.W6R4.Setup.N_eq_one

-- `Deg2/W6R4/Cover.lean`: the cover map.
#assert_proved GroupIso.W6R4.exists_lift GroupIso.W6R4.lift_injective GroupIso.W6R4.lift_range
  GroupIso.W6R4.memGrp GroupIso.W6R4.Setup.cpR GroupIso.W6R4.Setup.cpR_eq
  GroupIso.W6R4.Setup.cpR_len GroupIso.W6R4.Setup.cpR_get GroupIso.W6R4.Setup.nbk_pos
  GroupIso.W6R4.Setup.cpR_fac GroupIso.W6R4.Setup.PsiAll GroupIso.W6R4.Setup.PsiAll_apply
  GroupIso.W6R4.Setup.psi_eq_of_N GroupIso.W6R4.Setup.psi_eq_one_of_N GroupIso.W6R4.Setup.Psi_surj

-- `Deg2/W6R4/Kernel.lean`: the kernel of the cover map.
#assert_proved GroupIso.W6R4.Setup.actImage_val GroupIso.W6R4.Setup.jIdx_lt
  GroupIso.W6R4.Setup.N_eq_one_of_psi GroupIso.W6R4.Setup.ker_Psi_le GroupIso.W6R4.Setup.ker_le_Psi

-- `Deg2/W6R4/Lin.lean`: listed fields, the action on the argument spaces.
#assert_proved GroupIso.W6R4.getD_map_of_lt GroupIso.W6R4.mv_decMat_congr
  GroupIso.W6R4.blockDiag_congr GroupIso.W6R4.lam_exists GroupIso.W6R4.rcg_eq GroupIso.W6R4.rcg_Xs
  GroupIso.W6R4.rcg_Rg GroupIso.W6R4.rcg_E GroupIso.W6R4.rcg_Einv GroupIso.W6R4.rcg_bl
  GroupIso.W6R4.rcg_labs GroupIso.W6R4.rcg_ldims GroupIso.W6R4.rcg_lcoords
  GroupIso.W6R4.Setup.facOf_gens_len GroupIso.W6R4.Setup.genOffset_eq GroupIso.W6R4.Setup.N_det

-- `Deg2/W6R4/LinParts.lean`: the listed matrices decoded.
#assert_proved GroupIso.W6R4.Setup.EOf_dec GroupIso.W6R4.Setup.E_blockDiag
  GroupIso.W6R4.Setup.modMat_dec GroupIso.W6R4.Setup.xsMat_dec

-- `Deg2/W6R4/GensBD.lean`: the generator and block-diagonal clauses.
#assert_proved GroupIso.W6R4.Setup.rg_dec GroupIso.W6R4.Setup.gens_clause
  GroupIso.W6R4.Setup.bd_clause

-- `Deg2/W6R4/LinMain.lean`: the field lin of RecSpec.
#assert_proved GroupIso.W6R4.Setup.lin_main

-- `Deg2/W6R4/Struct.lean`: the other fields of RecSpec.
#assert_proved GroupIso.W6R4.compEntry_lt GroupIso.W6R4.shapeEntry_lt GroupIso.W6R4.wf_tensorMatP
  GroupIso.W6R4.wf_idMatP' GroupIso.W6R4.wf_matInvP' GroupIso.W6R4.dotRow_lt'
  GroupIso.W6R4.wf_colsMatR GroupIso.W6R4.velt_mulVecF_lt GroupIso.W6R4.Setup.active_of
  GroupIso.W6R4.Setup.pieceSizes_eq GroupIso.W6R4.Setup.E_wf GroupIso.W6R4.Setup.E_inv
  GroupIso.W6R4.Setup.rcg_cp GroupIso.W6R4.Setup.mem_gensIdx GroupIso.W6R4.Setup.ngens_cp
  GroupIso.W6R4.Setup.cp_facts GroupIso.W6R4.Setup.primeDim_eq GroupIso.W6R4.Setup.sum_le_natDims
  GroupIso.W6R4.Setup.budget_facts

-- The correctness of the algorithm and the targets, fully proved.
#assert_proved GroupIso.W6R4.rec_spec GroupIso.W6R4.core_recognition_proof
  GroupIso.W5R4.core_recognition GroupIso.Deg2.W3R4.classical_instance_mats
  GroupIso.Deg2.R4.classical_reduce GroupIso.Deg2.R4.core_reduce

-- Off the headline path.
#assert_proved GroupIso.W4Bridge.ClassGensN.classGens

end GroupIso.Verification
