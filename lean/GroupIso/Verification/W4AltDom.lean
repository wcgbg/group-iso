import GroupIso.MatrixGroup.AltDom.Main
import GroupIso.MatrixGroup.AltDom.Actions
import GroupIso.MatrixGroup.AltReal.Main
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, `thm:alternating-dominant-actions` (proof of `thm:alternating-dominant-actions`) and `app:matrix-alternating-realization` (`app:matrix-alternating-dominant`): the recognition of the
alternating blocks (`MatrixGroup/AltDom/Recognize.lean`) and the realisation of the full
alternating block action (`MatrixGroup/AltReal/*.lean`). -/

namespace GroupIso.Verification

-- The recognition of the alternating blocks (`sec:matrix-alternating-dominant`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.recAlg GroupIso.MatrixGroup.W3AltDom.recAlg_polyTime
  GroupIso.MatrixGroup.W3AltDom.recAlg_spec GroupIso.MatrixGroup.W3AltDom.alt_recognize

-- `thm:alternating-dominant-actions` rests on `alternating_actions` (`LC.block_action` is
-- proved, `Verification/W3Local.lean`), which rests on the running time of its algorithm.
#assert_proved_modulo GroupIso.MatrixGroup.thm_alternating_dominant_actions
  [GroupIso.MatrixGroup.W3AltDom.alternating_actions]
#assert_proved_modulo GroupIso.MatrixGroup.thm_alternating_dominant_actions
  [GroupIso.W4AltDom.actAlg_polyTime]
#assert_proved_modulo GroupIso.MatrixGroup.W3AltDom.alternating_actions
  [GroupIso.W4AltDom.actAlg_polyTime]

-- The alternating actions (`thm:alternating-dominant-actions`): the algorithm, the
-- transversals, the transported coordinates and block groups, the validity of the realisation
-- instance, the data of an alternating block, the assembled homomorphism and presentation, and
-- the section bound of the assembled image.
#assert_proved GroupIso.W4AltDom.blkMat2 GroupIso.W4AltDom.bpt GroupIso.W4AltDom.trAns
  GroupIso.W4AltDom.sameOrb GroupIso.W4AltDom.trMat GroupIso.W4AltDom.repOf
  GroupIso.W4AltDom.basOfR GroupIso.W4AltDom.imgB GroupIso.W4AltDom.chunk
  GroupIso.W4AltDom.realGens GroupIso.W4AltDom.locGens GroupIso.W4AltDom.realInst
  GroupIso.W4AltDom.chunkOff GroupIso.W4AltDom.ambMat GroupIso.W4AltDom.blockOutR
  GroupIso.W4AltDom.altList GroupIso.W4AltDom.szA GroupIso.W4AltDom.aA GroupIso.W4AltDom.fixPerm
  GroupIso.W4AltDom.mA GroupIso.W4AltDom.offA GroupIso.W4AltDom.inBlk GroupIso.W4AltDom.ownerA
  GroupIso.W4AltDom.entryL GroupIso.W4AltDom.rMatL GroupIso.W4AltDom.cIdx GroupIso.W4AltDom.piC
  GroupIso.W4AltDom.muC GroupIso.W4AltDom.genMat GroupIso.W4AltDom.actAlg
  GroupIso.W4AltDom.stabGrp_gens GroupIso.W4AltDom.trAns_spec GroupIso.W4AltDom.sameOrb_iff
  GroupIso.W4AltDom.trMat_spec GroupIso.W4AltDom.repOf_spec GroupIso.W4AltDom.repOf_eq
  GroupIso.W4AltDom.blkMat2_rel GroupIso.W4AltDom.blkMat2_wf GroupIso.W4AltDom.basOK_map
  GroupIso.W4AltDom.bvJ_eq GroupIso.W4AltDom.bvJ_spec GroupIso.W4AltDom.exists_stR
  GroupIso.W4AltDom.exists_cmap GroupIso.W4AltDom.range_eq_BG GroupIso.W4AltDom.cEl_spec
  GroupIso.W4AltDom.cEl_eq GroupIso.W4AltDom.cEl_mul GroupIso.W4AltDom.matLin_blkMat2
  GroupIso.W4AltDom.isDeletedSum_of_constituent GroupIso.W4AltDom.realGens_cases
  GroupIso.W4AltDom.realGens_matOK GroupIso.W4AltDom.realInst_valid
  GroupIso.W4AltDom.realGens_getD_lift GroupIso.W4AltDom.realGens_getD_gen
  GroupIso.W4AltDom.deletedPresentation_transport GroupIso.W4AltDom.tensLin_ambMat
  GroupIso.W4AltDom.card_mrange_le GroupIso.W4AltDom.stab_blockKer_map_conj
  GroupIso.W4AltDom.relIndex_conj GroupIso.W4AltDom.dim_eq_of_map GroupIso.W4AltDom.localS_map_conj
  GroupIso.W4AltDom.isAltLocal_of_map GroupIso.W4AltDom.phi_mem_Sg GroupIso.W4AltDom.cEl_self_eq
  GroupIso.W4AltDom.psiS GroupIso.W4AltDom.blockOutR_ok GroupIso.W4AltDom.offA_eq
  GroupIso.W4AltDom.ownerA_eq GroupIso.W4AltDom.ownerA_cover GroupIso.W4AltDom.entF
  GroupIso.W4AltDom.decMat_rMatL GroupIso.W4AltDom.entF_mulVec GroupIso.W4AltDom.matrix_ext_alt
  GroupIso.W4AltDom.fixPerm_getD GroupIso.W4AltDom.cBG GroupIso.W4AltDom.τH
  GroupIso.W4AltDom.Rmat GroupIso.W4AltDom.Rmat_mulVec GroupIso.W4AltDom.alt_facts
  GroupIso.W4AltDom.cBG_mul GroupIso.W4AltDom.cBG_one GroupIso.W4AltDom.Rmat_mul
  GroupIso.W4AltDom.Rmat_one GroupIso.W4AltDom.RHom GroupIso.W4AltDom.decMat_genMat
  GroupIso.W4AltDom.RHom_homOnMats GroupIso.W4AltDom.RHom_assembled
  GroupIso.W4AltDom.sectionBound_permMatrices GroupIso.W4AltDom.altEmbed_tsingle
  GroupIso.W4AltDom.RHom_sectionBound GroupIso.W4AltDom.homOnMats_unique
  GroupIso.W4AltDom.actAlg_spec

-- `app:matrix-alternating-realization`: the algorithm (`app:matrix-alternating-realization`).
#assert_proved GroupIso.W4AltDom.zsub GroupIso.W4AltDom.vadd GroupIso.W4AltDom.vecEq
  GroupIso.W4AltDom.dmat GroupIso.W4AltDom.orbG GroupIso.W4AltDom.starC GroupIso.W4AltDom.dedupStep
  GroupIso.W4AltDom.dedupL GroupIso.W4AltDom.starsOf GroupIso.W4AltDom.imgC GroupIso.W4AltDom.actSt
  GroupIso.W4AltDom.ind GroupIso.W4AltDom.eqRow GroupIso.W4AltDom.lastRow GroupIso.W4AltDom.sumRow
  GroupIso.W4AltDom.phiRows GroupIso.W4AltDom.phiBasis GroupIso.W4AltDom.epsMat
  GroupIso.W4AltDom.kEnt GroupIso.W4AltDom.kCol GroupIso.W4AltDom.kMat GroupIso.W4AltDom.constPat
  GroupIso.W4AltDom.rootMat GroupIso.W4AltDom.indV GroupIso.W4AltDom.constZero
  GroupIso.W4AltDom.rhsVec GroupIso.W4AltDom.chkEq GroupIso.W4AltDom.isPerm
  GroupIso.W4AltDom.allPairs GroupIso.W4AltDom.pMem GroupIso.W4AltDom.pImg GroupIso.W4AltDom.pHit
  GroupIso.W4AltDom.pairStep GroupIso.W4AltDom.pairOrb GroupIso.W4AltDom.psiOf
  GroupIso.W4AltDom.muOf GroupIso.W4AltDom.tryPi GroupIso.W4AltDom.tauOf GroupIso.W4AltDom.piMu
  GroupIso.W4AltDom.cO GroupIso.W4AltDom.cG GroupIso.W4AltDom.cSt GroupIso.W4AltDom.cA
  GroupIso.W4AltDom.cSig GroupIso.W4AltDom.cN GroupIso.W4AltDom.cM GroupIso.W4AltDom.cE
  GroupIso.W4AltDom.cK GroupIso.W4AltDom.cPM GroupIso.W4AltDom.okS GroupIso.W4AltDom.okAll
  GroupIso.W4AltDom.outOf GroupIso.W4AltDom.cands GroupIso.W4AltDom.realize

-- Its polynomial time.
#assert_proved GroupIso.W4AltDom.zsub_polyTime' GroupIso.W4AltDom.ind_polyTime'
  GroupIso.W4AltDom.vadd_polyTime' GroupIso.W4AltDom.vecEq_polyTime'
  GroupIso.W4AltDom.dmat_polyTime' GroupIso.W4AltDom.orbG_polyTime'
  GroupIso.W4AltDom.starC_polyTime' GroupIso.W4AltDom.dedupL_polyTime'
  GroupIso.W4AltDom.starsOf_polyTime' GroupIso.W4AltDom.imgC_polyTime'
  GroupIso.W4AltDom.actSt_polyTime' GroupIso.W4AltDom.eqRow_polyTime'
  GroupIso.W4AltDom.lastRow_polyTime' GroupIso.W4AltDom.sumRow_polyTime'
  GroupIso.W4AltDom.phiRows_polyTime' GroupIso.W4AltDom.kernel_polyTime''
  GroupIso.W4AltDom.rank_polyTime'' GroupIso.W4AltDom.phiBasis_polyTime'
  GroupIso.W4AltDom.epsMat_polyTime' GroupIso.W4AltDom.kEnt_polyTime'
  GroupIso.W4AltDom.kCol_polyTime' GroupIso.W4AltDom.kMat_polyTime'
  GroupIso.W4AltDom.constPat_polyTime' GroupIso.W4AltDom.indV_polyTime'
  GroupIso.W4AltDom.constZero_polyTime' GroupIso.W4AltDom.rootMat_polyTime'
  GroupIso.W4AltDom.rhsVec_polyTime' GroupIso.W4AltDom.chkEq_polyTime'
  GroupIso.W4AltDom.isPerm_polyTime' GroupIso.W4AltDom.allPairs_polyTime'
  GroupIso.W4AltDom.pMem_polyTime' GroupIso.W4AltDom.pImg_polyTime' GroupIso.W4AltDom.pHit_polyTime'
  GroupIso.W4AltDom.pairStep_polyTime GroupIso.W4AltDom.pairOrb_polyTime
  GroupIso.W4AltDom.pairOrb_polyTime' GroupIso.W4AltDom.psiOf_polyTime'
  GroupIso.W4AltDom.muOf_polyTime' GroupIso.W4AltDom.tryPi_polyTime'
  GroupIso.W4AltDom.tauOf_polyTime' GroupIso.W4AltDom.piMu_polyTime'
  GroupIso.W4AltDom.homogTuple_polyTime GroupIso.W4AltDom.matGrpTuple_polyTime
  GroupIso.W4AltDom.iBase_polyTime GroupIso.W4AltDom.iP_polyTime GroupIso.W4AltDom.iD_polyTime
  GroupIso.W4AltDom.iGens_polyTime GroupIso.W4AltDom.iBud_polyTime GroupIso.W4AltDom.iS_polyTime
  GroupIso.W4AltDom.mapActSt_polyTime' GroupIso.W4AltDom.mapPiMu_polyTime'
  GroupIso.W4AltDom.okS_polyTime' GroupIso.W4AltDom.factorial_polyTime
  GroupIso.W4AltDom.okAll_polyTime' GroupIso.W4AltDom.pairsOf_polyTime'
  GroupIso.W4AltDom.outOf_polyTime' GroupIso.W4AltDom.headD_polyTime'
  GroupIso.W4AltDom.firstOut_polyTime' GroupIso.W4AltDom.cP GroupIso.W4AltDom.cD
  GroupIso.W4AltDom.cB GroupIso.W4AltDom.cGens GroupIso.W4AltDom.cS GroupIso.W4AltDom.cV
  GroupIso.W4AltDom.cW GroupIso.W4AltDom.cO_polyTime GroupIso.W4AltDom.cG_polyTime
  GroupIso.W4AltDom.cSt_polyTime GroupIso.W4AltDom.cA_polyTime GroupIso.W4AltDom.cSig_polyTime
  GroupIso.W4AltDom.cN_polyTime GroupIso.W4AltDom.cM_polyTime GroupIso.W4AltDom.cE_polyTime
  GroupIso.W4AltDom.cK_polyTime GroupIso.W4AltDom.cPM_polyTime GroupIso.W4AltDom.okS_polyTime
  GroupIso.W4AltDom.okAll_polyTime GroupIso.W4AltDom.cands_polyTime GroupIso.W4AltDom.outOf_polyTime
  GroupIso.W4AltDom.realize_polyTime

-- The auxiliary tensors and the uniqueness of presentations (`app:matrix-alternating-realization`).
#assert_proved GroupIso.W4AltDom.tp GroupIso.W4AltDom.ed GroupIso.W4AltDom.tp_apply
  GroupIso.W4AltDom.tp_add_right GroupIso.W4AltDom.tp_smul_right GroupIso.W4AltDom.tp_zero_right
  GroupIso.W4AltDom.ed_apply GroupIso.W4AltDom.permTens_tp GroupIso.W4AltDom.ed_comp_symm
  GroupIso.W4AltDom.permTens_tp_ed GroupIso.W4AltDom.inAug_tp_ed GroupIso.W4AltDom.permTens_add
  GroupIso.W4AltDom.permTens_smul GroupIso.W4AltDom.permTensL GroupIso.W4AltDom.permTens_mul
  GroupIso.W4AltDom.permTens_one GroupIso.W4AltDom.inAug_permTens GroupIso.W4AltDom.inAug_add
  GroupIso.W4AltDom.inAug_smul GroupIso.W4AltDom.inAug_zero GroupIso.W4AltDom.inAug_sub
  GroupIso.W4AltDom.isConstT_sub GroupIso.W4AltDom.eq_zero_of_const GroupIso.W4AltDom.lastL
  GroupIso.W4AltDom.inAug_decomp GroupIso.W4AltDom.Pres GroupIso.W4AltDom.KerConst
  GroupIso.W4AltDom.eq_zero_of_eps_tp GroupIso.W4AltDom.exists_ne3 GroupIso.W4AltDom.tp_eq_of_eps
  GroupIso.W4AltDom.pres_eq GroupIso.W4AltDom.pres_mul GroupIso.W4AltDom.pres_one
  GroupIso.W4AltDom.presSub GroupIso.W4AltDom.isUnit_injective GroupIso.W4AltDom.pres_unique'
  GroupIso.W4AltDom.psiH GroupIso.W4AltDom.muH GroupIso.W4AltDom.muH_isUnit
  GroupIso.W4AltDom.pres_psiH GroupIso.W4AltDom.psiH_eq GroupIso.W4AltDom.psiHom
  GroupIso.W4AltDom.muHom GroupIso.W4AltDom.psiHom_apply GroupIso.W4AltDom.muHom_apply
  GroupIso.W4AltDom.isUnit_of_pres

-- The meaning of the tests, and their soundness (`app:matrix-alternating-realization`).
#assert_proved GroupIso.W4AltDom.zsub_cast GroupIso.W4AltDom.entry_dec
  GroupIso.W4AltDom.decVec_map_range GroupIso.W4AltDom.vecEq_dec GroupIso.W4AltDom.fpe_val
  GroupIso.W4AltDom.tensLin_apply' GroupIso.W4AltDom.tensLin_tp GroupIso.W4AltDom.tensLin_tp_ed
  GroupIso.W4AltDom.entry_fpe GroupIso.W4AltDom.entry_fpe_last GroupIso.W4AltDom.kCol_dec
  GroupIso.W4AltDom.mulVec_single_apply' GroupIso.W4AltDom.colOf_velt GroupIso.W4AltDom.rhsVec_dec
  GroupIso.W4AltDom.permRep_of_isPerm GroupIso.W4AltDom.chkEq_spec GroupIso.W4AltDom.pres_of_chkEq
  GroupIso.W4AltDom.coordT GroupIso.W4AltDom.tensOf GroupIso.W4AltDom.inAug_tensOf
  GroupIso.W4AltDom.tensOf_coordT GroupIso.W4AltDom.kMat_dec GroupIso.W4AltDom.tensLin_tensOf
  GroupIso.W4AltDom.cpatSub GroupIso.W4AltDom.mem_cpatSub_of_constPat
  GroupIso.W4AltDom.const_of_cpat GroupIso.W4AltDom.kerConst_mp GroupIso.W4AltDom.kerConst_mpr
  GroupIso.W4AltDom.kerConst_of_tests GroupIso.W4AltDom.onto_of_rank GroupIso.W4AltDom.presSub1
  GroupIso.W4AltDom.presSub1_le GroupIso.W4AltDom.exists_idx_of_gen GroupIso.W4AltDom.matLin_eq
  GroupIso.W4AltDom.sound_core GroupIso.W4AltDom.piMu_spec GroupIso.W4AltDom.sound

-- Ingredients of the completeness of the tests (`app:matrix-alternating-realization`): coordinate differences,
-- orbits, stars and letter permutations of the genuine candidate, and the Hom-space argument.
#assert_proved GroupIso.W4AltDom.alt_three GroupIso.W4AltDom.alt_two
  GroupIso.W4AltDom.one_eq_neg_one_iff GroupIso.W4AltDom.one_ne_zero' GroupIso.W4AltDom.ed_self
  GroupIso.W4AltDom.ed_right GroupIso.W4AltDom.ed_other GroupIso.W4AltDom.mem_of_ed_ne_zero
  GroupIso.W4AltDom.neg_one_ne_zero' GroupIso.W4AltDom.ed_eq_iff GroupIso.W4AltDom.GenPres
  GroupIso.W4AltDom.GenPres.kerConst GroupIso.W4AltDom.GenPres.surj GroupIso.W4AltDom.GenPres.eqv
  GroupIso.W4AltDom.root GroupIso.W4AltDom.root_smul GroupIso.W4AltDom.root_eq_iff
  GroupIso.W4AltDom.exists_ne5 GroupIso.W4AltDom.ed_sum_eq GroupIso.W4AltDom.root_eq_add_iff
  GroupIso.W4AltDom.permTens_const GroupIso.W4AltDom.isConstT_add GroupIso.W4AltDom.isConstT_smul
  GroupIso.W4AltDom.kap GroupIso.W4AltDom.kap_mul GroupIso.W4AltDom.kap_pow
  GroupIso.W4AltDom.kap_eq_zero_of_pow GroupIso.W4AltDom.dt_sq GroupIso.W4AltDom.dt_vals
  GroupIso.W4AltDom.dt_vals2 GroupIso.W4AltDom.dt_fix GroupIso.W4AltDom.cyc_vals
  GroupIso.W4AltDom.cyc_cube GroupIso.W4AltDom.mem_alt_swap_mul_swap GroupIso.W4AltDom.ed_swap
  GroupIso.W4AltDom.vec_decomp GroupIso.W4AltDom.tp_sum_left GroupIso.W4AltDom.tp_smul_left
  GroupIso.W4AltDom.iota_symm_apply GroupIso.W4AltDom.hom_lemma GroupIso.W4AltDom.encV
  GroupIso.W4AltDom.encV_digit GroupIso.W4AltDom.decVec_encV GroupIso.W4AltDom.digit_eq_of_dec
  GroupIso.W4AltDom.encV_dec GroupIso.W4AltDom.encV_injective GroupIso.W4AltDom.length_encV
  GroupIso.W4AltDom.mulVecF_encV GroupIso.W4AltDom.vadd_encV GroupIso.W4AltDom.decVec_append
  GroupIso.W4AltDom.digit_append GroupIso.W4AltDom.append_eq_append_iff GroupIso.W4AltDom.dlin
  GroupIso.W4AltDom.dlin_append GroupIso.W4AltDom.dlin_comp GroupIso.W4AltDom.dlin_id
  GroupIso.W4AltDom.diagHom GroupIso.W4AltDom.diagHom_apply GroupIso.W4AltDom.dmat_entry
  GroupIso.W4AltDom.matLin_dmat GroupIso.W4AltDom.dmat_ok GroupIso.W4AltDom.matGroup_dmat
  GroupIso.W4AltDom.mem_allVecs_encV GroupIso.W4AltDom.iota_symm_mem GroupIso.W4AltDom.mem_orbO
  GroupIso.W4AltDom.mem_orbG GroupIso.W4AltDom.mem_foldl_dedupStep
  GroupIso.W4AltDom.nodup_foldl_dedupStep GroupIso.W4AltDom.mem_dedupL
  GroupIso.W4AltDom.nodup_dedupL GroupIso.W4AltDom.Tst GroupIso.W4AltDom.starC_eq
  GroupIso.W4AltDom.root_mem_Tst GroupIso.W4AltDom.Tst_injective GroupIso.W4AltDom.mem_starsOf
  GroupIso.W4AltDom.imgC_Tst GroupIso.W4AltDom.length_starsOf GroupIso.W4AltDom.lamI
  GroupIso.W4AltDom.lamI_val GroupIso.W4AltDom.getD_starsOf GroupIso.W4AltDom.actSt_permRep

-- The completeness of the tests (`app:matrix-alternating-realization`): the tests pass on a presentation,
-- relabelling and change of basis of a presentation, the solutions of `phiRows` (from the Hom-space
-- argument), the pair orbits and multiplicity matrices of the generators of `P` (with
-- [Wil09, Thm 2.3], proved from vendored code), and the genuine candidate is accepted.
#assert_proved GroupIso.W4AltDom.maxp_eq GroupIso.W4AltDom.tensOf_castSucc
  GroupIso.W4AltDom.tensOf_last GroupIso.W4AltDom.coordT_tensOf GroupIso.W4AltDom.constPat_of_const
  GroupIso.W4AltDom.mem_ker_of_mem_kernel GroupIso.W4AltDom.kernel_constPat
  GroupIso.W4AltDom.rank_kMat GroupIso.W4AltDom.dim_of_kerConst GroupIso.W4AltDom.decVec_indV
  GroupIso.W4AltDom.constZero_of_kerConst GroupIso.W4AltDom.vecEq_of_dec
  GroupIso.W4AltDom.chkEq_of_pres GroupIso.W4AltDom.chkEq_of_Pres
  GroupIso.W4AltDom.isPerm_of_permRep GroupIso.W4AltDom.conjAlt GroupIso.W4AltDom.conjAlt_apply
  GroupIso.W4AltDom.isConstT_permTens_iff GroupIso.W4AltDom.genPres_relabel
  GroupIso.W4AltDom.genPres_mulZ GroupIso.W4AltDom.pres_of_gens GroupIso.W4AltDom.rowDot_map
  GroupIso.W4AltDom.mulVec_eq_zero_iff GroupIso.W4AltDom.ind_cast GroupIso.W4AltDom.div_mod_aux
  GroupIso.W4AltDom.eqRow_dot GroupIso.W4AltDom.lastRow_dot GroupIso.W4AltDom.sumRow_dot
  GroupIso.W4AltDom.tp_sub_left GroupIso.W4AltDom.ed_sub_last GroupIso.W4AltDom.tp_zero_left'
  GroupIso.W4AltDom.ed_self' GroupIso.W4AltDom.phiVec GroupIso.W4AltDom.phiVec_fpe
  GroupIso.W4AltDom.SigOK GroupIso.W4AltDom.matLin_apply' GroupIso.W4AltDom.phiVec_mem_ker
  GroupIso.W4AltDom.xMat GroupIso.W4AltDom.xMat_mulVec_ed GroupIso.W4AltDom.mem_phiRows_eq
  GroupIso.W4AltDom.mem_phiRows_last GroupIso.W4AltDom.exists_phiVec_of_ker
  GroupIso.W4AltDom.phiBasis_spec GroupIso.W4AltDom.mem_allPairs GroupIso.W4AltDom.pMem_iff
  GroupIso.W4AltDom.pHit_iff GroupIso.W4AltDom.mem_pairStep GroupIso.W4AltDom.OnGraph
  GroupIso.W4AltDom.graphSet GroupIso.W4AltDom.mem_graphSet GroupIso.W4AltDom.onGraph_step
  GroupIso.W4AltDom.mem_graphSet_step GroupIso.W4AltDom.permRep_psiOf_pairOrb
  GroupIso.W4AltDom.tp_sub_right GroupIso.W4AltDom.inAug_tp GroupIso.W4AltDom.headD_filter_fst
  GroupIso.W4AltDom.tpLeft GroupIso.W4AltDom.exists_mu GroupIso.W4AltDom.rootMat_mulVec
  GroupIso.W4AltDom.colsMatR_dec GroupIso.W4AltDom.muOf_dec GroupIso.W4AltDom.piMu_flag
  GroupIso.W4AltDom.matLin_eq' GroupIso.W4AltDom.matGroup_eq_top GroupIso.W4AltDom.genGroup_eq_alt
  GroupIso.W4AltDom.alt_transitive GroupIso.W4AltDom.trans_of_sig GroupIso.W4AltDom.exists_conj_perm
  GroupIso.W4AltDom.toLin'_inv_eq GroupIso.W4AltDom.matLin_conj GroupIso.W4AltDom.realize_accepts

-- `app:matrix-alternating-realization` is proved (its only cited axiom is `Cited.sims71_order`).
#assert_proved GroupIso.W4AltDom.realize_spec
  GroupIso.MatrixGroup.app_matrix_alternating_realization
#assert_axioms GroupIso.MatrixGroup.app_matrix_alternating_realization
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.sims71_order]

end GroupIso.Verification
