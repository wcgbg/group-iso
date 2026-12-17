import GroupIso.MatrixGroup
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.MatrixGroup`: every declaration recorded as proved in the map. -/

namespace GroupIso.Verification

-- Group-theoretic vocabulary (`Basic`): the `p`-core, quasisimple groups, section bounds.
#assert_proved GroupIso.MatrixGroup.pCore_normal GroupIso.MatrixGroup.isPGroup_pCore
  GroupIso.MatrixGroup.le_pCore GroupIso.MatrixGroup.commutator_mul_central_left
  GroupIso.MatrixGroup.commutator_mul_central_right
  GroupIso.MatrixGroup.IsQuasisimple.le_center_of_normal GroupIso.MatrixGroup.IsNonalternating.congr
  GroupIso.MatrixGroup.SectionBound.of_surj GroupIso.MatrixGroup.SectionBound.of_surjective
  GroupIso.MatrixGroup.SectionBound.quotient GroupIso.MatrixGroup.SectionBound.congr
  GroupIso.MatrixGroup.SectionBound.range GroupIso.MatrixGroup.SectionBound.subgroup
  GroupIso.MatrixGroup.SectionBound.extension GroupIso.MatrixGroup.SectionBound.prod

-- Linear vocabulary (`Linear`).
#assert_proved GroupIso.MatrixGroup.map_mul_eq GroupIso.MatrixGroup.map_one_eq
  GroupIso.MatrixGroup.map_inv_eq GroupIso.MatrixGroup.stabSub GroupIso.MatrixGroup.blockKer
  GroupIso.MatrixGroup.orthSub

-- `thm:group-1`: the graded kernel is `O_p(H)`.
#assert_proved GroupIso.MatrixGroup.gradedKerSub GroupIso.MatrixGroup.gradedKerSub_normal
  GroupIso.MatrixGroup.gradedKer_pow_eq_one GroupIso.MatrixGroup.exists_fixed_mod
  GroupIso.MatrixGroup.thm_group_1_kernel

-- `thm:group-1`: the algorithm (`Alg/`), its correctness and its polynomial time.
-- `Alg/Blocks`.
#assert_proved GroupIso.MatrixGroup.Alg.IsIndepRel GroupIso.MatrixGroup.Alg.isIndepRel_of_decomp
  GroupIso.MatrixGroup.Alg.isIndepRel_bool GroupIso.MatrixGroup.Alg.map_eq_of_invariant
  GroupIso.MatrixGroup.Alg.glin_injective GroupIso.MatrixGroup.Alg.IsClosedCls
  GroupIso.MatrixGroup.Alg.blk GroupIso.MatrixGroup.Alg.ClsHyp
  GroupIso.MatrixGroup.Alg.map_mkQ_sup_span GroupIso.MatrixGroup.Alg.inf_le_of_disjoint
  GroupIso.MatrixGroup.Alg.not_mem_of_indep GroupIso.MatrixGroup.Alg.ClsHyp.mem_blk
  GroupIso.MatrixGroup.Alg.ClsHyp.le_blk GroupIso.MatrixGroup.Alg.ClsHyp.lt_blk
  GroupIso.MatrixGroup.Alg.ClsHyp.blk_le GroupIso.MatrixGroup.Alg.ClsHyp.blk_inf_le
  GroupIso.MatrixGroup.Alg.ClsHyp.blk_inj GroupIso.MatrixGroup.Alg.ClsHyp.decomp
  GroupIso.MatrixGroup.Alg.ClsHyp.support_mem GroupIso.MatrixGroup.Alg.ClsHyp.refine
  GroupIso.MatrixGroup.Alg.ClsHyp.mem_some_blk GroupIso.MatrixGroup.Alg.ClsHyp.eq_of_mem
  GroupIso.MatrixGroup.Alg.ClsHyp.indepRel_map GroupIso.MatrixGroup.Alg.ClsHyp.permuted
  GroupIso.MatrixGroup.Alg.ClsHyp.transitive GroupIso.MatrixGroup.Alg.finrank_map_glin
  GroupIso.MatrixGroup.Alg.finrank_eq_of_transitive GroupIso.MatrixGroup.Alg.primitive_of_min
  GroupIso.MatrixGroup.Alg.irreducible_of_min
-- `Alg/Defs`.
#assert_proved GroupIso.MatrixGroup.Alg.extSub GroupIso.MatrixGroup.Alg.nextStep
  GroupIso.MatrixGroup.Alg.nextSub GroupIso.MatrixGroup.Alg.flagStep GroupIso.MatrixGroup.Alg.flagL
  GroupIso.MatrixGroup.Alg.orbStep GroupIso.MatrixGroup.Alg.orbit GroupIso.MatrixGroup.Alg.selStep
  GroupIso.MatrixGroup.Alg.selB GroupIso.MatrixGroup.Alg.coefs GroupIso.MatrixGroup.Alg.supp
  GroupIso.MatrixGroup.Alg.compStep GroupIso.MatrixGroup.Alg.comp GroupIso.MatrixGroup.Alg.reps
  GroupIso.MatrixGroup.Alg.sysOf GroupIso.MatrixGroup.Alg.crit GroupIso.MatrixGroup.Alg.seedStep
  GroupIso.MatrixGroup.Alg.cands GroupIso.MatrixGroup.Alg.bestSeed
  GroupIso.MatrixGroup.Alg.layerBlocks GroupIso.MatrixGroup.Alg.flagOutOf
  GroupIso.MatrixGroup.Alg.flagAlg
-- `Alg/FlagSpec`.
#assert_proved GroupIso.MatrixGroup.Alg.matLin_apply GroupIso.MatrixGroup.Alg.image_eq_of_subset
  GroupIso.MatrixGroup.Alg.closed_of_gens GroupIso.MatrixGroup.Alg.gen_mem
  GroupIso.MatrixGroup.Alg.invariant_iff_ginv GroupIso.MatrixGroup.Alg.ginv_bot
  GroupIso.MatrixGroup.Alg.ginv_sup GroupIso.MatrixGroup.Alg.vecSpan_append
  GroupIso.MatrixGroup.Alg.vecSpan_nil GroupIso.MatrixGroup.Alg.mem_vecSpan_of_mem
  GroupIso.MatrixGroup.Alg.vecSpan_le_iff GroupIso.MatrixGroup.Alg.IsBasisL
  GroupIso.MatrixGroup.Alg.IsBasisL.finrank_eq GroupIso.MatrixGroup.Alg.isBasisL_nil
  GroupIso.MatrixGroup.Alg.isBasisL_clean GroupIso.MatrixGroup.Alg.vecSpan_clean
  GroupIso.MatrixGroup.Alg.IsBasisL.length_le GroupIso.MatrixGroup.Alg.IsBasisL.eq_top
  GroupIso.MatrixGroup.Alg.extSub_span GroupIso.MatrixGroup.Alg.mem_extSub
  GroupIso.MatrixGroup.Alg.le_extSub GroupIso.MatrixGroup.Alg.extSub_ginv
  GroupIso.MatrixGroup.Alg.extSub_le GroupIso.MatrixGroup.Alg.NextInv
  GroupIso.MatrixGroup.Alg.nextInv_fold GroupIso.MatrixGroup.Alg.nextSub_spec
  GroupIso.MatrixGroup.Alg.nextSub_irreducible GroupIso.MatrixGroup.Alg.flag_append_of_le
  GroupIso.MatrixGroup.Alg.flag_append_last GroupIso.MatrixGroup.Alg.FlagInv
  GroupIso.MatrixGroup.Alg.flagInv_step GroupIso.MatrixGroup.Alg.flagInv_fold
  GroupIso.MatrixGroup.Alg.flagL_spec
-- `Alg/OrbitSpec`.
#assert_proved GroupIso.MatrixGroup.Alg.foldl_const_eq_iterate
  GroupIso.MatrixGroup.Alg.iterate_stable GroupIso.MatrixGroup.Alg.iterate_fixed_of_measure
  GroupIso.MatrixGroup.Alg.filter_sublist_filter_of_imp GroupIso.MatrixGroup.Alg.filter_iterate_eq
  GroupIso.MatrixGroup.Alg.filter_iterate_sublist GroupIso.MatrixGroup.Alg.filter_iterate_mono
  GroupIso.MatrixGroup.Alg.filter_iterate_subset GroupIso.MatrixGroup.Alg.filter_iterate_fixed
  GroupIso.MatrixGroup.Alg.mem_allVecs_iff GroupIso.MatrixGroup.Alg.length_allVecs
  GroupIso.MatrixGroup.Alg.dotRow_lt GroupIso.MatrixGroup.Alg.mulVecF_isDigit
  GroupIso.MatrixGroup.Alg.isDigitVec_wf GroupIso.MatrixGroup.Alg.orbP
  GroupIso.MatrixGroup.Alg.orbit_eq GroupIso.MatrixGroup.Alg.orbP_of_mem
  GroupIso.MatrixGroup.Alg.orbit_spec GroupIso.MatrixGroup.Alg.orbit_closed
  GroupIso.MatrixGroup.Alg.linIndep_append_singleton GroupIso.MatrixGroup.Alg.SelInv
  GroupIso.MatrixGroup.Alg.selInv_fold GroupIso.MatrixGroup.Alg.selB_spec
  GroupIso.MatrixGroup.Alg.decMat_colsMatR GroupIso.MatrixGroup.Alg.velt_coefs_lt
  GroupIso.MatrixGroup.Alg.coefs_spec
-- `Alg/SysSpec`.
#assert_proved GroupIso.MatrixGroup.Alg.compP GroupIso.MatrixGroup.Alg.comp_eq
  GroupIso.MatrixGroup.Alg.compP_of_mem GroupIso.MatrixGroup.Alg.comp_mem_self
  GroupIso.MatrixGroup.Alg.comp_lt GroupIso.MatrixGroup.Alg.comp_closed
  GroupIso.MatrixGroup.Alg.comp_min GroupIso.MatrixGroup.Alg.comp_eq_of_mem
  GroupIso.MatrixGroup.Alg.mem_reps GroupIso.MatrixGroup.Alg.exists_rep
  GroupIso.MatrixGroup.Alg.rep_eq_of_mem GroupIso.MatrixGroup.Alg.reps_nodup
  GroupIso.MatrixGroup.Alg.cast_ne_zero_iff GroupIso.MatrixGroup.Alg.Ωs GroupIso.MatrixGroup.Alg.Bs
  GroupIso.MatrixGroup.Alg.Ss GroupIso.MatrixGroup.Alg.sysOf_eq GroupIso.MatrixGroup.Alg.supp_lt
  GroupIso.MatrixGroup.Alg.bvec GroupIso.MatrixGroup.Alg.ωvec GroupIso.MatrixGroup.Alg.cvec
  GroupIso.MatrixGroup.Alg.clsv GroupIso.MatrixGroup.Alg.mem_supp_iff
  GroupIso.MatrixGroup.Alg.sysOf_length GroupIso.MatrixGroup.Alg.reps_getD_mem
  GroupIso.MatrixGroup.Alg.SeedHyp GroupIso.MatrixGroup.Alg.SeedHyp.orbit_mem
  GroupIso.MatrixGroup.Alg.SeedHyp.orbit_U GroupIso.MatrixGroup.Alg.SeedHyp.orbit_notL
  GroupIso.MatrixGroup.Alg.SeedHyp.span_orbit GroupIso.MatrixGroup.Alg.sys_clsHyp
-- `Alg/BlockSpec`.
#assert_proved GroupIso.MatrixGroup.Alg.sysBlk GroupIso.MatrixGroup.Alg.sysOf_getD
  GroupIso.MatrixGroup.Alg.sysBlk_eq GroupIso.MatrixGroup.Alg.sysBlk_fun
  GroupIso.MatrixGroup.Alg.SeedHyp.hΩ GroupIso.MatrixGroup.Alg.SeedHyp.hΩL
  GroupIso.MatrixGroup.Alg.SeedHyp.horb GroupIso.MatrixGroup.Alg.sysBlk_decomp
  GroupIso.MatrixGroup.Alg.sysBlk_permuted GroupIso.MatrixGroup.Alg.sysBlk_transitive
  GroupIso.MatrixGroup.Alg.sysBlk_seed GroupIso.MatrixGroup.Alg.sysBlk_two
  GroupIso.MatrixGroup.Alg.sysOf_pos GroupIso.MatrixGroup.Alg.sysBlk_finrank
  GroupIso.MatrixGroup.Alg.crit_eq GroupIso.MatrixGroup.Alg.sysOf_wf
  GroupIso.MatrixGroup.Alg.SeedInv GroupIso.MatrixGroup.Alg.crit_le
  GroupIso.MatrixGroup.Alg.seedInv_fold GroupIso.MatrixGroup.Alg.bestSeed_spec
  GroupIso.MatrixGroup.Alg.mem_cands GroupIso.MatrixGroup.Alg.layerBlocks_spec
-- `Alg/FlagCorrect`.
#assert_proved GroupIso.MatrixGroup.Alg.flag_eq_lower GroupIso.MatrixGroup.Alg.flag_eq_upper
  GroupIso.MatrixGroup.Alg.flagOutOf_getD GroupIso.MatrixGroup.Alg.flagAlg_spec
-- `Alg/PolyTime`.
#assert_proved GroupIso.MatrixGroup.Alg.memSpan_polyTime' GroupIso.MatrixGroup.Alg.solve_polyTime'
  GroupIso.MatrixGroup.Alg.colsMatR_polyTime GroupIso.MatrixGroup.Alg.colsMatR_polyTime'
  GroupIso.MatrixGroup.Alg.encPar GroupIso.MatrixGroup.Alg.extSub_polyTime
  GroupIso.MatrixGroup.Alg.extSub_polyTime' GroupIso.MatrixGroup.Alg.nextStep_polyTime
  GroupIso.MatrixGroup.Alg.cleanBound GroupIso.MatrixGroup.Alg.polyBounded_cleanBound
  GroupIso.MatrixGroup.Alg.nextStep_clean GroupIso.MatrixGroup.Alg.encNextIn
  GroupIso.MatrixGroup.Alg.nextSub_polyTime GroupIso.MatrixGroup.Alg.nextSub_clean
  GroupIso.MatrixGroup.Alg.length_nextSub_le GroupIso.MatrixGroup.Alg.nextSub_polyTime'
  GroupIso.MatrixGroup.Alg.encPar4 GroupIso.MatrixGroup.Alg.encFlagSt
  GroupIso.MatrixGroup.Alg.flagStep_polyTime GroupIso.MatrixGroup.Alg.flagL_polyTime
  GroupIso.MatrixGroup.Alg.length_encList_sublist GroupIso.MatrixGroup.Alg.orbStep_polyTime
  GroupIso.MatrixGroup.Alg.orbStep_sublist GroupIso.MatrixGroup.Alg.orbit_polyTime
  GroupIso.MatrixGroup.Alg.orbit_polyTime' GroupIso.MatrixGroup.Alg.encPar3
  GroupIso.MatrixGroup.Alg.selStep_polyTime GroupIso.MatrixGroup.Alg.selStep_sublist
  GroupIso.MatrixGroup.Alg.selB_polyTime GroupIso.MatrixGroup.Alg.coefs_polyTime
  GroupIso.MatrixGroup.Alg.selB_polyTime' GroupIso.MatrixGroup.Alg.coefs_polyTime'
  GroupIso.MatrixGroup.Alg.supp_polyTime GroupIso.MatrixGroup.Alg.encSn
  GroupIso.MatrixGroup.Alg.compStep_polyTime GroupIso.MatrixGroup.Alg.comp_polyTime
  GroupIso.MatrixGroup.Alg.supp_polyTime' GroupIso.MatrixGroup.Alg.comp_polyTime'
  GroupIso.MatrixGroup.Alg.reps_polyTime GroupIso.MatrixGroup.Alg.reps_polyTime'
  GroupIso.MatrixGroup.Alg.encPar5 GroupIso.MatrixGroup.Alg.blocksOf
  GroupIso.MatrixGroup.Alg.blockOf_polyTime GroupIso.MatrixGroup.Alg.blocksOf_polyTime
  GroupIso.MatrixGroup.Alg.sysOf_eq_blocksOf GroupIso.MatrixGroup.Alg.sysOf_polyTime
  GroupIso.MatrixGroup.Alg.sysOf_polyTime' GroupIso.MatrixGroup.Alg.crit_polyTime
  GroupIso.MatrixGroup.Alg.crit_polyTime' GroupIso.MatrixGroup.Alg.seedStep_polyTime
  GroupIso.MatrixGroup.Alg.length_enc_le_of_mem GroupIso.MatrixGroup.Alg.bestSeed_polyTime
  GroupIso.MatrixGroup.Alg.bestSeed_polyTime' GroupIso.MatrixGroup.Alg.layerBlocks_polyTime
  GroupIso.MatrixGroup.Alg.layerBlocks_polyTime' GroupIso.MatrixGroup.Alg.flagOutOf_polyTime
  GroupIso.MatrixGroup.Alg.flagAlg_polyTime
#assert_proved GroupIso.MatrixGroup.thm_group_1

-- `thm:large-component`: uniqueness of the large local component.
#assert_proved GroupIso.MatrixGroup.large_component_le GroupIso.MatrixGroup.large_component_unique

-- `thm:large-component`: the reduction (`LC/`), its glue and polynomial time.
#assert_proved GroupIso.MatrixGroup.LC.encLargeCompOut_eq GroupIso.MatrixGroup.LC.tuple_polyTime
  GroupIso.MatrixGroup.LC.base_polyTime GroupIso.MatrixGroup.LC.flag_polyTime
  GroupIso.MatrixGroup.LC.t_eq GroupIso.MatrixGroup.LC.t_polyTime
  GroupIso.MatrixGroup.LC.locOf GroupIso.MatrixGroup.LC.facOf GroupIso.MatrixGroup.LC.selTest
  GroupIso.MatrixGroup.LC.selOf GroupIso.MatrixGroup.LC.dgOf GroupIso.MatrixGroup.LC.selBlocks
  GroupIso.MatrixGroup.LC.coordsOf GroupIso.MatrixGroup.LC.pairsOf
  GroupIso.MatrixGroup.LC.linksOf GroupIso.MatrixGroup.LC.lcAlg
  GroupIso.MatrixGroup.LC.range_t_polyTime GroupIso.MatrixGroup.LC.locOf_polyTime
  GroupIso.MatrixGroup.LC.linksInst_polyTime GroupIso.MatrixGroup.LC.facOf_polyTime
  GroupIso.MatrixGroup.LC.selTest_polyTime GroupIso.MatrixGroup.LC.selOf_polyTime
  GroupIso.MatrixGroup.LC.dgOf_polyTime GroupIso.MatrixGroup.LC.selBlocks_polyTime
  GroupIso.MatrixGroup.LC.coordsOf_polyTime GroupIso.MatrixGroup.LC.pairs_polyTime
  GroupIso.MatrixGroup.LC.pairsOf_polyTime GroupIso.MatrixGroup.LC.linksOf_polyTime
  GroupIso.MatrixGroup.LC.lcAlg_polyTime
  GroupIso.MatrixGroup.LC.matGroup_le_of_subset GroupIso.MatrixGroup.LC.liftGroup_flatMap
  GroupIso.MatrixGroup.LC.liftsOK_flatMap GroupIso.MatrixGroup.LC.selectedD_eq_filter
  GroupIso.MatrixGroup.LC.selectedD_le_blockKer_iff
  GroupIso.MatrixGroup.LC.getD_locOf GroupIso.MatrixGroup.LC.getD_coordsOf
  GroupIso.MatrixGroup.LC.lcAlg_spec GroupIso.MatrixGroup.LC.bigOf
  GroupIso.MatrixGroup.LC.bigOf_polyTime GroupIso.MatrixGroup.LC.centralQuotCard_factor
-- `LC/Block`.
#assert_proved GroupIso.MatrixGroup.LC.liftL GroupIso.MatrixGroup.LC.liftL_apply
  GroupIso.MatrixGroup.LC.range_liftL GroupIso.MatrixGroup.LC.BasOK
  GroupIso.MatrixGroup.LC.BasOK.liftL_mem GroupIso.MatrixGroup.LC.BasOK.mem
  GroupIso.MatrixGroup.LC.BasOK.exists_coord GroupIso.MatrixGroup.LC.BasOK.coord_unique
  GroupIso.MatrixGroup.LC.basOK_of_card GroupIso.MatrixGroup.LC.indMap
  GroupIso.MatrixGroup.LC.indMap_spec GroupIso.MatrixGroup.LC.indMap_eq
  GroupIso.MatrixGroup.LC.indMap_ext GroupIso.MatrixGroup.LC.indMap_id
  GroupIso.MatrixGroup.LC.indMap_comp GroupIso.MatrixGroup.LC.blockEnd
  GroupIso.MatrixGroup.LC.blockHom GroupIso.MatrixGroup.LC.blockHom_spec
  GroupIso.MatrixGroup.LC.blockHom_eq_of GroupIso.MatrixGroup.LC.blockHom_eq_one_iff
  GroupIso.MatrixGroup.LC.stab_mapsU GroupIso.MatrixGroup.LC.stab_mapsL
  GroupIso.MatrixGroup.LC.stabHom GroupIso.MatrixGroup.LC.stabHom_spec
  GroupIso.MatrixGroup.LC.stabHom_eq_of GroupIso.MatrixGroup.LC.stabHom_ker
  GroupIso.MatrixGroup.LC.card_stabHom_range GroupIso.MatrixGroup.LC.stabHom_range_eq
  GroupIso.MatrixGroup.LC.upSub GroupIso.MatrixGroup.LC.upSub_bot GroupIso.MatrixGroup.LC.upSub_top
  GroupIso.MatrixGroup.LC.upSub_mono GroupIso.MatrixGroup.LC.comap_upSub
  GroupIso.MatrixGroup.LC.upSub_le_iff GroupIso.MatrixGroup.LC.upSub_inj
  GroupIso.MatrixGroup.LC.upSub_inf GroupIso.MatrixGroup.LC.sup_iSup_sup
  GroupIso.MatrixGroup.LC.upSub_iSup GroupIso.MatrixGroup.LC.eq_upSub
  GroupIso.MatrixGroup.LC.upSub_map_le GroupIso.MatrixGroup.LC.upSub_map
  GroupIso.MatrixGroup.LC.blockHom_primitive
-- `LC/LocalSteps, LocalAlg`.
#assert_proved GroupIso.MatrixGroup.LC.compEntry GroupIso.MatrixGroup.LC.locOrd
  GroupIso.MatrixGroup.LC.compEntry_polyTime GroupIso.MatrixGroup.LC.locOrd_polyTime
  GroupIso.MatrixGroup.LC.card_center_quot_eq_of_surj
  GroupIso.MatrixGroup.LC.centralQuotCard_eq_of_sup GroupIso.MatrixGroup.LC.locOrd_spec
#assert_proved GroupIso.MatrixGroup.LC.basOf GroupIso.MatrixGroup.LC.BlockSpec
  GroupIso.MatrixGroup.LC.basMat GroupIso.MatrixGroup.LC.liftVecF GroupIso.MatrixGroup.LC.blockInst
  GroupIso.MatrixGroup.LC.quotGrp GroupIso.MatrixGroup.LC.bigTest GroupIso.MatrixGroup.LC.compOf
  GroupIso.MatrixGroup.LC.coordsOfHom GroupIso.MatrixGroup.LC.locStep
  GroupIso.MatrixGroup.LC.p_polyTime GroupIso.MatrixGroup.LC.d_polyTime
  GroupIso.MatrixGroup.LC.budget_polyTime GroupIso.MatrixGroup.LC.matGrpInst_polyTime
  GroupIso.MatrixGroup.LC.blockInst_polyTime GroupIso.MatrixGroup.LC.permGrp_polyTime
  GroupIso.MatrixGroup.LC.quotGrp_polyTime GroupIso.MatrixGroup.LC.bigTest_polyTime
  GroupIso.MatrixGroup.LC.compOf_polyTime GroupIso.MatrixGroup.LC.basMat_polyTime
  GroupIso.MatrixGroup.LC.liftVecF_polyTime GroupIso.MatrixGroup.LC.coordsOfHom_polyTime
  GroupIso.MatrixGroup.LC.homogInst_polyTime GroupIso.MatrixGroup.LC.locStep_polyTime
-- `LC/Standard`.
#assert_proved GroupIso.MatrixGroup.LC.isQuasisimple_of_mulEquiv
  GroupIso.MatrixGroup.LC.card_center_quot_of_mulEquiv
  GroupIso.MatrixGroup.LC.subnormal_eq_top_or_le_center
  GroupIso.MatrixGroup.LC.eq_top_of_subnormal_quasisimple
  GroupIso.MatrixGroup.LC.isClassicalNatural_transport
  GroupIso.MatrixGroup.LC.isFullyDeletedModule_transport
  GroupIso.MatrixGroup.LC.isStandardModule_transport GroupIso.MatrixGroup.LC.quotGrp_spec
-- `LC/LocalCoords, LocalPre, LocalConst`.
#assert_proved GroupIso.MatrixGroup.LC.vecSpan_eq_span_range
  GroupIso.MatrixGroup.LC.basOK_of_blockSpec GroupIso.MatrixGroup.LC.flag_L_map'
  GroupIso.MatrixGroup.LC.flag_LU GroupIso.MatrixGroup.LC.blockGroup_eq
  GroupIso.MatrixGroup.LC.blockGroup_card GroupIso.MatrixGroup.LC.blockGroup_primitive
  GroupIso.MatrixGroup.LC.velt_cast GroupIso.MatrixGroup.LC.decVec_liftVecF
  GroupIso.MatrixGroup.LC.liftVecF_wf GroupIso.MatrixGroup.LC.coordM_coordsOfHom
  GroupIso.MatrixGroup.LC.coordN_coordsOfHom GroupIso.MatrixGroup.LC.coordVec_coordsOfHom
  GroupIso.MatrixGroup.LC.coordsOK_of_homog GroupIso.MatrixGroup.LC.spre
  GroupIso.MatrixGroup.LC.spre_le GroupIso.MatrixGroup.LC.mem_spre
  GroupIso.MatrixGroup.LC.spre_subgroupOf GroupIso.MatrixGroup.LC.K_le_spre
  GroupIso.MatrixGroup.LC.spre_normal GroupIso.MatrixGroup.LC.spre_relIndex
  GroupIso.MatrixGroup.LC.spreHom GroupIso.MatrixGroup.LC.spreHom_surjective
  GroupIso.MatrixGroup.LC.spreHom_ker GroupIso.MatrixGroup.LC.spreEquiv
  GroupIso.MatrixGroup.LC.spreEquiv_mk GroupIso.MatrixGroup.LC.spre_kernel_normal
  GroupIso.MatrixGroup.LC.spre_quasisimpleMod GroupIso.MatrixGroup.LC.spre_eq_of_lifts
  GroupIso.MatrixGroup.LC.StdConstituentAt GroupIso.MatrixGroup.LC.constituentIs_iff
  GroupIso.MatrixGroup.LC.stdConstituent_of_homog
-- `LC/Local`.
#assert_proved GroupIso.MatrixGroup.LC.JZPStatement GroupIso.MatrixGroup.LC.comp_eq_of_big
  GroupIso.MatrixGroup.LC.locStep_spec
#assert_proved GroupIso.MatrixGroup.LC.natGroup
-- `thm:large-component` is fully proved (P5 waves 2 and 3; cited: `jzp11_largePrimitive`,
-- `gmp17_simpleSection_bound`, `kl90_compositionSeries`, `kl90_centralizer`,
-- `steinberg60_iso_semilinear`, `sims71_*`).
#assert_proved GroupIso.MatrixGroup.LC.local_component GroupIso.MatrixGroup.thm_large_component

-- `LC/Link*`: the diagonal links of item 4 (`thm:large-component`), proved with the cited
-- `Cited.steinberg60_iso_semilinear` (`classical_centralizer_scalar` is proved in `LC/Cent*.lean`;
-- see `W2Cent.lean`).
#assert_proved GroupIso.MatrixGroup.LC.diagonal_link GroupIso.MatrixGroup.LCLink.linkAlg_spec
  GroupIso.MatrixGroup.LCLink.link_exists
-- `LC/LinkCoords`.
#assert_proved GroupIso.MatrixGroup.LCLink.allCoord GroupIso.MatrixGroup.LCLink.allCoord_basOK
  GroupIso.MatrixGroup.LCLink.copy0_indep GroupIso.MatrixGroup.LCLink.coordRep_unique
  GroupIso.MatrixGroup.LCLink.coordRep_eq GroupIso.MatrixGroup.LCLink.coordRep_eq_one_iff
  GroupIso.MatrixGroup.LCLink.mat_eq_of_mulVec_surj GroupIso.MatrixGroup.LCLink.natRep
  GroupIso.MatrixGroup.LCLink.natRep_spec GroupIso.MatrixGroup.LCLink.natRep_mem
  GroupIso.MatrixGroup.LCLink.natRep_eq GroupIso.MatrixGroup.LCLink.natRep_range
  GroupIso.MatrixGroup.LCLink.natRep_eq_one_iff
-- `LC/LinkCore` (`link_core` uses the cited `steinberg60_iso_semilinear`).
#assert_proved GroupIso.MatrixGroup.LCLink.invT GroupIso.MatrixGroup.LCLink.twistHom
  GroupIso.MatrixGroup.LCLink.twistHom_val GroupIso.MatrixGroup.LCLink.isClassicalMatrixGroup_mono
  GroupIso.MatrixGroup.LCLink.exists_inv_of_bijective
  GroupIso.MatrixGroup.LCLink.smul_cancel_of_injective GroupIso.MatrixGroup.LCLink.link_core
-- `LC/LinkBlock`.
#assert_proved GroupIso.MatrixGroup.LCLink.localS_eq_of_getD GroupIso.MatrixGroup.LCLink.IsNatRep
  GroupIso.MatrixGroup.LCLink.IsNatRep.spec GroupIso.MatrixGroup.LCLink.IsNatRep.eq
  GroupIso.MatrixGroup.LCLink.exists_natRep GroupIso.MatrixGroup.LCLink.Intertwines
  GroupIso.MatrixGroup.LCLink.intertwines_of_gens GroupIso.MatrixGroup.LCLink.linkSpec_of
-- `LC/LinkAlg`.
#assert_proved GroupIso.MatrixGroup.LCLink.lSpan GroupIso.MatrixGroup.LCLink.blockCol
  GroupIso.MatrixGroup.LCLink.blockMat GroupIso.MatrixGroup.LCLink.xiMul
  GroupIso.MatrixGroup.LCLink.transposeL GroupIso.MatrixGroup.LCLink.natMat
  GroupIso.MatrixGroup.LCLink.blkOf GroupIso.MatrixGroup.LCLink.natsOf
  GroupIso.MatrixGroup.LCLink.cands GroupIso.MatrixGroup.LCLink.sigmaE
  GroupIso.MatrixGroup.LCLink.sigmaM GroupIso.MatrixGroup.LCLink.subE
  GroupIso.MatrixGroup.LCLink.sysCoef GroupIso.MatrixGroup.LCLink.sysL
  GroupIso.MatrixGroup.LCLink.vecToMat GroupIso.MatrixGroup.LCLink.tryLink
  GroupIso.MatrixGroup.LCLink.linkCands GroupIso.MatrixGroup.LCLink.isZeroE
  GroupIso.MatrixGroup.LCLink.accept GroupIso.MatrixGroup.LCLink.linkSearch
  GroupIso.MatrixGroup.LCLink.linkAlg
-- `LC/LinkDec`.
#assert_proved GroupIso.MatrixGroup.LCLink.vecSpan_lSpan GroupIso.MatrixGroup.LCLink.vecSpan_append
  GroupIso.MatrixGroup.LCLink.blockMat_spec GroupIso.MatrixGroup.LCLink.dec_of_length_le_one
  GroupIso.MatrixGroup.LCLink.decMat_xiMul GroupIso.MatrixGroup.LCLink.decMat_transposeL
  GroupIso.MatrixGroup.LCLink.natMat_spec GroupIso.MatrixGroup.LCLink.toPoly_cons
  GroupIso.MatrixGroup.LCLink.toPoly_nil GroupIso.MatrixGroup.LCLink.dec_single
  GroupIso.MatrixGroup.LCLink.dec_sigmaE GroupIso.MatrixGroup.LCLink.dec_eq_eval₂
  GroupIso.MatrixGroup.LCLink.lift_dec GroupIso.MatrixGroup.LCLink.decMat_sigmaM
  GroupIso.MatrixGroup.LCLink.dec_subE GroupIso.MatrixGroup.LCLink.decMat_vecToMat
  GroupIso.MatrixGroup.LCLink.sysL_mulVec GroupIso.MatrixGroup.LCLink.sysL_eq_zero_iff
  GroupIso.MatrixGroup.LCLink.sysL_eq_zero_iff' GroupIso.MatrixGroup.LCLink.dec_eq_zero_of_isZeroE
  GroupIso.MatrixGroup.LCLink.isZeroE_rd GroupIso.MatrixGroup.LCLink.encK
  GroupIso.MatrixGroup.LCLink.dec_encK GroupIso.MatrixGroup.LCLink.mem_cands
-- `LC/LinkPolyTime`.
#assert_proved GroupIso.MatrixGroup.LCLink.fqKernel_polyTime'
  GroupIso.MatrixGroup.LCLink.fqRank_polyTime' GroupIso.MatrixGroup.LCLink.blockIdx_polyTime
  GroupIso.MatrixGroup.LCLink.lSpan_polyTime GroupIso.MatrixGroup.LCLink.blockCol_polyTime
  GroupIso.MatrixGroup.LCLink.blockMat_polyTime GroupIso.MatrixGroup.LCLink.xiMul_polyTime
  GroupIso.MatrixGroup.LCLink.transposeL_polyTime GroupIso.MatrixGroup.LCLink.natMat_polyTime
  GroupIso.MatrixGroup.LCLink.natsOf_polyTime GroupIso.MatrixGroup.LCLink.cands_polyTime
  GroupIso.MatrixGroup.LCLink.sigmaStepP GroupIso.MatrixGroup.LCLink.sigmaStepP_polyTime
  GroupIso.MatrixGroup.LCLink.sigmaE_polyTime GroupIso.MatrixGroup.LCLink.sigmaM_polyTime
  GroupIso.MatrixGroup.LCLink.sysCoef_polyTime GroupIso.MatrixGroup.LCLink.sysL_polyTime
  GroupIso.MatrixGroup.LCLink.vecToMat_polyTime GroupIso.MatrixGroup.LCLink.tryLink_polyTime
  GroupIso.MatrixGroup.LCLink.linkCands_polyTime GroupIso.MatrixGroup.LCLink.accept_polyTime
  GroupIso.MatrixGroup.LCLink.linkSearch_polyTime GroupIso.MatrixGroup.LCLink.blkOf_polyTime
  GroupIso.MatrixGroup.LCLink.linkAlg_polyTime
-- `LC/LinkMain`.
#assert_proved GroupIso.MatrixGroup.LCLink.blkOf_eq GroupIso.MatrixGroup.LCLink.blockMat_entry_len
  GroupIso.MatrixGroup.LCLink.natsOf_spec GroupIso.MatrixGroup.LCLink.headD_kernel_mem
  GroupIso.MatrixGroup.LCLink.headD_kernel_ne_zero
  GroupIso.MatrixGroup.LCLink.mul_transpose_inv_transpose
  GroupIso.MatrixGroup.LCLink.inv_transpose_mul_transpose GroupIso.MatrixGroup.LCLink.isUnit_det_map
  GroupIso.MatrixGroup.LCLink.sys_zero_iff GroupIso.MatrixGroup.LCLink.natCard_K
  GroupIso.MatrixGroup.LCLink.finite_K GroupIso.MatrixGroup.LCLink.eq_of_bijective_mulVec
  GroupIso.MatrixGroup.LCLink.rank_eq_of_bijective GroupIso.MatrixGroup.LCLink.bijective_of_rank

-- `app:matrix-homogeneous`: semisimplicity (proved inline in the paper, `app:matrix-homogeneous`),
-- homogeneity and the bound on the centre.
#assert_proved GroupIso.MatrixGroup.isSemisimpleRestr_of_normalizes
  GroupIso.MatrixGroup.transOrderIso GroupIso.MatrixGroup.app_matrix_homogeneous_semisimple
  GroupIso.MatrixGroup.isSemisimpleModule_genAlg GroupIso.MatrixGroup.conj_mem_genAlg
  GroupIso.MatrixGroup.transSub_fullyInvariant GroupIso.MatrixGroup.transFI
  GroupIso.MatrixGroup.isAtom_fullyInvariant_iff GroupIso.MatrixGroup.exists_simpleSub_le
  GroupIso.MatrixGroup.app_matrix_homogeneous_homogeneous
  GroupIso.MatrixGroup.app_matrix_homogeneous_center

-- `app:matrix-homogeneous`: the construction (`Alg/Homog*`), its correctness and polynomial time.
-- `Alg/HomogDefs`.
#assert_proved GroupIso.MatrixGroup.Alg.matOn GroupIso.MatrixGroup.Alg.interRow
  GroupIso.MatrixGroup.Alg.interRows GroupIso.MatrixGroup.Alg.interBasis
  GroupIso.MatrixGroup.Alg.vecToMatR GroupIso.MatrixGroup.Alg.colOfR
  GroupIso.MatrixGroup.Alg.selHStep GroupIso.MatrixGroup.Alg.selH GroupIso.MatrixGroup.Alg.homX
  GroupIso.MatrixGroup.Alg.homRho GroupIso.MatrixGroup.Alg.homK GroupIso.MatrixGroup.Alg.homH
  GroupIso.MatrixGroup.Alg.homogOf GroupIso.MatrixGroup.Alg.homogAlg
-- `Alg/HomogLists`.
#assert_proved GroupIso.MatrixGroup.Alg.unvecR GroupIso.MatrixGroup.Alg.vecR
  GroupIso.MatrixGroup.Alg.unvecR_vecR GroupIso.MatrixGroup.Alg.vecR_unvecR
  GroupIso.MatrixGroup.Alg.unvecRLin GroupIso.MatrixGroup.Alg.fpeR_div
  GroupIso.MatrixGroup.Alg.fpeR_mod GroupIso.MatrixGroup.Alg.sum_fpeR
  GroupIso.MatrixGroup.Alg.vecToMatR_dec GroupIso.MatrixGroup.Alg.cast_subModR
  GroupIso.MatrixGroup.Alg.interRow_dot GroupIso.MatrixGroup.Alg.mem_interRows_iff
  GroupIso.MatrixGroup.Alg.mem_interBasis_span GroupIso.MatrixGroup.Alg.span_interBasis_mats
  GroupIso.MatrixGroup.Alg.colOfR_dec GroupIso.MatrixGroup.Alg.basisMap_eq
  GroupIso.MatrixGroup.Alg.basisMap_injective GroupIso.MatrixGroup.Alg.range_basisMap
  GroupIso.MatrixGroup.Alg.matOn_spec
-- `Alg/HomogCorrect`.
#assert_proved GroupIso.MatrixGroup.Alg.finite_glin GroupIso.MatrixGroup.Alg.gen_matOn
  GroupIso.MatrixGroup.Alg.gens_equivariant GroupIso.MatrixGroup.Alg.matOn_of_equivariant
  GroupIso.MatrixGroup.Alg.homK_span
-- `Alg/HomogIso`.
#assert_proved GroupIso.MatrixGroup.Alg.homX_spec GroupIso.MatrixGroup.Alg.faithful_of_homog
  GroupIso.MatrixGroup.Alg.mem_zip_map GroupIso.MatrixGroup.Alg.mem_zip_map_eq
  GroupIso.MatrixGroup.Alg.βL GroupIso.MatrixGroup.Alg.βL_apply GroupIso.MatrixGroup.Alg.SelHInv
  GroupIso.MatrixGroup.Alg.homH_equivariant GroupIso.MatrixGroup.Alg.exists_coord
  GroupIso.MatrixGroup.Alg.vecSpan_cols GroupIso.MatrixGroup.Alg.range_homH_invariant
  GroupIso.MatrixGroup.Alg.comap_homH_eq_bot GroupIso.MatrixGroup.Alg.selHInv_step
  GroupIso.MatrixGroup.Alg.selHInv_fold GroupIso.MatrixGroup.Alg.selH_top
  GroupIso.MatrixGroup.Alg.selH_spec
-- `Alg/HomogSpecProof`.
#assert_proved GroupIso.MatrixGroup.Alg.matGroup_le_of_liftsOK
  GroupIso.MatrixGroup.Alg.homogAlg_spec
-- `Alg/HomogPolyTime`.
#assert_proved GroupIso.MatrixGroup.Alg.colsToMat_polyTime' GroupIso.MatrixGroup.Alg.encPdb
  GroupIso.MatrixGroup.Alg.matOnCol_polyTime GroupIso.MatrixGroup.Alg.matOn_polyTime
  GroupIso.MatrixGroup.Alg.homRho_polyTime GroupIso.MatrixGroup.Alg.interRow_polyTime
  GroupIso.MatrixGroup.Alg.interRow_polyTime' GroupIso.MatrixGroup.Alg.encIR
  GroupIso.MatrixGroup.Alg.interRows_polyTime GroupIso.MatrixGroup.Alg.interBasis_polyTime
  GroupIso.MatrixGroup.Alg.vecToMatR_polyTime GroupIso.MatrixGroup.Alg.homRho_polyTime'
  GroupIso.MatrixGroup.Alg.interBasis_polyTime' GroupIso.MatrixGroup.Alg.vecToMatR_polyTime'
  GroupIso.MatrixGroup.Alg.homK_polyTime GroupIso.MatrixGroup.Alg.homH_polyTime
  GroupIso.MatrixGroup.Alg.length_encList_append GroupIso.MatrixGroup.Alg.length_encList_singleton
  GroupIso.MatrixGroup.Alg.headD_le_length_enc GroupIso.MatrixGroup.Alg.length_enc_getD_le
  GroupIso.MatrixGroup.Alg.velt_le_enc GroupIso.MatrixGroup.Alg.length_enc_colOfR
  GroupIso.MatrixGroup.Alg.colOfR_polyTime GroupIso.MatrixGroup.Alg.colOfR_polyTime'
  GroupIso.MatrixGroup.Alg.selHStep_polyTime GroupIso.MatrixGroup.Alg.selH_polyTime
  GroupIso.MatrixGroup.Alg.homK_polyTime' GroupIso.MatrixGroup.Alg.homH_polyTime'
  GroupIso.MatrixGroup.Alg.selH_polyTime' GroupIso.MatrixGroup.Alg.homogOf_polyTime
  GroupIso.MatrixGroup.Alg.homogAlg_polyTime
#assert_proved GroupIso.MatrixGroup.app_matrix_homogeneous

-- `app:matrix-layer`: the glue of the reduction (`Alg/LayerMain`).
#assert_proved GroupIso.MatrixGroup.liftsOK_mono GroupIso.MatrixGroup.subInst
  GroupIso.MatrixGroup.subInst_polyTime

-- `thm:alternating-dominant-actions`, `app:matrix-alternating-realization`.
#assert_proved GroupIso.MatrixGroup.app_matrix_alternating_realization_dim
  GroupIso.MatrixGroup.app_matrix_alternating_realization_perm
  GroupIso.MatrixGroup.thm_alternating_dominant_actions_sections
  GroupIso.MatrixGroup.sectionBound_of_card_le GroupIso.MatrixGroup.perm_simpleSection_lt
  GroupIso.MatrixGroup.sectionBound_perm

-- `lem:multiplicity-bound`.
#assert_proved GroupIso.MatrixGroup.lem_multiplicity_bound_arith
  GroupIso.MatrixGroup.lem_multiplicity_bound_perfect_aut
  GroupIso.MatrixGroup.division_generators GroupIso.MatrixGroup.intMaps_bijective
  GroupIso.MatrixGroup.schur_generators GroupIso.MatrixGroup.type_generators
  GroupIso.MatrixGroup.lem_multiplicity_bound GroupIso.MatrixGroup.type_image_card_le
  GroupIso.MatrixGroup.classical_image GroupIso.MatrixGroup.commutator_le_ker_of_comm
  GroupIso.MatrixGroup.division_basis GroupIso.MatrixGroup.schur_basis
  GroupIso.MatrixGroup.type_basis GroupIso.MatrixGroup.decomp_dim_le
  GroupIso.MatrixGroup.selected_types GroupIso.MatrixGroup.lem_multiplicity_bound_index

-- Central products and subdirect products (`CentralProduct`): `lem:multiplicity-bound`
-- (the outer-automorphism count) and `app:matrix-links` (proved steps).
#assert_proved GroupIso.MatrixGroup.centralModSub GroupIso.MatrixGroup.centralMod_iff
  GroupIso.MatrixGroup.centralMod_of_mem GroupIso.MatrixGroup.normalizes_of_subgroupOf
  GroupIso.MatrixGroup.center_eq_top_of_sup GroupIso.MatrixGroup.IsQuasisimple.commutator_self
  GroupIso.MatrixGroup.IsQuasisimple.exists_ne_comm GroupIso.MatrixGroup.IsQuasisimple.eq_or_commute
  GroupIso.MatrixGroup.factor_normalized GroupIso.MatrixGroup.exists_factor_le
  GroupIso.MatrixGroup.factor_eq_of_le GroupIso.MatrixGroup.map_conj_map_conj_inv
  GroupIso.MatrixGroup.factor_le_conj GroupIso.MatrixGroup.factor_conj_eq
  GroupIso.MatrixGroup.relIndex_le_of_fiber GroupIso.MatrixGroup.index_pi_dep
  GroupIso.MatrixGroup.conjAut GroupIso.MatrixGroup.map_center_mulAut
  GroupIso.MatrixGroup.autQuotCenter GroupIso.MatrixGroup.map_conj_mul
  GroupIso.MatrixGroup.mem_normalizer_of_map_conj GroupIso.MatrixGroup.noncommPiCoprod_split
  GroupIso.MatrixGroup.normaliser_index_le GroupIso.MatrixGroup.outCard_congr
  GroupIso.MatrixGroup.links_dichotomy GroupIso.MatrixGroup.links_diagonal
  GroupIso.MatrixGroup.blockIdx_getD GroupIso.MatrixGroup.map_eq_of_le_glin
  GroupIso.MatrixGroup.flag_L_map GroupIso.MatrixGroup.flag_U_le GroupIso.MatrixGroup.blockKer_conj
  GroupIso.MatrixGroup.localS_blockKer GroupIso.MatrixGroup.flag_opc_le_blockKer
  GroupIso.MatrixGroup.exists_liftsOK

-- `lem:joint-separation`.
#assert_proved GroupIso.MatrixGroup.lem_joint_separation
  GroupIso.MatrixGroup.lem_joint_separation_preimage

end GroupIso.Verification
