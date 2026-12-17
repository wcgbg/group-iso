import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.MTC`: every declaration recorded as proved in the map. -/

namespace GroupIso.Verification

-- `def:matrix-tuple-eq`, `def:quadratic-form-isometry` (`def:matrix-tuple-eq`, `def:quadratic-form-tuple-isometry`).
#assert_proved GroupIso.MTC.MatTupleCongruent.refl GroupIso.MTC.MatTupleCongruent.symm
  GroupIso.MTC.MatTupleCongruent.trans GroupIso.MTC.matTupleCongruent_equivalence
  GroupIso.MTC.MatTupleCongruent.map
  GroupIso.MTC.polyComp_one GroupIso.MTC.polyComp_polyComp GroupIso.MTC.map_polyComp
  GroupIso.MTC.QFTupleIsometric.refl GroupIso.MTC.QFTupleIsometric.symm
  GroupIso.MTC.QFTupleIsometric.trans GroupIso.MTC.QFTupleIsometric.map
  GroupIso.MTC.decQF_isQuadraticForm

-- The reduction to `*`-algebras (main.tex `linear:framework-reduction`).
#assert_proved GroupIso.MTC.estar_mem_FAlg GroupIso.MTC.augEquiv_of_congruent
  GroupIso.MTC.congruent_iff_mem_FAlg GroupIso.MTC.starMul_mem_FAlg

-- `struct:corner-isomorphism` (`prelim:algebra-structures`).
#assert_proved GroupIso.struct_corner_isomorphism GroupIso.IsCornerIso.map
  GroupIso.IsCornerIso.of_surjective GroupIso.isCornerIso_pi_iff GroupIso.isCornerIso_end
  GroupIso.isCornerIso_matrix_iff

-- `lem:lifting-to-affine-transport` and the lifting criterion (`subsec:lifting`).
#assert_proved GroupIso.MTC.lem_lifting_to_affine_transport
  GroupIso.MTC.Layer.obs_eq_zero_iff GroupIso.MTC.Layer.obs_mul GroupIso.MTC.Layer.c_cocycle
  GroupIso.MTC.Layer.Im_le_Ker GroupIso.MTC.Layer.cand_iff_mem_coset

-- `lem:obstruction-space-structure` (proof of `lem:obstruction-space-structure`) and its flag part
-- (`lem:obstruction-space-structure`).
#assert_proved GroupIso.MTC.lem_obstruction_space_structure
  GroupIso.MTC.lem_obstruction_space_structure_flag GroupIso.MTC.flag_of_isInternal
  GroupIso.MTC.Layer.PhiHom GroupIso.MTC.Layer.L_eq_Phi GroupIso.MTC.Layer.Phi_algebraMap
  GroupIso.MTC.phi_rad_eq_zero GroupIso.MTC.mem_radF_of_mem_jacobson
  GroupIso.MTC.isSemisimpleRing_phiAlg GroupIso.MTC.eAct_injective GroupIso.MTC.card_simple_le
  GroupIso.MTC.finrank_simple_le GroupIso.MTC.exists_isInternal_phi

-- `lem:obstruction-space-structure` is not vacuous: the radical layers exist (`subsec:lifting`).
#assert_proved GroupIso.MTC.exists_radLayer GroupIso.MTC.star_mem_jacobson
  GroupIso.MTC.isUnit_one_add_mul_of_mem_jacobson GroupIso.MTC.estar_mem_radF_pow

-- `prop:affine-transporter-flag`.
#assert_proved GroupIso.MTC.prop_affine_transporter_flag GroupIso.MTC.ATInst.Qj_eq_QL
  GroupIso.MTC.ATInst.algT_specFq

open GroupIso.MTC.Alg in
-- `prop:affine-transporter-flag` (proof of `subsec:lifting`): the algorithm of `MTC/Alg/`,
-- from `sims71_transporter` and `sims71_succinctGens`.
#assert_proved sum_fin_succ_split affMat_mul affMat_mulVec_ext affMat_one_zero rd_eq_red dec_rd
  le_of_mem_rd dec_addE dec_scaleE dec_mulStep dec_foldl_mulStep dec_mulE dec_dotE
  getD_getD_map_range decMat_matMul decVec_mulVecR decMat_normMat dec_one decMat_idMat decVec_unitV
  decMat_invMat decMat_affL decVec_extL decVec_take length_encFElt_rd rd_polyTime' addE_polyTime
  addE_polyTime' scaleE_polyTime scaleE_polyTime' mulStepP_polyTime mulE_polyTime mulE_polyTime'
  dotStepP_polyTime dotE_polyTime dotE_polyTime' entry_polyTime' colL_polyTime colL_polyTime'
  matMul_polyTime mulVecR_polyTime normMat_polyTime idMat_polyTime unitV_polyTime unitV_polyTime'
  solve_polyTime'' invMat_polyTime affL_polyTime extL_polyTime matMul_polyTime' mulVecR_polyTime'
  normMat_polyTime' idMat_polyTime' invMat_polyTime' affL_polyTime' extL_polyTime' length_encFMat_le
  length_encFMat_normMat length_encFMat_matMul length_encFMat_invMat length_encFMat_idMat getM_eq
  forall₂_getD stepS_spec runL_spec evalL_spec slp_instrs_polyTime slp_outs_polyTime
  equivSum_polyTime getLeft?_polyTime' getRight?_polyTime' getM_polyTime getM_polyTime'
  stepInner_polyTime stepMid_polyTime stepS_polyTime length_stepS stepS'_polyTime runStep_polyTime
  length_runStep runL_polyTime evalL_polyTime capPow_eq digitsL_fold digitsL_eq idxStep_min
  foldl_idxStep ofDigits_eq_sum getD_flatten neZero_p theta_apply theta_symm_val theta_symm_zero
  decVec_ptL idxL_eq capPowStep_polyTime capPow_polyTime digitsStep_polyTime div_add_mod_le
  digitsL_polyTime idxStep_polyTime idxL_polyTime ptL_polyTime capPow_polyTime' idxL_polyTime'
  ptL_polyTime' AffAct.c_one AffAct.act_mul AffAct.act_one AffAct.act_inv_act AffAct.act_act_inv
  AffAct.act_sub AffAct.act_zero AffAct.mat_apply AffAct.mat_mulVec_ext AffAct.shift_act
  AffAct.shift_mat AffAct.affMat_neg_mul AffAct.affMat_mulVec_neg AffAct.Invariant.mem_iff
  AffAct.mem_stab AffAct.act_mem AffAct.act_sub_mem_iff AffAct.fiber_iff AffAct.fiber_target_mem
  AffAct.fiber_mem_stab comb_sub comb_zero_right mem_Wlay_iff mem_Ulay_iff Wlay_le_Ulay comb_mem
  vec_mem exists_comb_lam comb_inj lam_comb lam_vec sub_vec_lam_mem lam_eq_iff lam_eq_of_comb
  lam_zero lact_one lact_mul lperm_apply filter_map_congr spanBasis_append spanVecs_append span_lbOf
  Ulay_lbOf sum_fin_length_append getD_append_eq decMat_colsToMat_mulVec colsToMat_append_mulVec
  indep_of_append decVec_lamL decVec_vecL indep_cplL Ulay_cplL Wlay_cplL iota_castAdd iota_natAdd
  iota_injective permRep_combine permRep_take_of_iota genGroup_eq_range forall₂_pmap
  forall₂_permRep_unique forall₂_take_of_iota closure_pmap_eq_top map_val_pmap combined_spec
  wsOf_succ QL_zero stab_congr psi_apply lpL_spec tgtL_spec psi_zero_iff forall₂_getElem postL_spec
  forall₂_and_mem exists_mem_of_forall₂' stab_mono stepL_spec length_cplL_add loop_spec_aux
  loopL_spec decPerm_mem_genGroup closure_gensH decMat_transL decMat_inv_transL decVec_targetL
  init_spec algT_spec colsToMat_polyTime cplL_polyTime' colsToMat_polyTime' spanBasis_polyTime''
  wsOf_polyTime layerOf'_polyTime layerOf_polyTime lamL_polyTime' lpL_polyTime' tgtL_polyTime'
  combL_polyTime evalL_polyTime' postL_polyTime' length_postL_le matBound_polyTime eltBound_polyTime
  stBound_polyTime rangeRev_polyTime stepR_polyTime stepL_polyTime length_stepL_le loopL_polyTime
  transL_polyTime' genMatL_polyTime' initL_polyTime' targetL_polyTime' outL_polyTime algT_polyTime

-- `cor:form-tuples-char2`, the reduction (proof of `cor:form-tuples-char2`): the augmented
-- instance with the polar matrices.
#assert_proved GroupIso.MTC.Alg.wellFormedMat_polarL GroupIso.MTC.Alg.augL_validFq
  GroupIso.MTC.Alg.polarL_polyTime GroupIso.MTC.Alg.augL_tuple_polyTime GroupIso.MTC.Alg.augL_polyTime

open GroupIso.MTC.Alg in
-- `thm:deg1` (proof of `thm:deg1`): the reduction to `prop:affine-transporter-flag`
-- (`MTC/Alg/Deg1Defs.lean`) and its polynomial-time certificate.
#assert_proved sumL_eq sumStep_polyTime sumL_polyTime length_encFElt_mulE fieldBound_polyBounded
  powE_polyTime length_encFElt_powE powE_polyTime' frobE_polyTime frobE_polyTime' sumL_polyTime'
  kernel_polyTime'' transposeL_polyTime factorL_polyTime cdimL_polyTime cdimL_polyTime'
  offL_polyTime' dimL_polyTime' compApplyL_polyTime' applyL_polyTime' lamQ_polyTime' lbarL_polyTime'
  meetL_polyTime' rawFlagL_polyTime' flagStepP_polyTime length_flagStepP_le flagL_polyTime
  deg1Red_eq deg1RedT_polyTime deg1Red_polyTime dimsPos_polyTime

-- `lem:deg1-invariant-flag`.
#assert_proved GroupIso.MTC.lem_deg1_invariant_flag GroupIso.MTC.shapeMat_lower
  GroupIso.MTC.finrank_inf_Zsub_le

-- Encodings and the reductions between the decision problems (proved parts).
#assert_proved GroupIso.MTC.MTCInst.toForm_polyTime GroupIso.MTC.QFInst.toForm_polyTime
  GroupIso.MTC.FormInst.SpecOver.isSome_iff GroupIso.MTC.MTCInst.exists_solSet_iff
  GroupIso.MTC.QFInst.exists_solSet_iff GroupIso.MTC.primePres_valid GroupIso.MTC.toFp_dec
  GroupIso.MTC.primePres_dec GroupIso.MTC.MTCInst.congruent_iff_of_validF2
  GroupIso.MTC.QFInst.isometric_iff_of_validF2

-- `lem:semisimple-quotient`, restriction of scalars to `F_p` (`prelim:algebra-structures`,
-- `lem:semisimple-quotient`): the instance of `struct:algebra` for `F`, its validity, its polynomial-time
-- computation, and the quotient map of `F` read back from the cited quotient algorithm.
#assert_proved GroupIso.MTC.Leaves.regRep_mul GroupIso.MTC.Leaves.regRep_one
  GroupIso.MTC.Leaves.regRep_injective GroupIso.MTC.Leaves.decMat_expandMat_eq
  GroupIso.MTC.Leaves.iotaE_mul GroupIso.MTC.Leaves.iotaE_injective
  GroupIso.MTC.Leaves.isNilpotent_iotaE_iff GroupIso.MTC.Leaves.mem_radF_iff
  GroupIso.MTC.Leaves.decMat_blockDiag GroupIso.MTC.Leaves.decMat_restrictPair
  GroupIso.MTC.Leaves.span_restrictBasis GroupIso.MTC.Leaves.mem_toAlgInst_E
  GroupIso.MTC.Leaves.toAlgInst_valid GroupIso.MTC.Leaves.iotaE_mem_radSet_iff
  GroupIso.MTC.Leaves.quotOK_of_quotSpec GroupIso.MTC.Leaves.toAlgInst_polyTime

-- `lem:semisimple-quotient`, the semisimple step from the computation in
-- coordinates (`starq_semisimple`, proved from `W7MTC.starq_fixed`, itself proved through
-- `W8MTC.normal_gens`, see `W8MTC.lean`): the involution induced on `F/J` in the coordinates
-- of the quotient map, the lifts of the answers to `F`, units of `F` modulo `J`.
#assert_proved GroupIso.MTC.Leaves.ssqStep_spec GroupIso.MTC.Leaves.ssqStep_polyTime
  GroupIso.MTC.Leaves.exists_tau GroupIso.MTC.Leaves.unit_of_pi GroupIso.MTC.Leaves.inv_mem_F
  GroupIso.MTC.Leaves.isUnit_pi GroupIso.MTC.Leaves.liftT_spec GroupIso.MTC.Leaves.decT_piOf
  GroupIso.MTC.Leaves.sum_cE_fpCoef GroupIso.MTC.Leaves.exists_sum_cE
  GroupIso.MTC.Leaves.decPair_liftL GroupIso.MTC.Leaves.QO.liftEqs_iff
  GroupIso.MTC.Leaves.QO.decMat_cornerP

-- `struct:corner-isomorphism` (`prelim:algebra-structures`), the algorithm: linear combinations and linear
-- systems in coordinates, the lifting step for a given lift, the matrices of one factor, the
-- algorithm, its polynomial time and its correctness.
#assert_proved GroupIso.struct_corner_isomorphism_alg GroupIso.MTC.Leaves.cornerAlg_polyTime
  GroupIso.MTC.Leaves.CI.cornerAlg_spec GroupIso.MTC.Leaves.exists_pair_of_lift
  GroupIso.MTC.Leaves.rank_eq_of_pair GroupIso.MTC.Leaves.exists_pair_of_basis
  GroupIso.MTC.Leaves.exists_matrix_of_sum GroupIso.MTC.Leaves.cornerU_spec
  GroupIso.MTC.Leaves.CI.liftEqs_iff GroupIso.MTC.Leaves.CI.decMat_cornerP
  GroupIso.MTC.Leaves.pairEqs_iff GroupIso.MTC.Leaves.spanEqs_iff
  GroupIso.MTC.Leaves.dec_lcElt GroupIso.MTC.Leaves.decMat_lcMat GroupIso.MTC.Leaves.decMat_lcMat_fp
  GroupIso.MTC.Leaves.decMat_mulF GroupIso.MTC.Leaves.coordEq_iff GroupIso.MTC.Leaves.eqSolve_some
  GroupIso.MTC.Leaves.eqSolve_isSome GroupIso.MTC.Leaves.dotN_polyTime
  GroupIso.MTC.Leaves.lcMat_polyTime GroupIso.MTC.Leaves.mulF_polyTime
  GroupIso.MTC.Leaves.eqSolve_polyTime

-- Section results recorded as `proved` in the formalization map.
#assert_proved GroupIso.MTC.thm_matrix_tuple_now

end GroupIso.Verification
