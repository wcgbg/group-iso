import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.ThreeTensor`: every declaration recorded as proved in the map. -/

namespace GroupIso.Verification

-- def:3TI (definition) and its supporting facts
#assert_proved GroupIso.ThreeTensor.tensorAct_mul GroupIso.ThreeTensor.tensorAct_one
  GroupIso.ThreeTensor.def_3TI_iff_orbit
-- tensor:algorithm-correctness (mathematical core)
#assert_proved GroupIso.ThreeTensor.tensor_algorithm_correctness
-- The single-subspace restriction and descent in Step G1.
#assert_proved GroupIso.ThreeTensor.tensor_flag_comparison GroupIso.ThreeTensor.restr_eq_zero_iff
-- Coset recovery and the reset count. Step G1 is audited in Verification/W4Deep.lean.
#assert_proved GroupIso.ThreeTensor.trans_eq_iUnion_cover GroupIso.ThreeTensor.smallerCall_reset_bound
-- group reductions
#assert_proved GroupIso.ThreeTensor.tensor_degree_two_exit
  GroupIso.ThreeTensor.tensor_balanced_subspace
  GroupIso.ThreeTensor.transitive_of_irreducible
  GroupIso.ThreeTensor.card_submodule_le
  GroupIso.ThreeTensor.tensor_affine_normalization
  GroupIso.ThreeTensor.tensor_affine_direct_exits
  GroupIso.ThreeTensor.tensor_affine_parameter_separation
-- tensor reductions
#assert_proved GroupIso.ThreeTensor.tensor_ordinary_contraction
  GroupIso.ThreeTensor.contr_smul
  GroupIso.ThreeTensor.tensor_ordinary_kernel_reduction
  GroupIso.ThreeTensor.tensor_zero_block_reduction
-- tensor:g7-canonical-boundary
#assert_proved GroupIso.ThreeTensor.tensor_g7_canonical_boundary
  GroupIso.ThreeTensor.tensor_g7_canonical_boundary_bound
  GroupIso.ThreeTensor.card_mul_finrank_residual_le
  GroupIso.ThreeTensor.bnum_le_of_rank_le
-- The common-zero-block bound and its uses in Step T4 rest on no cited axiom (it replaced the
-- former axiom `haramatyShpilka_cover`).
#assert_axioms GroupIso.ThreeTensor.tensor_g7_canonical_boundary_bound
  [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.ThreeTensor.tensor_g7_canonical_boundary
  [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.ThreeTensor.tensor_zero_block_reduction
  [propext, Classical.choice, Quot.sound]
-- cubic:head-detection
#assert_proved GroupIso.ThreeTensor.cubic_head_detection
-- cubic:low-presentation (mathematical part)
#assert_proved GroupIso.ThreeTensor.cubic_low_presentation
  GroupIso.ThreeTensor.pi_subquotient_equiv
-- Uniqueness of a field quotient with large annihilator.
#assert_proved GroupIso.ThreeTensor.ker_eq_of_finrank_annOf
-- tensor:compatible-field-quotients (existence of compatible embeddings)
#assert_proved GroupIso.ThreeTensor.tensor_compatible_field_quotients
  GroupIso.ThreeTensor.exists_compatible_field_embeddings

-- thm:deg3, the glue of its proof (`ThreeTensor/Alg/`): permutations as image lists and the
-- coset union (copied from `GroupIsoSec/CohomTransport/Union.lean`)
#assert_proved GroupIso.ThreeTensor.Alg.permRep_permMul GroupIso.ThreeTensor.Alg.permRep_permInv
  GroupIso.ThreeTensor.Alg.transOutSpec_combine GroupIso.ThreeTensor.Alg.combine_polyTime
  GroupIso.ThreeTensor.Alg.mulOut_polyTime
-- thm:deg3: the local step from its three sub-steps (coset-closedness of quotient
-- transporters, the empty case, the coset union, the fibre), and its polynomial time
#assert_proved GroupIso.ThreeTensor.Alg.affTrans_cosetClosed
  GroupIso.ThreeTensor.Alg.trans_cosetClosed GroupIso.ThreeTensor.Alg.specFp_none_of_quot
  GroupIso.ThreeTensor.Alg.combine_specFp GroupIso.ThreeTensor.Alg.locAlg_spec
  GroupIso.ThreeTensor.Alg.locAlg_polyTime GroupIso.ThreeTensor.Alg.afterHead_polyTime
  GroupIso.ThreeTensor.Alg.cosetMk_polyTime
-- thm:deg3: projection of the cover answer to `H_D` (`tensor:completing-equation-m`)
#assert_proved GroupIso.ThreeTensor.Alg.coverProj_spec GroupIso.ThreeTensor.Alg.coverProj_polyTime
  GroupIso.ThreeTensor.Alg.trans_mul_ker GroupIso.ThreeTensor.Alg.L_mul_of_prime
-- cubic:pairing-transport: the mathematical core (shear identities, `Ã = R ⋊ A`, projection of
-- the augmented transporter)
#assert_proved GroupIso.ThreeTensor.Alg.permAct_shear_aug GroupIso.ThreeTensor.Alg.permAct_dAct_aug
  GroupIso.ThreeTensor.Alg.aug_injective GroupIso.ThreeTensor.Alg.pairing_core
  GroupIso.ThreeTensor.Alg.dAct_shear_dAct_inv GroupIso.ThreeTensor.Alg.closure_shear_dAct
  GroupIso.ThreeTensor.Alg.shear_dAct_fst GroupIso.ThreeTensor.Alg.pairing_transporter

open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3 (`ThreeTensor/Alg2/`): tensor matrices with twists and orthogonal complements (copied
-- from `Classical/Alg/Embed.lean`), and the algorithm of `struct:additive-kernel`
#assert_proved untwistT_shapeT compDim_untw shapeDim_untwistZ factorMat_untw mv_compMat_untw
  mv_shapeMat_untwistZ decMat_tensorMatP_untw mem_iff_forall_orth mulVec_eq_zero_iff_rows
  mem_spanVecs_iff_annL finProdFinEquiv_val div_finProd mod_finProd annL_polyTime annL_polyTime'
  additive_kernel_alg
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3 (`ThreeTensor/Alg2/`): the action data of elements of `H` along straight-line
-- programs (`prelim:permutation-model`), with its polynomial time
#assert_proved matrix_subsingleton' monoidHom_eq_of_closure' homOnGens_unique' decPerm_getD_mem
  gensIn_val length_gensIn getElem_gensIn eval_gensIn memb_eval facOK_zero' inv_rho' facOK_rdOne
  facOK_rdMul facOK_rdInv facOK_swap aparOf_D aparOf_eq decMat_lMat L_one GroupIso.ThreeTensor.Alg2.L_mul Psp_mulVec_mem
  Nsp_mulVec_mem ch_one_mem ch_inv_mem aRel_one aRel_mul aRel_inv genAData_rel adataOf_rel
  qtup_polyTime qtupSymm_polyTime qx_polyTime qy_polyTime qp_polyTime adOne_polyTime
  adMul_polyTime adInv_polyTime step_le size_BL size_BV size_BM size_BLM BV_singletons BM_grid
  BLM_map_range dotP_le BM_matMulP BM_normMatP BM_idMatP BV_vecAddP BV_vecNegP BV_normVecP
  apar_N_pos apar_p_le apar_D_le apar_dims_len_le apar_dims_le size_AD size_adOne size_adMul
  size_adInv slpEvalA_polyTime aparOf_eq_aparT genAData_eq_genAT aparT_polyTime aparOf_polyTime
  matAtQ_polyTime matAtQ_polyTime' adGen_polyTime genAT_polyTime genAData_polyTime hGrp_polyTime
  headD_eq_getOr' adataOf_polyTime
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the remaining affine fibre (`transport:fiber`, used at
-- `thm:deg3`)
#assert_proved aff_mem_iff aff_c_one aff_c_inv aff_shift aff_target aff_stab transOutSpec_mulOut'
  genGroup_eq_closure_of_forall₂ card_log_le cocycleOK_quot quot_facts quot_facts₀ fibGens_facts
  wellFormed_normMatP decVec_fibC decVec_fibY decVec_fibX fib_repOK fib_rep_unique fib_cocycle
  fib_trans_iff fib_valid fib_spec fibInst_eq fibRep_polyTime fibC_polyTime fibY_polyTime
  fibGens_polyTime fibInst_polyTime qtmt_fibre_alg
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: images under the cover map (`tensor:completing-equation-m`)
#assert_proved coverImg_spec BL_range' BL_pmul' BL_permInv' size_perm slpEvalPerm_polyTime
  coverGrp_polyTime locMImg_polyTime coverImg_polyTime cover_image_alg
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the case `d = 0` (`thm:deg3`)
#assert_proved piU_add piU_sub d_eq_zero_of_sum L_eq_one mem_Psp_iff_piU decVec_projP
  decVec_dzTarget etaZ_apply dzInst_valid dimZeroAlg_spec dimZeroAlg_eq projP_polyTime
  annT_polyTime etaT_polyTime instT_polyTime tgtT_polyTime dimZeroAlg_polyTime deg3_dim_zero_alg
-- thm:deg3: the named steps proved in `ThreeTensor/Alg2/` (`Alg2/Steps.lean`)
#assert_proved GroupIso.ThreeTensor.Alg.deg3_dim_zero GroupIso.ThreeTensor.Alg.cover_image
  GroupIso.ThreeTensor.Alg.qtmt_fibre
-- thm:deg3: reductions of the local step
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_coset_solve
  [GroupIso.ThreeTensor.Alg3.head_cubic]
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_local_step
  [GroupIso.ThreeTensor.Alg3.head_cubic]
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the head (`thm:deg3`), the translations of the action kernel and the test
-- `Q/E = 0`
#assert_proved L_R0 spanVecs_headE headFull_iff locKer_polyTime headE_polyTime
  headFull_polyTime
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the head when `Q/E = 0`, by `transport:translation-kernel` (`tensor:removing-translations-action-kernel`)
#assert_proved R0_le_H etaR_apply r0Inst_valid piU_Esp exists_mul_of_normal
  exists_forall₂_of_forall lift_word fullAlg_spec locBaseP_polyTime locD_polyTime annPJ_polyTime
  locM_polyTime locGens_polyTime r0Inst_polyTime liftWord_polyTime corrT_polyTime
  fullAlg_polyTime head_full_alg piU_neg
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: a basis of the algebra generated by matrices (the enveloping algebra, `def:enveloping-algebra`,
-- `tensor:removing-translations-action-kernel`)
#assert_proved words_mono mul_mem_words words_subset_closure closure_subset_words wordSpan_mono
  span_step_congr wordSpan_stable wordSpan_eq_iSup iSup_wordSpan decMat_unflatM matOfVec_flatM
  spanBasis_length_le' spanM_algStep span_algIter span_envBasis envBasis_wellFormed
  flatM_polyTime unflatM_polyTime algRaw_polyTime algStep_polyTime size_algStep envBasis_polyTime
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the semisimple head (`thm:deg3`): the algebra of the cover, `E` and `N_U`
#assert_proved Lhom_apply cImg_mem cover_mem_H coverS_iff L_cover_mem conj_mem Esp_inv Esp_le_N N_AInv Esp_AInv cocycle_agree spanVecs_append
  algInst_valid_of radInst_valid rad_span lMat_polyTime locCImg_polyTime locN_polyTime
  coverMats_polyTime radInst_polyTime radNU_polyTime NUsp_radNU
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the radical of a matrix algebra (Nakayama, semisimplicity of `A / 𝔍`)
#assert_proved radSetOf_conj adjoin_invariant pow_succ_mul_swap mem_radSetOf_iff radPow_mem
  rad_nakayama act_smul mulVec_mem_subA semisimple_abstract rad_semisimple
open GroupIso.ThreeTensor.Alg2 in
-- thm:deg3: the semisimple head and the head (`thm:deg3`)
#assert_proved radNU_spec head_radical deg3_head_alg
-- thm:deg3: the named step `deg3_head`
#assert_proved GroupIso.ThreeTensor.Alg.deg3_head

-- tensor:three-tensor (`ThreeTensor/TTI/`): Algorithm `tensor:algorithm` as a fuelled machine
-- (restricted calls, `transport:fiber`, the union return, the potential, the watchdog, polynomial
-- time and correctness of the run)
#assert_proved GroupIso.ThreeTensor.TTI.steps_polyTime GroupIso.ThreeTensor.TTI.runT_polyTime
  GroupIso.ThreeTensor.TTI.accInv_fib GroupIso.ThreeTensor.TTI.post_final
  GroupIso.ThreeTensor.TTI.solve_correct GroupIso.ThreeTensor.TTI.sizeHyp_of
  GroupIso.ThreeTensor.TTI.runT_correct
-- thm:tensor-iso from tensor:three-tensor: generators of `GL(k, q)` and the coset instance
#assert_proved GroupIso.ThreeTensor.TTI.gl_closure_eq_top GroupIso.ThreeTensor.TTI.closure_glGens
  GroupIso.ThreeTensor.TTI.toCoset_polyTime GroupIso.ThreeTensor.TTI.toCoset_valid
  GroupIso.ThreeTensor.TTI.toCoset_Γin GroupIso.ThreeTensor.TTI.spec_of_coset
  GroupIso.ThreeTensor.TTI.thm_tensor_iso_of
-- the initial call (tensor:initial-call): the faithful permutation representation of `Γ_in`, the
-- trace coordinates and their equivariance, validity, the transporter and the recovery
#assert_proved GroupIso.ThreeTensor.TTI.permRep_triPerm GroupIso.ThreeTensor.TTI.triHom_injective
  GroupIso.ThreeTensor.TTI.decMat_recTriple GroupIso.ThreeTensor.TTI.rhoHom_apply
  GroupIso.ThreeTensor.TTI.trVal_eq GroupIso.ThreeTensor.TTI.crd_smul
  GroupIso.ThreeTensor.TTI.crd_injective GroupIso.ThreeTensor.TTI.decVec_xList
  GroupIso.ThreeTensor.TTI.rootQ_valid GroupIso.ThreeTensor.TTI.rootCall_isRoot
  GroupIso.ThreeTensor.TTI.tr_root GroupIso.ThreeTensor.TTI.spec_recover
  GroupIso.ThreeTensor.TTI.blockPerm_polyTime GroupIso.ThreeTensor.TTI.xList_polyTime
  GroupIso.ThreeTensor.TTI.rootTuple_polyTime GroupIso.ThreeTensor.TTI.recoverPT
  GroupIso.ThreeTensor.TTI.initial_call_polyTime GroupIso.ThreeTensor.TTI.initial_call
-- tensor:three-tensor, the local reductions (`ThreeTensor/TTI2/`): the invariant of the calls and
-- the initial calls, the potential of a subtree, the dispatcher of Steps G1–G7 and T0–T4
-- (polynomial time and correctness), the initial bookkeeping, `N = 0` and Step G3
#assert_proved GroupIso.ThreeTensor.TTI2.tinv_root GroupIso.ThreeTensor.TTI2.initB_iff
  GroupIso.ThreeTensor.TTI2.smallerB_iff GroupIso.ThreeTensor.TTI2.zeroB_iff
  GroupIso.ThreeTensor.TTI2.tr_eq_grp GroupIso.ThreeTensor.TTI2.locCorrect_zero
  GroupIso.ThreeTensor.TTI2.trivInst_valid GroupIso.ThreeTensor.TTI2.tinv_trivFib
  GroupIso.ThreeTensor.TTI2.tr_trivFib GroupIso.ThreeTensor.TTI2.locCorrect_one
  GroupIso.ThreeTensor.TTI2.locCorrect_init GroupIso.ThreeTensor.TTI2.locCorrect_reset
  GroupIso.ThreeTensor.TTI2.tpot_spec GroupIso.ThreeTensor.TTI2.splitPot_of_treeBd
  GroupIso.ThreeTensor.TTI2.loc_polyTime GroupIso.ThreeTensor.TTI2.fib_polyTime
  GroupIso.ThreeTensor.TTI2.loc_correct GroupIso.ThreeTensor.TTI2.len_book_tinv
  GroupIso.ThreeTensor.TTI2.tinv_size GroupIso.ThreeTensor.TTI2.transOutSpec_compress
  GroupIso.ThreeTensor.TTI2.treeBd_of_reach GroupIso.ThreeTensor.TTI2.splitOK_reach
-- Step G2, solving part, from transport:degree-two-evaluation
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.step_G2_solve
  [GroupIso.Deg2.transport_degree_two_evaluation]
-- the local reductions, reduced to the steps G1, G2 (presentation), G4–G7, T0–T4 with the cost
-- bound, and the black box transport:degree-two-evaluation
#assert_proved_modulo GroupIso.ThreeTensor.TTI.tensor_local_reductions
  [GroupIso.ThreeTensor.TTI2.tensor_deep, GroupIso.Deg2.transport_degree_two_evaluation]
-- tensor:three-tensor and thm:tensor-iso, reduced to the local reductions
#assert_proved_modulo GroupIso.ThreeTensor.TTI.tensor_three_tensor_alg
  [GroupIso.ThreeTensor.TTI.tensor_local_reductions]
#assert_proved_modulo GroupIso.ThreeTensor.tensor_three_tensor
  [GroupIso.ThreeTensor.TTI.tensor_local_reductions]
#assert_proved_modulo GroupIso.ThreeTensor.thm_tensor_iso
  [GroupIso.ThreeTensor.TTI.tensor_local_reductions]

open GroupIso.ThreeTensor.Alg3 in
-- thm:deg3 (`ThreeTensor/Alg3/`): the comparison on the semisimple head in the cover when `D = 1`
-- is an equality test (`tensor:completing-equation-m`)
#assert_proved md_eq_val isIdP_iff HeadInst.natTriv_true HeadInst.natTriv_false
  HeadInst.triv_mem_iff HeadInst.trivAlg_spec memSpan_polyTime' isIdP_polyTime isIdP_polyTime'
  natTrivT_polyTime trivT_polyTime trivB_eq trivB_polyTime headTriple_polyTime headBase_polyTime
  natTriv_polyTime trivAlg_polyTime
open GroupIso.ThreeTensor.Alg3 in
-- thm:deg3: pulling the coset comparison on `M` back to the cover (`tensor:completing-equation-m`,
-- `tensor:completing-equation-m`)
#assert_proved kapH_apply coverBase_L decVec_covY decVec_covC cImg_data coverBase_repOK
  coverBase_rep_unique quot_of_base quot_agree coverBase_cocycle coverBase_y_sub coverBase_mem_iff
  coverBase_trans_eq coverBase_valid coverInst_valid coverBase_spec coverBase_eq covC_polyTime
  covY_polyTime locCm_polyTime locCGens_polyTime locNat_polyTime coverBase_polyTime
  coverInst_polyTime
open GroupIso.ThreeTensor.Alg3 in
-- thm:deg3: the quadratic fibre (`tensor:completing-equation-m`): the fibre on `M₂`, its presentation and one
-- degree-2 instance
#assert_proved mem_of_dim_zero natInst_valid natMats_spec decVec_rmatVecP foldl_dotStep_lt
  wellFormed_rmatVecP decVec_thV decVec_thV_getD fibGens_sub degInst_repOK degInst_rep_unique
  degInst_cocycle degInst_mem_iff degInst_valid degInst_spec quadAlg_spec rmatVecP_polyTime
  thV_polyTime natInst_eq natInst_polyTime degInst_eq natMats_polyTime degInst_polyTime
  quadAlg_polyTime
#assert_proved GroupIso.ThreeTensor.Alg3.head_quadratic_alg GroupIso.ThreeTensor.Alg3.head_quadratic
open GroupIso.ThreeTensor.Alg4 in
-- cubic:low-presentation, the construction (`tensor:cubic-targets-semisimple-comparison`; `ThreeTensor/Alg4/Low*`): the
-- tensor module `W₂`, fixed copies of a shape, elements of the group algebra
#assert_proved natSum_eq mem_facsT mem_w2T untw_eq_ofT untw_mem_w2 untwistT_w2T shapeT_shOfT
  degree_shOfT_w2 idx_shOfT_w2 sum_facsT shapeDim_w2 sum_range_getD shapeDim_w2_eq shapeDim_append
  shapeDim_rep mv_shapeMat_append mulVec_eq_rowSum rowSum_append rowSum_rep mulVec_shapeMat_rep
  mv_gsum gsum_eq_zero_iff gsum_blockSum blockSum_eq_zero_iff gsum_shapeMat_eq_zero_iff
  gsum_compMat_untw gsum_shapeMat_of_untw
open GroupIso.ThreeTensor.Alg4 in
-- cubic:low-presentation: the blocks, the maps `ι` and `ψ`, and the algebra of `W₂ ⊕ Z`
#assert_proved mv_add mv_smul mv_zero mv_one mv_mul topM_add topM_smul botM_add botM_smul topM_zero
  topM_one botM_one topM_blockSum botM_blockSum topM_blockSum_mul botM_blockSum_mul iotaL_apply
  iotaF_of_le vv_iotaL iotaF_coord topM_eq_zero_of_iotaL iotaF_smul_one iotaL_blockSum_mul
  psiL_apply psiL_blockSum_mul psiL_smul_one decMat_blockP facOK_rdGen sW_eq phi_apply
  decMat_genBlock genSet_subset_range phi_mem_adjoin adjoin_le_span algSp_eq one_mem_algSp
  phi_mul_mem_algSp exists_gsum_of_mem_algSp
open GroupIso.ThreeTensor.Alg4 in
-- cubic:low-presentation: decoding the computed lists, and correctness
#assert_proved mv_finset_sum mv_topM pos_of_lt_mul coefL_apply aM_mem_spanM coefL_single
  range_coefL rmvP_iota_getD decVec_rmvP_iota spanVecs_map_rmvP spanVecs_unitV spanVecs_nVecs
  decVec_botVec botM_finset_sum psiL_coefL decVec_cvecs mulVec_qMat_eq_zero_iff mem_spanVecs_kerS
  mulVec_thetaM exists_mulVec_eq lamM_dot sum_lamM_smul degree_le_of_forall shapeOfT_shapeW
  mem_shapeOfT_shapeW dotP_lt wellFormed_rmvP wellFormed_thetaM topM_gsum botM_gsum gsum_mulVec
  shape_lowPres lowN_eq spanVecs_lowN spanVecs_lowP theta_lowPres lowσ_mem uN_mem lowψ_lowσ
  shapeMat_lowι lowψ_phi phi_mem_lowAr phi_mem_lowS psiL_mem_of_iotaL_eq_zero lowPres_spec
  lowAlg_spec
open GroupIso.ThreeTensor.Alg4 in
-- cubic:low-presentation: polynomial time, and the algorithm
#assert_proved blockP_polyTime facsT_polyTime w2T_polyTime natSum_polyTime lamM_polyTime
  botVec_polyTime botVec_polyTime' cvecs_polyTime qMat_polyTime kerS_polyTime iotaRows_polyTime
  rmvP_polyTime thetaM_polyTime shapeW_polyTime w2Dim_polyTime iotaRows_polyTime' rmvP_polyTime'
  blockP_polyTime' w2T_polyTime' lMat_polyTime lMat_polyTime' rdGen_polyTime rdGen_polyTime'
  nVecs_polyTime pVecs_polyTime lowGensT_polyTime shapeW_polyTime' nVecs_polyTime'
  pVecs_polyTime' kerS_polyTime' cvecs_polyTime' thetaM_polyTime' lamM_polyTime'
  lowStage_polyTime lowAlg_eq lowParams_polyTime lowAlg_polyTime low_presentation_alg
#assert_proved GroupIso.ThreeTensor.Alg3.cubic_low_presentation_alg
-- thm:deg3: the comparison on `M` in one coset, reduced to the detected (cubic) part
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.head_solve_nontrivial
  [GroupIso.ThreeTensor.Alg3.head_cubic]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.head_solve
  [GroupIso.ThreeTensor.Alg3.head_cubic]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.deg3_cover_solve_alg
  [GroupIso.ThreeTensor.Alg3.head_cubic]
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_cover_solve
  [GroupIso.ThreeTensor.Alg3.head_cubic]

open GroupIso.ThreeTensor.Alg3 in
-- cubic:pairing-transport (`ThreeTensor/Alg3/Pairing*`): the coordinate identities of the
-- augmented tensor, `Ã = R ⋊ A` in coordinates, the list construction and its polynomial time
#assert_proved tAct_shear_augS tAct_diag_augS tensorAct_blk augS_inj closure_shear_diag
  span_le_addClosure cosetSpec_comap buildL_eq buildT_polyTime pinOf_polyTime buildL_polyTime
  atL_eq atT_polyTime atL_polyTime liftW_polyTime postL_eq postL_polyTime contra rho_inv_eq
  formHom_spec formHom_unique formAct_contra delta_mul_sigma sigma_smul_aug delta_smul_aug
  phi_insAct closure_eq sigma_delta_smul_aug_iff topL_sigma_delta
open GroupIso.ThreeTensor.Alg3 in
-- cubic:pairing-transport: coordinates and decoding of the constructed lists
#assert_proved shapeMat_pshape_mulVec vv_shapeMat_mulVec eq_of_vv span_basForm li_basForm
  decVec_congrL coordsL_spec decMat_codeDL decMat_codeSL coordLs_eq decArr3_augL phiLin_DecS
  mulVec_phiL phi_ker rL_mem R_le_span ιp_injective gamMap_smul gamMap_injective
open GroupIso.ThreeTensor.Alg3 in
-- cubic:pairing-transport: the augmented group and transporter of an instance, validity of the
-- augmented instance
#assert_proved hinv₀ hinv₁ hinv₂ hβ arrDL_L map_Psp mem_Psp_iff NA_inv NA_le_range decode_codeD
  decode_tripD decode_tripS Γ₀_eq gens_set Γin_eq smul_src_iff ch_mem prime_valid budget_le
  codes_exist buildL_valid' buildL_valid memT exR delta_congr
open GroupIso.ThreeTensor.Alg3 in
-- cubic:pairing-transport: lifting through `θ` by `prop:affine-transporter-flag` (
-- `cubic:pairing-transport`): index arithmetic of `⊕_i Mat_{d_i}`, left multiplication, validity of the lifting
-- instance and its transporter
#assert_proved offQ_zero offQ_one offQ_two dimQ_eq blkQ_spec idx_decomp idx_encode idx_ext
  lt_succ_mul_iff succ_mul_le_sq endQ_of_lt0 endQ_of_lt1 endQ_of_ge lt_endQ_iff colSum
  succ_succ_mul one_mul' endQ_lt_succ endQ_succ_le endQ_zero endQ_last endQ_le_dimQ entR_mul
  lmulM_mul lmulM_one mem_stdSub stdSub_mono stdSub_top finrank_stdSub decVec_unitN decVec_zeroN
  lmulK_linOK endP_le atL_Qj atL_flag_length endP_lt_succ endP_succ_le dimQ_eq_zero endP_ncols
  sum3_le_sum lmulK_mem_stdSub atL_valid atL_cocOK lmulM_mulVec_src decVec_tgtQ lmul_src_iff
  Xc_eq_iff lift_spec_aux lift_spec lifts_exist postL_spec' pairing_reduction_alg
-- cubic:pairing-transport: proved modulo `tensor:three-tensor`
#assert_proved GroupIso.ThreeTensor.Alg.pairing_reduction
#assert_proved_modulo GroupIso.ThreeTensor.cubic_pairing_transport
  [GroupIso.ThreeTensor.tensor_three_tensor]

-- Section results recorded as `proved` in the formalization map.
#assert_proved GroupIso.ThreeTensor.thm_tensor_iso GroupIso.ThreeTensor.tensor_three_tensor
  GroupIso.ThreeTensor.thm_deg3 GroupIso.ThreeTensor.cubic_pairing_transport
  GroupIso.ThreeTensor.cor_polynomial_algebra_iso GroupIso.ThreeTensor.cor_cubic_forms
  GroupIso.ThreeTensor.cor_quadratic_maps GroupIso.ThreeTensor.cor_algebra_iso

end GroupIso.Verification
