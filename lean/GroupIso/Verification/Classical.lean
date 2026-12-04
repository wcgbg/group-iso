import GroupIso.Classical
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.Classical`: every declaration recorded as proved in the map. -/

namespace GroupIso.Verification

-- Shared tools (`prelim:module-extensions`, `family:cohomology-conventions`).
#assert_proved GroupIso.Classical.h1Zero_iff GroupIso.Classical.h1QuotZero_of_h2_fixed

-- Duality for finite-dimensional algebras (`family:cogenerators`): equation
-- `family:dual-right-evaluation` for the idempotent `1`, `D(A)` an injective cogenerator, and
-- indecomposable injectives cogenerate (this replaced the axiom `benson91_cogenerator`).
#assert_proved GroupIso.Classical.dualRightEval_lift GroupIso.Classical.dualRightLift_eval
  GroupIso.Classical.family_dual_right_evaluation
  GroupIso.Classical.dualReg_injective GroupIso.Classical.dualReg_cogenerator
  GroupIso.Classical.injective_of_retract GroupIso.Classical.exists_indecomposable_injective
  GroupIso.Classical.cogenerator_of_embeds_injectives

-- Definitions (`family:odd-target-models`, `family:binary-target-models`, `tensor:pairing-submodule`) and their stated properties.
#assert_proved GroupIso.Classical.OddTargetModel GroupIso.Classical.HomSum.sigma
  GroupIso.Classical.BinaryTargetModel GroupIso.Classical.BinaryTargetModel.rep
  GroupIso.Classical.ellMat_sym
  GroupIso.Classical.pairingMap GroupIso.Classical.pairingSub
  GroupIso.Classical.pairingInv_trivial GroupIso.Classical.pairingMap_equivariant

-- §6.2 (`family:preliminaries`) with proofs in Appendix C.1.
#assert_proved GroupIso.Classical.family_joint_enveloping_splitting
  GroupIso.Classical.family_cogenerator
  GroupIso.Classical.family_affine_projection
  GroupIso.Classical.family_scalar_shifts GroupIso.Classical.jointEig_sum_eq_zero
  GroupIso.Classical.family_classical_characters

-- Appendix C.2 (`family:general-linear-cohomology-intertwining-maps`, `family:finite-gl`): `family:finite-tensor-maps`, by the coordinate
-- proof of the paper, and the Hom part of `family:finite-gl`.
#assert_proved GroupIso.Classical.glTwistF_eq_of_mod GroupIso.Classical.reindex_twistTensorAct
  GroupIso.Classical.reindex_linearIndependent GroupIso.Classical.span_reindex_equivariant
  GroupIso.Classical.eq_zero_of_baseTensor GroupIso.Classical.mod_eq_of_frob_eq
  GroupIso.Classical.coeff_lt GroupIso.Classical.coeff_perm GroupIso.Classical.coeff_twist
  GroupIso.Classical.finite_tensor_maps_span GroupIso.Classical.family_finite_tensor_maps
  GroupIso.Classical.family_finite_gl_hom

-- Appendix C.2 (`family:general-linear-cohomology-intertwining-maps`): `family:parabolic-hom`, from `family:finite-tensor-maps` in
-- the matrix models, with the characteristic-2 divided-square calculation.
#assert_proved GroupIso.Classical.tensor_hom_zero_of_ne GroupIso.Classical.mat_hom_classify
  GroupIso.Classical.mat_vec_hom_zero GroupIso.Classical.vec_mat_hom_zero
  GroupIso.Classical.dual_left_hom_zero GroupIso.Classical.dual_right_hom_zero
  GroupIso.Classical.dual_both_hom_zero GroupIso.Classical.dual_any_hom_zero
  GroupIso.Classical.parabolic_alt_iff GroupIso.Classical.parabolic_gamma_iff
  GroupIso.Classical.parabolic_alt_vec GroupIso.Classical.parabolic_gamma_vec
  GroupIso.Classical.parabolic_hom_dual_targets GroupIso.Classical.parabolic_hom_dual_sym
  GroupIso.Classical.coords_of_mem_antiSub GroupIso.Classical.mem_antiSub_of_coords
  GroupIso.Classical.transvection_sandwich_apply GroupIso.Classical.parabolic_hom_sym_target
  GroupIso.Classical.family_parabolic_hom

-- Appendix C.2 (`family:general-linear-cohomology-intertwining-maps`): normal restriction in degree one, quotient cocycles,
-- product cocycles.
#assert_proved GroupIso.Classical.family_normal_restriction_one
  GroupIso.Classical.family_quotient_cocycles
  GroupIso.Classical.family_product_cocycles

-- Appendix C.2 (`family:general-linear-cohomology-intertwining-maps`): `family:trivial-h2`, from [SteinbergCoveringsII, Thm 1.1]
-- (`Cited.steinberg81_derived_perfect_centralExt_split`), with its steps.
#assert_proved GroupIso.Classical.family_trivial_h2
  GroupIso.Classical.IsPerfect.hom_eq_one GroupIso.Classical.IsPerfect.eq_of_central
  GroupIso.Classical.isPerfect_pi GroupIso.Classical.centralSplitP_pi
  GroupIso.Classical.NormCoc.one_right GroupIso.Classical.CocExt.ker_le_center
  GroupIso.Classical.CocExt.pow_of_g_eq_one GroupIso.Classical.h1_h2_trivial_of_split
  GroupIso.Classical.h1_h2_trivial_overgroup

-- Appendix C.2 (`family:general-linear-cohomology-intertwining-maps`, `family:finite-gl`): the proved steps of `family:determinant-transfer`
-- and `family:finite-gl` (the stabilization equivariance, the coefficient identifications, the
-- index of `SL_n`, the trivial coefficient).
#assert_proved GroupIso.Classical.h1Zero_iff_subsingleton GroupIso.Classical.subsingleton_of_isIso
  GroupIso.Classical.conjCoh_eq_id_of_equiv
  GroupIso.Classical.blkc_mul_padE GroupIso.Classical.shapeMat_blkc_pad
  GroupIso.Classical.glStabDet_mem GroupIso.Classical.glStabDet_inv GroupIso.Classical.slStab_conj
  GroupIso.Classical.glTensorStab_comm GroupIso.Classical.symSqPad_comm_blkc
  GroupIso.Classical.symSqTrunc_comm_blkc GroupIso.Classical.symSqDualStab_comm
  GroupIso.Classical.dual_dual_equiv GroupIso.Classical.flipShape_length
  GroupIso.Classical.slG_index_cast_ne_zero GroupIso.Classical.h1Zero_glTensor_nil

-- Appendix C.2 (`family:finite-field-tools`, `family:augmentation-descent`): the proved steps of `family:derived-transfer`
-- and `family:augmentation-descent`.
#assert_proved GroupIso.Classical.envFp_mul_mem GroupIso.Classical.envFp_eq_of_gen
  GroupIso.Classical.envFp_comp_top GroupIso.Classical.det_torusHom
  GroupIso.Classical.prod_update_mul GroupIso.Classical.gl_le_sl_sup_torus
  GroupIso.Classical.sl_free GroupIso.Classical.torusHom_mem_uG
  GroupIso.Classical.det_mem_norm_of_mem_uG GroupIso.Classical.uG_le_suG_sup_torus
  GroupIso.Classical.su_free GroupIso.Classical.glTensorRep_diagHom
  GroupIso.Classical.signTorus_mem_oG GroupIso.Classical.twoSided_iInf
  GroupIso.Classical.le_sup_iInf_of_le_sq GroupIso.Classical.augIdeal_le_sq
  GroupIso.Classical.exists_int_of_pow_char GroupIso.Classical.trace_descent

-- Appendix C.4 (`family:first-cohomology-characteristic-two`): `SU_n` as the kernel of the determinant on `U_n`, of odd
-- index in characteristic 2.
#assert_proved GroupIso.Classical.mem_suKer GroupIso.Classical.suKer_index_ne_zero

-- Appendix C.4 (`family:sp-square`): the relations of the symplectic square.
#assert_proved GroupIso.Classical.sp_square_relations

-- Appendix C.4 (`family:general-linear-symplectic-unitary-tensor-squares`): `Γ/A ≅ V^{[1]}`.
#assert_proved GroupIso.Classical.gammaModA_equiv

-- Appendix C.4 (`family:general-linear-symplectic-unitary-tensor-squares`): the tensor-square steps proved from the cited Schur–Weyl
-- duality [BensonDoty09] and elementary algebra.
#assert_proved GroupIso.Classical.sqRep_eq_matPairRep GroupIso.Classical.mem_commutant_sqX_iff
  GroupIso.Classical.envAlg_sqRep_le_commutant GroupIso.Classical.envAlg_sqRep_eq_commutant_of_large
  GroupIso.Classical.symplectic_valid_map GroupIso.Classical.sqRep_spG_omega
  GroupIso.Classical.exists_ne_zero_one_of_ne_refl
  GroupIso.Classical.matVecEquiv_apply GroupIso.Classical.sqHom_equivariant
  GroupIso.Classical.envAlg_conj GroupIso.Classical.envFp_conj
  GroupIso.Classical.sp_square_envFp_transport GroupIso.Classical.isSimpleSubquot_comap
  GroupIso.Classical.noCommon_of_equiv GroupIso.Classical.matVecEquiv_kron
  GroupIso.Classical.sqHom_twist_noCommon

-- Appendix C.4 (`family:first-cohomology-characteristic-two`): cocycle tools and coordinate transports for
-- `family:binary-acyclic`.
#assert_proved GroupIso.Classical.h1QuotZero_trans GroupIso.Classical.h1QuotZero_of_h2_sub
  GroupIso.Classical.h1QuotZero_of_central_scalar GroupIso.Classical.h1QuotZero_of_perfect_functional
  GroupIso.Classical.h1QuotZero_of_linearMap
  GroupIso.Classical.h1QuotZero_congr GroupIso.Classical.h2QuotZero_congr
  GroupIso.Classical.toIntRep GroupIso.Classical.h1QuotZero_comp_mulEquiv
  GroupIso.Classical.twistDualHom_zero_false GroupIso.Classical.h1QuotZero_altSub_of_symSqRep
  GroupIso.Classical.twistDualHom_eq_factorMat GroupIso.Classical.pairIdx
  GroupIso.Classical.h1Zero_matPairRep_of_glTensorRep GroupIso.Classical.h1Zero_tprod_of_matPairRep
  GroupIso.Classical.finite_subgroup_GL GroupIso.Classical.conjRep_eq_matPairRep
  GroupIso.Classical.conjRep_scalM_fixed GroupIso.Classical.sqRep_altSub
  GroupIso.Classical.h1QuotZero_sqRep2_fst GroupIso.Classical.h1QuotZero_sqRep2_top
  GroupIso.Classical.ellMat_sqX_eq_trace GroupIso.Classical.ellMat_sqRep_spG
  GroupIso.Classical.exists_add_inv_eq_one GroupIso.Classical.su_hermitian_h1
  GroupIso.Classical.exists_norm_one_ne_one GroupIso.Classical.u_square_h1

-- Appendix C.4 (`family:char2-invariant-tools`): trilinear forms vanishing on orthogonal triples, with the
-- hyperbolic-basis lemma.
#assert_proved GroupIso.Classical.exists_hyp_basis GroupIso.Classical.trilinear_of_alt_matrix
  GroupIso.Classical.isotropic_trilinear_alt GroupIso.Classical.tensor_isotropic_trilinear

-- Appendix C.4 (`family:orthogonal-statements`, `app:classical-char2`): the Dickson coefficient (from [Taylor92]) and
-- the orthogonal quotient maps.
#assert_proved GroupIso.Classical.dickson_mem_altSub GroupIso.Classical.dickPhi_eq
  GroupIso.Classical.family_dickson GroupIso.Classical.family_orthogonal_projection

-- Appendix C.3 (`quadratic:combined-action`): the cited inputs of one factor, the joint chain algebra from
-- the single chains, and the direct-sum and trivial-summand steps of `family:odd-whole-hom`.
#assert_proved GroupIso.Classical.oddFactorFacts GroupIso.Classical.isBasicRep_iff
  GroupIso.Classical.liftEnd_apply GroupIso.Classical.envFp_jointConjRep_decomp
  GroupIso.Classical.liftEnd_mem GroupIso.Classical.jointChainAlgebra_of_single
  GroupIso.Classical.sideRep_apply GroupIso.Classical.h1Zero_twoSided_of_forall
  GroupIso.Classical.stablePerfect
  GroupIso.Classical.isBasicOf_actsThrough GroupIso.Classical.h1Zero_of_actsThrough
  GroupIso.Classical.mem_fixedOf GroupIso.Classical.formAdj_conj GroupIso.Classical.polarMat_eq
  GroupIso.Classical.isUnit_polarMat_det GroupIso.Classical.polarMat_isometry
  GroupIso.Classical.conjRep_mem_adjM GroupIso.Classical.smul_mem_adjM
  GroupIso.Classical.augIdeal_isChainBlock GroupIso.Classical.isChainBlock_congr
  GroupIso.Classical.scalar_transpose' GroupIso.Classical.conjRep_scalar
  GroupIso.Classical.scalM_le_fixedSub GroupIso.Classical.scalar_mem_adjM
  GroupIso.Classical.trace_mem_defField GroupIso.Classical.chain_split
  GroupIso.Classical.traceDen_le_fixedSub GroupIso.Classical.chainInjectives_of_core
  GroupIso.Classical.h1Zero_of_addEquiv GroupIso.Classical.tensorKron2_apply
  GroupIso.Classical.tensorKron1_apply GroupIso.Classical.tensorVec2_apply
  GroupIso.Classical.tensorVec2_mul GroupIso.Classical.tensorVec1_apply
  GroupIso.Classical.tensorVec1_mulVec GroupIso.Classical.factorMat_glToF
  GroupIso.Classical.linear_factorH1_aux GroupIso.Classical.odd_whole_hom_linear
  GroupIso.Classical.h1Zero_sideRep_trivial

-- Separation by a central character (P1 obligation; `family:su-square`, `family:orthogonal-density`).
#assert_proved GroupIso.Classical.aeval_equivariant_mod GroupIso.Classical.aeval_mem_of_inv
  GroupIso.Classical.compDisjoint_of_coprime_aeval GroupIso.Classical.compDisjoint_of_scalar

-- Appendix C.4 (`family:first-cohomology-characteristic-two`): the assembly tools of `family:orthogonal-h1` (odd-index
-- restriction, `V ⊗ V ≅ Mat(n, K)`, existence of maximal totally singular subspaces).
#assert_proved GroupIso.Classical.h1Zero_of_subgroup_index GroupIso.Classical.vvTensorMatEquiv
  GroupIso.Classical.vvTensorMatEquiv_map GroupIso.Classical.h1Zero_of_equivariantEquiv
  GroupIso.Classical.omegaStab GroupIso.Classical.exists_maxTotSing GroupIso.Classical.twistHom_zero
  GroupIso.Classical.exists_isotropic_three GroupIso.Classical.quad_maxTotSing_finrank
  GroupIso.Classical.maxTotSing_finrank

-- Appendix C.4 (`family:orthogonal-statements`): the assembly tools of `family:orthogonal-density` (the
-- finite group inside `Ω(Q_F)`, closure of the finite span under products).
#assert_proved GroupIso.Classical.omegaEnvF_mul_mem GroupIso.Classical.sum_sum_eq_diag_add_upper
  GroupIso.Classical.glMapF_mem_oG GroupIso.Classical.glMapF_mem_omegaG
  GroupIso.Classical.exists_witt_projections GroupIso.Classical.exists_wittCochar
  GroupIso.Cited.siegelSet GroupIso.Classical.omegaG_le_siegel_of_stable

-- Appendix C.4 (`family:orthogonal-image`): containment of the orthogonal enveloping algebra in `𝓑`.
#assert_proved GroupIso.Classical.polPair_conj GroupIso.Classical.envAlg_subset_orthAlg
  GroupIso.Classical.BinaryInjModel.ρI GroupIso.Classical.BinaryInjModel.PI

-- Appendix C.4–C.5 (`family:char2-invariant-tools`, `tensor:insertion-support`): the proved steps of
-- `tensor:binary-insertion-support`, `tensor:binary-cubic-invariants` and
-- `tensor:insertion-support` (subquotient calculus, weight-space exactness, Witt extension from
-- [Taylor92], fixed vectors of the pairing submodule, the canonical element).
#assert_proved GroupIso.Classical.subquotIso_trans GroupIso.Classical.subquot_algebraHom
  GroupIso.Classical.algebraHom_mem GroupIso.Classical.inv_sup GroupIso.Classical.inv_inf
  GroupIso.Classical.subquotIso_id_of_sup GroupIso.Classical.occursDeg2_of_extension
  GroupIso.Classical.not_occursDeg2_of_containment GroupIso.Classical.weightKilled_of_occursDeg2
  GroupIso.Classical.exists_le_finrank_eq GroupIso.Classical.ClForm.wittGE_mono
  GroupIso.Classical.KProd.InRange.mono GroupIso.Classical.rTensor_fixed_eq_zero
  GroupIso.Classical.lTensor_fixed_eq_zero GroupIso.Classical.fixed_mem_pairingSub_eq_zero
  GroupIso.Classical.span_fixed_occursDeg2
  GroupIso.Classical.wittExt_of_valid GroupIso.Classical.even_of_orthogonal_valid
  GroupIso.Classical.kprod_types_of_valid GroupIso.Classical.canonical_invariant
  GroupIso.Classical.subquotIso_symm GroupIso.Classical.simpleSubquot_comap
  GroupIso.Classical.simpleSubquot_sup_cases GroupIso.Classical.occursDeg2_of_sRep
  GroupIso.Classical.occursDeg2_of_range GroupIso.Classical.occursDeg2_of_le_sup
  GroupIso.Classical.occursDeg2_of_le_iSup GroupIso.Classical.inv_iSup GroupIso.Classical.inv_range
  GroupIso.Classical.kappa₁_gen_equivariant GroupIso.Classical.kappa₂_gen_equivariant
  GroupIso.Classical.kappa₃_gen_equivariant GroupIso.Classical.tensor_eq_sum_right
  GroupIso.Classical.tensor_eq_sum_left GroupIso.Classical.pairingSub_le_iSup
  GroupIso.Classical.pairingSub_occursDeg2_of GroupIso.Classical.pairingSub_occursDeg2
  GroupIso.Classical.exists_simpleSubquot_top GroupIso.Classical.exists_section_of_subquotIso
  GroupIso.Classical.h1_hom_of_basic GroupIso.Classical.le_iSup_range_of_basic
  GroupIso.Classical.odd_semisimple_span GroupIso.Classical.isBasicRep_twistDual

-- Transfer of low-degree cohomology (`tensor:cubic-cohomology` and the tools of Appendix C.4):
-- descent along surjections, inflation from a factor, kernels, perfect groups, the two-block
-- product computation, and the comparison with Mathlib's `groupCohomology`.
#assert_proved GroupIso.Classical.h0QuotZero_of_comp_surj GroupIso.Classical.h0QuotZero_comp_of_surj
  GroupIso.Classical.h1QuotZero_of_comp_surj GroupIso.Classical.h1QuotZero_comp_eval
  GroupIso.Classical.h0QuotZero_ker_of_equivariant GroupIso.Classical.h1QuotZero_ker_of_equivariant
  GroupIso.Classical.h0QuotZero_invariants_of_perfect GroupIso.Classical.commutator_pi_eq_top
  GroupIso.Classical.h0Zero_prodTensorRep GroupIso.Classical.two_block_cohomology
  GroupIso.Classical.h0Zero_iff_invariants GroupIso.Classical.h0QuotZero_of_equiv
  GroupIso.Classical.h1QuotZero_of_equiv GroupIso.Classical.h2QuotZero_of_equiv
  GroupIso.Classical.mem_bot_iff_of_equiv
  GroupIso.Classical.h1Zero_iff_groupCohomology GroupIso.Classical.h2Zero_iff_groupCohomology
  GroupIso.Classical.piSelect GroupIso.Classical.piSelect_apply_self
  GroupIso.Classical.piSelect_apply_ne GroupIso.Classical.piSelect_surjective
  GroupIso.Classical.tprod_invariants_eq_bot_left GroupIso.Classical.tprod_invariants_eq_bot_right
  GroupIso.Classical.h1Zero_rTensor GroupIso.Classical.h2Zero_rTensor
  GroupIso.Classical.h1Zero_lTensor GroupIso.Classical.h2Zero_lTensor
  GroupIso.Classical.h1Zero_prod GroupIso.Classical.h2Zero_prod
  GroupIso.Classical.piRep GroupIso.Classical.h1Zero_pi GroupIso.Classical.h2Zero_pi
  GroupIso.Classical.h1QuotZero_range_of_injective GroupIso.Classical.h2QuotZero_range_of_injective

-- Tools for the cubic cohomology calculations (`app:classical`): the quotient test for
-- `J(T) ≤ T`, invariance of `J(T)`, and inflation of the cubic statement from one factor.
#assert_proved GroupIso.Classical.CubicVanish GroupIso.Classical.pairingSub_invariant
  GroupIso.Classical.h1MapInj_of_h1QuotZero GroupIso.Classical.h2MapInj_of_h2QuotZero
  GroupIso.Classical.h1MapSurj_of_h1Zero GroupIso.Classical.cubic_h0_of_pairing_h1
  GroupIso.Classical.cubicVanish_of_cohomology GroupIso.Classical.invariants_comp_surj
  GroupIso.Classical.pairingSub_comp_surj GroupIso.Classical.cubicVanish_comp_eval
  GroupIso.Classical.oneRep GroupIso.Classical.cubeComp GroupIso.Classical.oneComp
  GroupIso.Classical.sRep_slot GroupIso.Classical.pairingSub_cohomology_of_injective
  GroupIso.Classical.pairingSub_eq_sup GroupIso.Classical.invariants_map_equiv
  GroupIso.Classical.cubicVanish_of_equiv GroupIso.Classical.sp_dual_equiv
  GroupIso.Classical.ClForm.wittGE_mono_le GroupIso.Classical.sRep_apply_eq
  GroupIso.Classical.sRep_mulSingle_ne GroupIso.Classical.kProd_perfect
  GroupIso.Classical.submodule_bot_subtype GroupIso.Classical.card_of_unitary_valid
  GroupIso.Classical.symplectic_wittGE GroupIso.Classical.twistDual_h0Zero_of_fixed
  GroupIso.Classical.slG_fixed GroupIso.Classical.alt_dot_self GroupIso.Classical.spG_fixed

-- The Kronecker coordinates of cubic and natural tensor modules (`prelim:representations-groups-algebras`, `family:determinant-transfer`).
#assert_proved GroupIso.Classical.kronEquiv GroupIso.Classical.kronEquiv_tmul
  GroupIso.Classical.kronEquiv_map GroupIso.Classical.kron_coords
  GroupIso.Classical.kronOneEquiv GroupIso.Classical.kronOneEquiv_map
  GroupIso.Classical.blockSum_one_zero GroupIso.Classical.factorMat_glToF_slot
  GroupIso.Classical.cubeRep_glTensor_equiv GroupIso.Classical.oneRep_glTensor_equiv

-- Cited results now proved from vendored third-party code (`GroupIso/Vendor/`): the Dickson
-- invariant is a homomorphism on `O(Q)` ([Taylor92, Thm 11.43]; formerly an axiom), from
-- AxiomMath/CFSG. Core axioms only.
#assert_proved GroupIso.Cited.taylor92_dickson_mul
#assert_axioms GroupIso.Cited.taylor92_dickson_mul [propext, Classical.choice, Quot.sound]
-- The vendored theorems it uses (`GroupIso/Vendor/CFSG/`).
#assert_axioms CFSG.RankThree.OrthogonalInvolutions.natCast_finrank_commSpace_mul
  [propext, Classical.choice, Quot.sound]
#assert_axioms CFSG.LieType.BorelTits.QuadForm.dicksonInvariant_mul
  [propext, Classical.choice, Quot.sound]

open GroupIso.Classical.Alg in
-- `family:classical-characters`, algorithmic part (`family:classical-characters`; proof of `family:classical-characters`): the
-- algorithm of `Classical/Alg/` (determinant by Gaussian elimination over `F_q`, Dickson parity by
-- rank, spinor norm by the Wall form in a basis of columns and Euler's criterion).
#assert_proved GroupIso.Classical.family_classical_characters_alg
  subE negE invE isZeroE elimRow pivotRow signedPivot reduceRows detStep detL det_pivot dec_subE
  dec_negE dec_invE isZeroE_iff pivotRow_lt pivotRow_ge val_succAbove dec_detStep dec_detL
  subE_polyTime negE_polyTime invE_polyTime isZeroE_polyTime subE_polyTime' negE_polyTime'
  invE_polyTime' isZeroE_polyTime' elimRow_polyTime pivotRow_polyTime signedPivot_polyTime
  elimRow_polyTime' pivotRow_polyTime' signedPivot_polyTime' reduceRows_polyTime
  reduceRows_polyTime' detStepP detStepP_polyTime eltBound mulE_eq_rd length_encFElt_mulE
  length_encFMat_le' detBound length_detStep detL_polyTime detL_polyTime'
  polar_toQuadraticMap_matrix polar_isometry wallSpace polar_fixed_wall polar_wall_congr
  wallPre_spec wallForm wallForm_apply isSquare_mul_self_mul_iff isSquare_det_toMatrix₂_iff
  isSquare_wallDet_iff card_div_two_eq powE frobStep frobProdE eulerE isSqE oneSubL symL colIdx
  wallL spinBit dicksonBit charAlgT charAlg dec_powE dec_frobProdE card_K dec_eulerE isSqE_iff
  decMat_oneSubL decMat_symL decVec_cols_getD colIdx_lt colIdxFin spanBasis_cols_eq colIdx_basis
  decMat_wallL charInst_form'_three charAlg_spec powStepP powStepP_polyTime powE_polyTime
  powE_polyTime' powE_eq_rd frobStepP frobStepP_polyTime frobProdE_polyTime frobProdE_polyTime'
  isSqE_polyTime oneSubL_polyTime symL_polyTime colIdx_polyTime isSqE_polyTime' oneSubL_polyTime'
  symL_polyTime' colIdx_polyTime' wallL_polyTime wallL_polyTime' charAlgT_polyTime
  charAlg_polyTime

open GroupIso.Classical.Alg in
-- `family:scalar-shifts`, algorithmic part (`family:scalar-shifts`; proof of `family:scalar-shifts`): the algorithm
-- of `Classical/Alg/` (successive intersections of common scalar eigenspaces).
#assert_proved GroupIso.Classical.family_scalar_shifts_alg unitMatL stdBasisL shiftCore shiftL
  colsToMat combL isectL extendL shiftStep fieldElems shiftInit shiftAlgT shiftAlg IsBasisL family_map
  linearIndependent_map_iff range_map_eq decMat_combL decMat_shiftL mulVec_colsToMat colsToMat_ker
  isectL_spec decMat_unitMatL stdBasisL_spec IsBasisL.ne_nil_iff famL ShiftInv jointEig_succ
  decVec_snoc dec_fieldElems shiftInit_inv bnot_isEmpty_iff mem_extendL shiftStep_inv shiftFold_inv
  shiftAlg_spec unitMatL_polyTime shiftCore_polyTime colsToMat_polyTime combL_polyTime
  unitMatL_polyTime' shiftCore_polyTime' combL_polyTime' colsToMat_polyTime' shiftL_polyTime
  shiftL_polyTime' isectL_polyTime isectL_polyTime' encShiftSt shiftStepP shiftStepP_polyTime
  fieldElems_polyTime shiftInit_polyTime dotE_eq_rd ShiftSize shiftBound length_encShiftSt_le
  shiftSize_mono shiftSize_init shiftSize_step bndA bndM bndE bndA_polyTime bndA_polyTime'
  bndM_polyTime bndM_polyTime' bndE_polyTime shiftBound_eq shiftBound_polyTime shiftFold_polyTime
  shiftAlg_polyTime

open GroupIso.Classical.Alg in
-- `family:representation-reduction` (proof of `family:representation-reduction`): the split into the
-- explicit injective cogenerator (`reprRed_cogenerator_alg`) and the embedding by linear
-- algebra of `family:cogenerator`, proved.
#assert_proved GroupIso.Classical.ReprRedInst.genMat GroupIso.Classical.ReprRedInst.CoreClauses
  GroupIso.Classical.ReprRedInst.IotaClauses GroupIso.Classical.ReprRedInst.SpecCore
  GroupIso.Classical.ReprRedInst.spec_iff GroupIso.Classical.ReprRedInst.Cogenerates
  reprRed_embed_alg blockDiagL blockVecL blockRowsL powQ powOut annL coefRow eqRow vecMatP homRowsL
  homSolsL iotaL dimML invsL untwistT genMatsL embSols embAlg mem_iff_forall_orth unvecF
  finProdFinEquiv_val sum_finProd div_finProd mod_finProd decVec_coefRow decVec_eqRow decVec_vecMatP
  mulVec_eq_zero_iff_rows mem_spanVecs_iff_annL HomAdm mem_homSols_iff blk inBlk blk_inBlk
  eq_sum_inBlk blk_add blk_sub blk_smul decVec_blockVecL mem_spanVecs_pow blk_blockDiagL
  getD_flatMap_uniform blk_iotaL mulVec_mem_of_span untw untwistZ untwistT_shapeT compDim_untw
  shapeDim_untwistZ factorMat_untw mv_compMat_untw mv_shapeMat_untwistZ decMat_tensorMatP_untw
  facOK_gen decMat_genMatsL repM_gen equivariant_of_gens dimML_eq Nsp_eq_bot forall_spanVecs
  mem_Nsp_of_mem mem_Psp_of_mem decMat_powQ_act homAdm_of_cogen embAlg_spec fpKernel_polyTime'
  coefRow_polyTime eqRow_polyTime vecMatP_polyTime annL_polyTime coefRow_polyTime' eqRow_polyTime'
  vecMatP_polyTime' annL_polyTime' homRowsL_polyTime homRowsL_polyTime' homSolsL_polyTime
  genMatsL_polyTime iotaL_polyTime bdRow bdRow_polyTime blockDiagL_eq blockDiagL_polyTime
  blockVecL_eq blockVecL_polyTime blockRowsL_eq blockRowsL_polyTime homSolsL_polyTime'
  genMatsL_polyTime' iotaL_polyTime' blockDiagL_polyTime' blockVecL_polyTime' blockRowsL_polyTime'
  encTI encTQ encTO embSolsT powQT embOutT powQT_polyTime dimML_eq_getD dimML_polyTime
  powQT_polyTime' dimML_polyTime' embOutT_polyTime embSolsT_polyTime equivTuple_embAlg
  embAlg_polyTime

open GroupIso.Classical.Alg in
-- The target models of `family:representation-reduction` in explicit coordinates
-- (`Classical/Alg/ModelPres.lean`, `family:representation-reduction`, `family:classical-groups-over-finite-fields`) and their powers.
#assert_proved GroupIso.Classical.presCoord GroupIso.Classical.vget
  GroupIso.Classical.SumPres.equivTuple GroupIso.Classical.SumPres.enc
  GroupIso.Classical.SumPres.size GroupIso.Classical.SumPres.unflat GroupIso.Classical.SumPres.sigma
  GroupIso.Classical.SumPres.hermSub GroupIso.Classical.SumPres.sqKindOf
  GroupIso.Classical.SumPres.sqView GroupIso.Classical.SumPres.formMat
  GroupIso.Classical.SumPres.KindOK GroupIso.Classical.SumPres.SqOK GroupIso.Classical.SumPres.num
  GroupIso.Classical.SumPres.den GroupIso.Classical.ModelPres.enc GroupIso.Classical.ModelPres.dim
  GroupIso.Classical.ModelPres.off GroupIso.Classical.ModelPres.unflat
  GroupIso.Classical.ModelPres.relSub GroupIso.Classical.ModelPres.rep
  GroupIso.Classical.ModelPres.sigma GroupIso.Classical.ModelPres.num
  GroupIso.Classical.ModelPres.den GroupIso.Classical.IsoVia GroupIso.Classical.ReprRedInst.BasicOK
  GroupIso.Classical.ReprRedInst.ModelOK GroupIso.Classical.ReprRedInst.coreClauses_iota powModel
  sumNatStep sumNat sumNat_eq sumNatStep_polyTime sumNat_polyTime size_polyTime dim_eq encMTup
  model_tup dim_polyTime powModelT size_polyTime' sumNat_polyTime' dim_polyTime'
  powModelT_polyTime powModel_polyTime powModel_polyTime'

end GroupIso.Verification
