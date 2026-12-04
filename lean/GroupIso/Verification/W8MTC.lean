import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 8, key MTC: the semisimple step of `lem:semisimple-quotient` on a factor
fixed by the involution, `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`), is proved
(`MTC/Leaves/W8/`), with the cited `GroupIso.Cited.ron90_unitGenerators` (generators of unit
groups, `struct:algebra`, cited at `lem:semisimple-quotient`) as the only cited result beyond those
already used. Proved:

* the involution `σ` of the center, the matrix `D` with `τ_j(Y) = D⁻¹ Y^{σt} D` and
  `D^{σt} = D` (`lem:semisimple-quotient`, `dL_spec`), the reduction `τ_j(Y) Y = h ↔ Y^{σt} D Y = D h`
  (`lem:semisimple-quotient`) and the embedding of the solution and of the generators
  (`fixedAlg_spec`), with polynomial time (`fixedAlg_polyTime`);
* the normal forms `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`): hyperbolic planes for
  alternating forms, orthonormal bases for nonalternating symmetric and Hermitian forms, square
  roots by inverse Frobenius (`NFMath.lean`, `NFSteps.lean`, `NFAlg.lean`, `NFSpec*.lean`,
  `NFPolyTime*.lean`);
* the generators of the isometry groups of the normal forms `GroupIso.W8MTC.normal_gens`
  (`lem:semisimple-quotient`): one hyperbolic plane (`GenBlock.lean`, `GenStep.lean`: the stabilizer of
  `e`, the `u_{z,t}`, the transitivity on isotropic lines, the vector `v_0`), the induction on
  hyperbolic planes in coordinates (`GenFin.lean`, `GenInd.lean`), the lists, the generators of
  `K^×` and the change of basis (`GenList.lean`, `GenKGens.lean`, `GenAlg.lean`,
  `GenAlgSpec.lean`, `GenPolyTime.lean`);
* `GroupIso.W8MTC.form_isom` from `form_normal` and `normal_gens`: comparison of the normal forms
  and conjugation back (`lem:semisimple-quotient`; `FormGlue.lean`).

Hence `starq_semisimple`, `lem:semisimple-quotient` and the results of §4 in characteristic two
that rest on it (see `W7MTC.lean`) are proved. -/

namespace GroupIso.Verification

open GroupIso.W8MTC in
-- An involution of a matrix algebra as a form (`FormMath.lean`, `lem:semisimple-quotient`).
#assert_proved phi_scalar sigma_sigma phi_smul isSol_of_single candD_sol exists_candD_ne
  isUnit_of_sol conjT_eq_smul symm_of_sol phi_mul_iff conjT_mul_symm

open GroupIso.W8MTC in
-- The involution on a fixed factor (`SQFactor.lean`).
#assert_proved tau_single tauJ_invol tau_apply_self tau_embJ_apply_ne

open GroupIso.W8MTC in
-- The algorithm on a fixed factor: list routines, the matrix `D`, correctness, polynomial time.
#assert_proved decMat_scalM zeroL_iff decMat_addML decMat_conjTL decMat_tauJL sigL_spec
  decMat_candL d0L_spec dL_spec fixedAlg_spec fixedAlg_polyTime dL_polyTime hermL_polyTime

open GroupIso.W8MTC in
-- Elementary congruences, the invariant and the reduction steps (`NFMath.lean`, `NFSteps.lean`,
-- `lem:semisimple-quotient`).
#assert_proved cg_mul cg_symm cg_swM_apply cg_dgM_apply cg_elM_apply isUnit_det_swM
  isUnit_det_dgM isUnit_det_elM blk_one blk_hyp conjT_hyp inv_cg_swM inv_cg_dgM inv_cg_elM
  inv_succ caseD_inv caseH_norm pair_block cg_elM_coupling absorb_rows absorb_inv hyp_step

open GroupIso.W8MTC in
-- The normal form algorithm: decoding, correctness and polynomial time (`lem:semisimple-quotient`).
#assert_proved decMat_swL decMat_dgL decMat_elL decVec_vecL decVec_unitVL dec_isqE dec_invE
  firstT_spec decMat_gramL gram_mvL gram_symm pow_two_pow_sub_one isq_sq_mul exists_trace_ne
  gram_isUnit pickJ_spec pairL_spec caseD_spec caseH_spec absorbL_spec stepL_spec nfAlg_spec
  isqE_polyTime gramL_polyTime firstT_polyTime' stepL_polyTime nfAlg_polyTime form_normal

open GroupIso.W8MTC in
-- From normal forms to isometries (`FormGlue.lean`, `lem:semisimple-quotient`).
#assert_proved conj_isom_iff isom_of_normal diag_congr_eq_zero isAltF_of_congr
  isAltF_iff_of_congr eqE_iff ringHom_eq_of_pow sigIdL_iff diagZL_iff altL_iff decMat_conjL
  isomAlg_spec isomAlg_polyTime swapB_polyTime

open GroupIso.W8MTC in
-- One hyperbolic plane (`GenBlock.lean`, `GenStep.lean`, `lem:semisimple-quotient`).
#assert_proved conjT_mul_mul_apply isIsom_iff bF_conj isUnit_of_isIsom isIsom_mul bF_bigN
  stab_decomp isIsom_inv isIsom_uM uM_mul uM_zero embM_mul isIsom_embM swM2_mul_self isIsom_swM2
  dgM2_mul isIsom_dgM2 dgM2_uM_dgM2 memM_uM memM_uM_zero bigN_unit col_ne_zero colE_dgM2
  exists_col_of_f exists_col step_mem bF_eq_vecMul sq_eq_ite fix_e step_mem_one
  memM_dgM2_of_gens memM_embM_of_gens

open GroupIso.W8MTC in
-- The hyperbolic-plane induction in the proof of `lem:semisimple-quotient`
-- (`GenFin.lean` and `GenInd.lean`).
#assert_proved hTN_symm hTN_shift rx_eq rx_mul isIsom_rx_iff rx_bigN_hypT rx_bigN_hypE rx_swM2
  rx_dgM2 bRow_cvec rx_uM rx_uM_zero rx_embM_swA rx_embM_dgA rx_embM_uA rx_embM_bsA conjT_hypT
  bF_cvec bF_self_of_id bF_hypT_of_id gsk_shift gsk_unshift GenHyp.valid_cvec isUnit_hypT
  GenHyp.gsk_isom GenHyp.hilbert90 GenHyp.gen_one mem_closure_cvec GenHyp.gen_hypT bF_hypT_even
  GenHyp.gen_hypE

open GroupIso.W8MTC in
-- The lists, the generators of `K^×`, the algorithm and its correctness and polynomial time
-- (`GenList.lean`, `GenKGens.lean`, `GenAlg*.lean`, `GenPolyTime.lean`).
#assert_proved hTNb_iff dec_sigE decMat_swL2 decMat_dgL2 decMat_uL2 decMat_bsL2 dec_tfL
  decMat_hypTL decMat_hypEL gensL_sub gensL_sup gsEL_sub gsEL_sup kgL_spec exists_mul_self_eq
  closure_thetaSet t0L_spec hypT_eq_hypMat even_of_isUnit_hypMat conjT_hypE isUnit_hypE
  gensNL_spec ngAlg_spec levL_eq kgL_polyTime t0L_polyTime ngAlg_polyTime normal_gens

-- The isometry problem, the semisimple step on a fixed factor, and everything above it.
#assert_proved GroupIso.W8MTC.form_isom GroupIso.W7MTC.starq_fixed
  GroupIso.MTC.Leaves.starq_semisimple GroupIso.MTC.lem_semisimple_quotient
  GroupIso.W6MTC.norm_coset GroupIso.MTC.Alg.matrix_tuple_coset GroupIso.MTC.cor_form_tuples_char2
  GroupIso.MTC.thm_matrix_tuple_now GroupIso.MTC.cor_q_form_tuples_char2_basic
  GroupIso.MTC.thm_matrix_tuple_congruence

end GroupIso.Verification
