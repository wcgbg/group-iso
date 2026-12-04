import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key MTC: the quadratic step of `cor:form-tuples-char2`, `GroupIso.MTC.Alg.form_tuples_quadratic_step`, proved from
`prop:affine-transporter-flag` (`MTC/Alg/W5/`). `cor:form-tuples-char2` now rests only on the
algorithmic sub-step `GroupIso.MTC.Alg.matrix_tuple_coset` (`thm:matrix-tuple-now`). -/

namespace GroupIso.Verification

-- The quadratic step and the solution sets of the augmented instance (`MTC/Alg/FormReduce.lean`).
#assert_proved GroupIso.MTC.Alg.form_tuples_quadratic_step GroupIso.MTC.Alg.decMat_polarL
  GroupIso.MTC.Alg.augL_SolSet GroupIso.MTC.Alg.augL_AutSet GroupIso.MTC.Alg.augSpec_of_specFq

-- `cor:form-tuples-char2` and its decision versions, from the remaining sub-step.
#assert_proved_modulo GroupIso.MTC.cor_form_tuples_char2 [GroupIso.MTC.Alg.matrix_tuple_coset]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_now [GroupIso.MTC.Alg.matrix_tuple_coset]
#assert_proved_modulo GroupIso.MTC.cor_q_form_tuples_char2_basic
  [GroupIso.MTC.Alg.matrix_tuple_coset]

open GroupIso.W5MTC in
-- Quadratic forms through their coefficient matrices (`cor:form-tuples-char2`).
#assert_proved qf_polyComp sum_sum_split qf_split coeff_qf_lt coeff_qf_diag qf_eq_iff polar_conj
  conj_diag diag_conj_sub

open GroupIso.W5MTC in
-- The affine action `β` on `𝒟^{⊕r}`, matrix groups as permutation groups, the flag.
#assert_proved lam_apply lam_mulVec_blkE lamHom_apply cvec_mul piHom_injective genGroup_eq_map
  preHom_spec preHom_apply finrank_Zs spanVecs_eL lam_mulVec_mem_Zs Qj_mkAT

open GroupIso.W5MTC in
-- The list routines and their decoding (`QuadDefs.lean`) and polynomial time (`QuadPolyTime.lean`).
#assert_proved decMat_sqBlkL dec_qvalL_row decVec_dvecL permRep_permL decMat_matOfPermL
  eL_polyTime permL_polyTime matOfPermL_polyTime sqBlkL_polyTime dvecL_polyTime flagL_polyTime
  mkAT_polyTime quadOut_polyTime quadAlg_polyTime

open GroupIso.W5MTC in
-- The solution sets (`cor:form-tuples-char2`), validity of the instance and correctness.
#assert_proved mem_SolSet_iff mem_AutSet_iff mem_SolAug_of_mem_SolSet inv_mul_mem_AutAug
  mul_mem_SolSet_iff mem_AutSet_iff_cvec Ctx.H_eq Ctx.linOK Ctx.cocOK Ctx.mkAT_validFq
  Ctx.mem_Trans quadAlg_spec

end GroupIso.Verification
