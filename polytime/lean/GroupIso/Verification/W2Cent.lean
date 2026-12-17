import GroupIso.MatrixGroup.LC.LinkMain
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 2 of step P5, key `Cent`: the centraliser of a classical group in its natural
representation is scalar (`GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar`, used at
`matrix:local-structural-input-its-construction`, `thm:large-component`), with its tools in `MatrixGroup/LC/Cent*.lean`.
-/

namespace GroupIso.Verification

-- `LC/CentBasic`: matrices with many eigenvectors, linear algebra, transvections, `SL`, `Sp`.
#assert_proved GroupIso.MatrixGroup.LCCent.pair_indep GroupIso.MatrixGroup.LCCent.eig_eq
  GroupIso.MatrixGroup.LCCent.scalar_on GroupIso.MatrixGroup.LCCent.scalar_of_eig
  GroupIso.MatrixGroup.LCCent.scalar_of_all_eig GroupIso.MatrixGroup.LCCent.dotL
  GroupIso.MatrixGroup.LCCent.dotL_apply GroupIso.MatrixGroup.LCCent.finrank_inf_ker
  GroupIso.MatrixGroup.LCCent.exists_ne_zero_of_finrank
  GroupIso.MatrixGroup.LCCent.exists_indep_three GroupIso.MatrixGroup.LCCent.dual_vec
  GroupIso.MatrixGroup.LCCent.exists_dot_ne_zero GroupIso.MatrixGroup.LCCent.eig_of_comm
  GroupIso.MatrixGroup.LCCent.vecMulVec_sq GroupIso.MatrixGroup.LCCent.transv
  GroupIso.MatrixGroup.LCCent.transv_val GroupIso.MatrixGroup.LCCent.det_transv
  GroupIso.MatrixGroup.LCCent.transv_mulVec GroupIso.MatrixGroup.LCCent.mat_eq_of_dot
  GroupIso.MatrixGroup.LCCent.sl_scalar GroupIso.MatrixGroup.LCCent.dot_self_alt
  GroupIso.MatrixGroup.LCCent.dot_skew GroupIso.MatrixGroup.LCCent.sp_scalar

-- `LC/CentSU`: Hermitian forms, unitary transvections, `SU`.
#assert_proved GroupIso.MatrixGroup.LCCent.cv GroupIso.MatrixGroup.LCCent.hf
  GroupIso.MatrixGroup.LCCent.cv_add GroupIso.MatrixGroup.LCCent.cv_smul
  GroupIso.MatrixGroup.LCCent.cv_zero GroupIso.MatrixGroup.LCCent.hf_add_left
  GroupIso.MatrixGroup.LCCent.hf_add_right GroupIso.MatrixGroup.LCCent.hf_smul_left
  GroupIso.MatrixGroup.LCCent.hf_smul_right GroupIso.MatrixGroup.LCCent.hf_eq_dotL
  GroupIso.MatrixGroup.LCCent.cv_single GroupIso.MatrixGroup.LCCent.cv_mulVec
  GroupIso.MatrixGroup.LCCent.hf_mulVec GroupIso.MatrixGroup.LCCent.isometry_of_hf
  GroupIso.MatrixGroup.LCCent.cv_cv GroupIso.MatrixGroup.LCCent.hf_symm
  GroupIso.MatrixGroup.LCCent.exists_trace_ne_zero GroupIso.MatrixGroup.LCCent.exists_skew
  GroupIso.MatrixGroup.LCCent.utransv_isometry GroupIso.MatrixGroup.LCCent.su_scalar

-- `LC/CentOmega`: quadratic forms, Siegel transformations as commutators, `Ω`.
#assert_proved GroupIso.MatrixGroup.LCCent.pol GroupIso.MatrixGroup.LCCent.pol_add_left
  GroupIso.MatrixGroup.LCCent.pol_add_right GroupIso.MatrixGroup.LCCent.pol_sub_left
  GroupIso.MatrixGroup.LCCent.pol_sub_right GroupIso.MatrixGroup.LCCent.pol_smul_left
  GroupIso.MatrixGroup.LCCent.pol_smul_right GroupIso.MatrixGroup.LCCent.pol_neg_left
  GroupIso.MatrixGroup.LCCent.pol_neg_right GroupIso.MatrixGroup.LCCent.pol_eq_dotL
  GroupIso.MatrixGroup.LCCent.pol_comm GroupIso.MatrixGroup.LCCent.quad_add
  GroupIso.MatrixGroup.LCCent.quad_smul GroupIso.MatrixGroup.LCCent.quad_neg
  GroupIso.MatrixGroup.LCCent.pol_self GroupIso.MatrixGroup.LCCent.quad_sub
  GroupIso.MatrixGroup.LCCent.pol_eq_zero_of_ts GroupIso.MatrixGroup.LCCent.sieg
  GroupIso.MatrixGroup.LCCent.sieg_mulVec GroupIso.MatrixGroup.LCCent.mat_ext_mulVec
  GroupIso.MatrixGroup.LCCent.sieg_quad GroupIso.MatrixGroup.LCCent.sieg_mul_sieg_neg
  GroupIso.MatrixGroup.LCCent.sieg_neg_mul_sieg GroupIso.MatrixGroup.LCCent.siegGL
  GroupIso.MatrixGroup.LCCent.siegGL_val GroupIso.MatrixGroup.LCCent.siegGL_mem
  GroupIso.MatrixGroup.LCCent.sieg_comm GroupIso.MatrixGroup.LCCent.sieg_mem_omega
  GroupIso.MatrixGroup.LCCent.omega_eig GroupIso.MatrixGroup.LCCent.omega_scalar

-- The target, and its consumers in `LC/Link*` (formerly proved modulo the target): the diagonal
-- links of `thm:large-component`, item 4 (`thm:large-component`), from the cited
-- `Cited.steinberg60_iso_semilinear`.
#assert_proved GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar
  GroupIso.MatrixGroup.LCLink.link_unique GroupIso.MatrixGroup.LCLink.link_exists
  GroupIso.MatrixGroup.LCLink.linkAlg_spec GroupIso.MatrixGroup.LC.diagonal_link

end GroupIso.Verification
