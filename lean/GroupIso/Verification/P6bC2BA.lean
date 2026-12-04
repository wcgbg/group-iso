import GroupIso.Classical.CharTwo.BinaryAcyclic
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2 (second wave), key `C2BA`: the steps of `family:binary-acyclic`
(`family:binary-acyclic`, proof of `family:binary-acyclic`) in `GroupIso/Classical/CharTwo/BinaryAcyclic.lean`, with the
helpers in `GroupIso/Classical/C2BA/*.lean` (namespace `GroupIso.Classical.P6bC2BA`). Proved:
`u_twist_pair_h1`, `su_twist_adjoint_h1`, `sp_square_h1`. Reduced: `su_h1_of_u_h1` (to
`unitary_frame` and `unitary_h1_conj_invariant`) and `su_adjoint_h1` (to `unitary_frame` and the
odd-dimensional step `P6bC2BA.su_adjoint_h1_odd`).
-/

namespace GroupIso.Verification

-- `C2BA/Twist`: central norm-one scalars of `U_n` (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.two_pow_ne_one GroupIso.Classical.P6bC2BA.orderOf_two
  GroupIso.Classical.P6bC2BA.two_pow_modEq_of_dvd GroupIso.Classical.P6bC2BA.unitary_frob
  GroupIso.Classical.P6bC2BA.exists_norm_one_twist GroupIso.Classical.P6bC2BA.tprod_twist_scalar
  GroupIso.Classical.P6bC2BA.exists_central_scalar GroupIso.Classical.u_twist_pair_h1

-- `C2BA/TwistAdj`: `V^{[f]} ≅ V^*` through the Hermitian form (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.h1Zero_of_addEquiv GroupIso.Classical.P6bC2BA.uG_inv_mul_inv
  GroupIso.Classical.P6bC2BA.h1Zero_twist_of_adjoint GroupIso.Classical.su_twist_adjoint_h1

-- `C2BA/Transfer`: from `U_n` to `SU_n` (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.h1Zero_quotient_iff
  GroupIso.Classical.P6bC2BA.h1Zero_matPairRep_of_tprod GroupIso.Classical.P6bC2BA.gram_eq_of_frame
  GroupIso.Classical.P6bC2BA.conj_mem_uG GroupIso.Classical.P6bC2BA.conj_inv_mem_uG
  GroupIso.Classical.P6bC2BA.det_conj GroupIso.Classical.P6bC2BA.uConj
  GroupIso.Classical.P6bC2BA.suConj GroupIso.Classical.P6bC2BA.WeightBound
  GroupIso.Classical.P6bC2BA.weights_of_coords GroupIso.Classical.P6bC2BA.eq_diagonal_of
  GroupIso.Classical.P6bC2BA.diag_sandwich_apply GroupIso.Classical.P6bC2BA.matPair_weights
  GroupIso.Classical.P6bC2BA.sqRep_altSub_le GroupIso.Classical.P6bC2BA.quot_weights
#assert_proved_modulo GroupIso.Classical.P6bC2BA.h1Zero_su_of_u
  [GroupIso.Classical.unitary_h1_conj_invariant]
#assert_proved_modulo GroupIso.Classical.su_h1_of_u_h1
  [GroupIso.Classical.unitary_frame, GroupIso.Classical.unitary_h1_conj_invariant]

-- `C2BA/SpSquare`: the Siegel parabolic on `V^{[a]} ⊗ V^{[b]}` (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.gl_block_h1₂ GroupIso.Classical.P6bC2BA.levi_h1₂
  GroupIso.Classical.P6bC2BA.gamma_dual_zero GroupIso.Classical.P6bC2BA.sym_addHom_dual_zero₂
  GroupIso.Classical.P6bC2BA.radical₂ GroupIso.Classical.P6bC2BA.sp0_pairRep_h1₂
  GroupIso.Classical.P6bC2BA.spG_matPair_h1₂ GroupIso.Classical.P6bC2BA.spG_sq_h1₂
  GroupIso.Classical.P6bC2BA.spG_twist_pair_h1₂

-- `C2BA/SpSymLevi`, `C2BA/SpSymRad`: `T/A = Sym² V` (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.altM GroupIso.Classical.P6bC2BA.mem_altM
  GroupIso.Classical.P6bC2BA.add_transpose_mem_altM GroupIso.Classical.P6bC2BA.add_transpose_eq_zero
  GroupIso.Classical.P6bC2BA.eq_of_add_eq_zero₂ GroupIso.Classical.P6bC2BA.neg_eq₂
  GroupIso.Classical.P6bC2BA.sandwich_mem_altM GroupIso.Classical.P6bC2BA.mem_altM_iff_exists
  GroupIso.Classical.P6bC2BA.mem_altSub_iff GroupIso.Classical.P6bC2BA.mem_antiSub_iff
  GroupIso.Classical.P6bC2BA.mem_altM_blocks GroupIso.Classical.P6bC2BA.diag_sandwich_sym
  GroupIso.Classical.P6bC2BA.transvection_mul_self GroupIso.Classical.P6bC2BA.tvGL
  GroupIso.Classical.P6bC2BA.transvection_map GroupIso.Classical.P6bC2BA.twistDualHom_tvGL_false
  GroupIso.Classical.P6bC2BA.twistDualHom_tvGL_true GroupIso.Classical.P6bC2BA.inv_mat_zero
  GroupIso.Classical.P6bC2BA.inv_vec_zero GroupIso.Classical.P6bC2BA.gl_vec_h1₂
  GroupIso.Classical.P6bC2BA.twistDualHom_one_apply GroupIso.Classical.P6bC2BA.gl_sym_quot
  GroupIso.Classical.P6bC2BA.levi_quot
#assert_proved GroupIso.Classical.P6bC2BA.sym_target_classify
  GroupIso.Classical.P6bC2BA.sym_quot_addHom_eq GroupIso.Classical.P6bC2BA.transvection_sandwich_eq
  GroupIso.Classical.P6bC2BA.transvection_apply_sq GroupIso.Classical.P6bC2BA.vec_dual_zero
  GroupIso.Classical.P6bC2BA.map_frob_zero GroupIso.Classical.P6bC2BA.pairRep_mem_altM
  GroupIso.Classical.P6bC2BA.pairRep_u0 GroupIso.Classical.P6bC2BA.radical_quot
  GroupIso.Classical.P6bC2BA.sp0_quot_h1₂ GroupIso.Classical.P6bC2BA.h1QuotZero_of_equiv
  GroupIso.Classical.P6bC2BA.spG_quot_h1₂ GroupIso.Classical.sp_square_h1

-- `C2BA/SUAdjBase`, `C2BA/SUAdjHom`, `C2BA/SUAdjEven`: the adjoint module of `SU_{2m}`
-- (`family:binary-acyclic`).
#assert_proved GroupIso.Classical.P6bC2BA.cT_fromBlocks GroupIso.Classical.P6bC2BA.det_cT
  GroupIso.Classical.P6bC2BA.cT_smul_one GroupIso.Classical.P6bC2BA.hypH
  GroupIso.Classical.P6bC2BA.su0 GroupIso.Classical.P6bC2BA.levUMat
  GroupIso.Classical.P6bC2BA.levUMat_mul GroupIso.Classical.P6bC2BA.levUMat_one
  GroupIso.Classical.P6bC2BA.levUGL GroupIso.Classical.P6bC2BA.levUGL_coe
  GroupIso.Classical.P6bC2BA.levUGL_mem GroupIso.Classical.P6bC2BA.levU
  GroupIso.Classical.P6bC2BA.levU_coe GroupIso.Classical.P6bC2BA.hermS
  GroupIso.Classical.P6bC2BA.uMat_mem_su0 GroupIso.Classical.P6bC2BA.uU
  GroupIso.Classical.P6bC2BA.uU_coe GroupIso.Classical.P6bC2BA.sandwich_mem_hermS
  GroupIso.Classical.P6bC2BA.hermConj GroupIso.Classical.P6bC2BA.levU_mul_uU
  GroupIso.Classical.P6bC2BA.parU GroupIso.Classical.P6bC2BA.levU_mem_parU
  GroupIso.Classical.P6bC2BA.uU_mem_parU GroupIso.Classical.P6bC2BA.parU_decomp
  GroupIso.Classical.P6bC2BA.mem_parU_of_conj GroupIso.Classical.P6bC2BA.parU_index_isUnit
#assert_proved GroupIso.Classical.P6bC2BA.exists_add_inv_eq_one₂
  GroupIso.Classical.P6bC2BA.herm_components₂ GroupIso.Classical.P6bC2BA.herm_dual_zero₂
  GroupIso.Classical.P6bC2BA.herm_nat₂
#assert_proved GroupIso.Classical.P6bC2BA.adS GroupIso.Classical.P6bC2BA.adS_apply
  GroupIso.Classical.P6bC2BA.adS_levU GroupIso.Classical.P6bC2BA.adS_uU
  GroupIso.Classical.P6bC2BA.slG_le_detK0 GroupIso.Classical.P6bC2BA.gl_block_h1G
  GroupIso.Classical.P6bC2BA.levi_su GroupIso.Classical.P6bC2BA.radical_su
  GroupIso.Classical.P6bC2BA.su0_adj_h1
#assert_proved_modulo GroupIso.Classical.P6bC2BA.su_adjoint_h1_even
  [GroupIso.Classical.unitary_frame]
#assert_proved_modulo GroupIso.Classical.su_adjoint_h1
  [GroupIso.Classical.unitary_frame, GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd]

-- `family:binary-acyclic` is now proved from these three statements.
#assert_proved_modulo GroupIso.Classical.family_binary_acyclic
  [GroupIso.Classical.unitary_frame, GroupIso.Classical.unitary_h1_conj_invariant,
    GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd]

end GroupIso.Verification
