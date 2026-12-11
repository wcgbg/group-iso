import GroupIso.Classical.OddWhole.Orthogonal
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 of Phase 2, key `Orth`: `GroupIso.Classical.odd_whole_hom_orthogonal`
(`family:odd-whole-hom` for orthogonal factors, `family:odd-whole-hom`), in
`GroupIso/Classical/OddWhole/Orth*.lean`. The target is proved, with no cited axiom. -/

namespace GroupIso.Verification

-- `OrthBase.lean`: Cocycle glue, duals and change of basis.
#assert_proved GroupIso.Classical.P6Orth.h1Zero_of_mulEquiv GroupIso.Classical.P6Orth.cocycle_one
  GroupIso.Classical.P6Orth.zeroSub GroupIso.Classical.P6Orth.affCocycle_sub_coboundary
  GroupIso.Classical.P6Orth.cocycle_glue GroupIso.Classical.P6Orth.h1Zero_matPairRep_conj
  GroupIso.Classical.P6Orth.h1Zero_matRep_conj GroupIso.Classical.P6Orth.polarGL
  GroupIso.Classical.P6Orth.polarGL_coe GroupIso.Classical.P6Orth.twistDual_eq_conj
  GroupIso.Classical.P6Orth.orth_dual_reduce GroupIso.Classical.P6Orth.compGL
  GroupIso.Classical.P6Orth.compGL_apply GroupIso.Classical.P6Orth.mem_oG_compGL_iff
  GroupIso.Classical.P6Orth.oG_compGL GroupIso.Classical.P6Orth.omegaG_compGL
  GroupIso.Classical.P6Orth.conj_mem_omegaG_compGL
  GroupIso.Classical.P6Orth.conj_mem_omegaG_of_compGL GroupIso.Classical.P6Orth.omegaConj
  GroupIso.Classical.P6Orth.omegaConj_coe GroupIso.Classical.P6Orth.conj_sandwich
  GroupIso.Classical.P6Orth.orth_basis_change

-- `OrthBlock.lean`: Block calculus for `V = E ⊕ E^∨ ⊕ Z`.
#assert_proved GroupIso.Classical.P6Orth.Blk GroupIso.Classical.P6Orth.bd
  GroupIso.Classical.P6Orth.Blk.sum_eq GroupIso.Classical.P6Orth.blk GroupIso.Classical.P6Orth.vblk
  GroupIso.Classical.P6Orth.asm GroupIso.Classical.P6Orth.vasm GroupIso.Classical.P6Orth.blk_apply
  GroupIso.Classical.P6Orth.vblk_apply GroupIso.Classical.P6Orth.blk_asm
  GroupIso.Classical.P6Orth.vblk_vasm GroupIso.Classical.P6Orth.mat_ext
  GroupIso.Classical.P6Orth.mat_ext_iff GroupIso.Classical.P6Orth.vec_ext
  GroupIso.Classical.P6Orth.asm_blk GroupIso.Classical.P6Orth.sum_fin_n
  GroupIso.Classical.P6Orth.blk_mul GroupIso.Classical.P6Orth.vblk_mulVec
  GroupIso.Classical.P6Orth.blk_transpose GroupIso.Classical.P6Orth.blk_add
  GroupIso.Classical.P6Orth.blk_sub GroupIso.Classical.P6Orth.blk_neg
  GroupIso.Classical.P6Orth.blk_smul GroupIso.Classical.P6Orth.blk_zero
  GroupIso.Classical.P6Orth.blk_one_self GroupIso.Classical.P6Orth.blk_one_ne
  GroupIso.Classical.P6Orth.blk_one_EE GroupIso.Classical.P6Orth.blk_one_FF
  GroupIso.Classical.P6Orth.blk_one_ZZ GroupIso.Classical.P6Orth.blk_one_EF
  GroupIso.Classical.P6Orth.blk_one_EZ GroupIso.Classical.P6Orth.blk_one_FE
  GroupIso.Classical.P6Orth.blk_one_FZ GroupIso.Classical.P6Orth.blk_one_ZE
  GroupIso.Classical.P6Orth.blk_one_ZF GroupIso.Classical.P6Orth.blk_map
  GroupIso.Classical.P6Orth.vblk_add GroupIso.Classical.P6Orth.vblk_sub
  GroupIso.Classical.P6Orth.vblk_neg GroupIso.Classical.P6Orth.vblk_smul
  GroupIso.Classical.P6Orth.vblk_zero GroupIso.Classical.P6Orth.mk9 GroupIso.Classical.P6Orth.mk3
  GroupIso.Classical.P6Orth.blk_mk9_EE GroupIso.Classical.P6Orth.blk_mk9_EF
  GroupIso.Classical.P6Orth.blk_mk9_EZ GroupIso.Classical.P6Orth.blk_mk9_FE
  GroupIso.Classical.P6Orth.blk_mk9_FF GroupIso.Classical.P6Orth.blk_mk9_FZ
  GroupIso.Classical.P6Orth.blk_mk9_ZE GroupIso.Classical.P6Orth.blk_mk9_ZF
  GroupIso.Classical.P6Orth.blk_mk9_ZZ GroupIso.Classical.P6Orth.vblk_mk3_E
  GroupIso.Classical.P6Orth.vblk_mk3_F GroupIso.Classical.P6Orth.vblk_mk3_Z
  GroupIso.Classical.P6Orth.eq_mk9 GroupIso.Classical.P6Orth.eq_mk3
  GroupIso.Classical.P6Orth.mk9_inj GroupIso.Classical.P6Orth.mk9_mul
  GroupIso.Classical.P6Orth.mk9_mulVec GroupIso.Classical.P6Orth.mk9_transpose
  GroupIso.Classical.P6Orth.mk9_map GroupIso.Classical.P6Orth.mk9_add
  GroupIso.Classical.P6Orth.mk9_sub GroupIso.Classical.P6Orth.mk9_smul
  GroupIso.Classical.P6Orth.mk9_one GroupIso.Classical.P6Orth.mk9_zero
  GroupIso.Classical.P6Orth.mk3_add GroupIso.Classical.P6Orth.mk3_sub
  GroupIso.Classical.P6Orth.mk3_smul GroupIso.Classical.P6Orth.mk3_inj

-- `OrthStd.lean`: Standard elements and their membership in `Ω(Q)`.
#assert_proved GroupIso.Classical.P6Orth.polar_eq_dot GroupIso.Classical.P6Orth.mem_oG_of_gram
  GroupIso.Classical.P6Orth.conj_mem_omegaG GroupIso.Classical.P6Orth.commutator_mem_omegaG
  GroupIso.Classical.P6Orth.diagGL GroupIso.Classical.P6Orth.diagGL_coe
  GroupIso.Classical.P6Orth.diagGL_inv_coe GroupIso.Classical.P6Orth.permGL
  GroupIso.Classical.P6Orth.tGL GroupIso.Classical.P6Orth.diag_transvection_diag
  GroupIso.Classical.P6Orth.permMatrix_apply' GroupIso.Classical.P6Orth.perm_diag_perm
  GroupIso.Classical.P6Orth.tGL_mem_commutator GroupIso.Classical.P6Orth.diag2_mem_commutator
  GroupIso.Classical.P6Orth.slG_le_commutator GroupIso.Classical.P6Orth.stdB
  GroupIso.Classical.P6Orth.leviM GroupIso.Classical.P6Orth.leviM_one
  GroupIso.Classical.P6Orth.leviM_mul GroupIso.Classical.P6Orth.leviGL
  GroupIso.Classical.P6Orth.leviGL_coe GroupIso.Classical.P6Orth.radM
  GroupIso.Classical.P6Orth.oradM GroupIso.Classical.P6Orth.sM GroupIso.Classical.P6Orth.wM
  GroupIso.Classical.P6Orth.radM_mul GroupIso.Classical.P6Orth.oradM_mul
  GroupIso.Classical.P6Orth.radM_zero GroupIso.Classical.P6Orth.oradM_zero
  GroupIso.Classical.P6Orth.sM_mul_sM GroupIso.Classical.P6Orth.radGL
  GroupIso.Classical.P6Orth.oradGL GroupIso.Classical.P6Orth.radGL_coe
  GroupIso.Classical.P6Orth.oradGL_coe GroupIso.Classical.P6Orth.radGL_mul
  GroupIso.Classical.P6Orth.oradGL_mul GroupIso.Classical.P6Orth.sGL GroupIso.Classical.P6Orth.wGL
  GroupIso.Classical.P6Orth.wGL_coe GroupIso.Classical.P6Orth.leviM_iso
  GroupIso.Classical.P6Orth.radM_iso GroupIso.Classical.P6Orth.sM_iso
  GroupIso.Classical.P6Orth.oradM_eq_conj GroupIso.Classical.P6Orth.wM_iso
  GroupIso.Classical.P6Orth.signGL GroupIso.Classical.P6Orth.signGL_inv
  GroupIso.Classical.P6Orth.levi_conj_rad GroupIso.Classical.P6Orth.leviGL_mem_oG
  GroupIso.Classical.P6Orth.radGL_mem_oG GroupIso.Classical.P6Orth.sGL_mem_oG
  GroupIso.Classical.P6Orth.oradGL_eq_conj GroupIso.Classical.P6Orth.oradGL_mem_oG
  GroupIso.Classical.P6Orth.leviGL_mem_omegaG GroupIso.Classical.P6Orth.radGL_inv
  GroupIso.Classical.P6Orth.radGL_zero_mul GroupIso.Classical.P6Orth.radGL_zero_zero
  GroupIso.Classical.P6Orth.rad_comm_levi GroupIso.Classical.P6Orth.rad_comm_t
  GroupIso.Classical.P6Orth.sum_sign_conj GroupIso.Classical.P6Orth.rad_zero_mem
  GroupIso.Classical.P6Orth.radGL_mem_omegaG GroupIso.Classical.P6Orth.oradGL_mem_omegaG
  GroupIso.Classical.P6Orth.wGL_mem_omegaG GroupIso.Classical.P6Orth.JGL
  GroupIso.Classical.P6Orth.dualHom_mem_slG GroupIso.Classical.P6Orth.conj_mem_slG
  GroupIso.Classical.P6Orth.wGL_conj_levi GroupIso.Classical.P6Orth.wGL_mul_self
  GroupIso.Classical.P6Orth.neg_one_mem_slG

-- `OrthSteps.lean`: Subgroups of the proof.
#assert_proved GroupIso.Classical.P6Orth.pairRep GroupIso.Classical.P6Orth.natRep
  GroupIso.Classical.P6Orth.leviSub GroupIso.Classical.P6Orth.radSet GroupIso.Classical.P6Orth.wΩ

-- `OrthWitt.lean`: Standard coordinates.
#assert_proved GroupIso.Classical.P6Orth.polarMat_transpose
  GroupIso.Classical.P6Orth.polarMat_compGL GroupIso.Classical.P6Orth.transpose_mul_mul_apply
  GroupIso.Classical.P6Orth.std_of_families GroupIso.Classical.P6Orth.orth_exists_std

-- `OrthLevi.lean`: Normalization on the Levi.
#assert_proved GroupIso.Classical.P6Orth.cols_coboundary GroupIso.Classical.P6Orth.rows_coboundary
  GroupIso.Classical.P6Orth.pair_coboundary GroupIso.Classical.P6Orth.triv_coboundary
  GroupIso.Classical.P6Orth.sl_hom_zero GroupIso.Classical.P6Orth.twist_leviGL
  GroupIso.Classical.P6Orth.levi_sandwich GroupIso.Classical.P6Orth.levi_mulVec
  GroupIso.Classical.P6Orth.pairRep_apply GroupIso.Classical.P6Orth.natRep_apply
  GroupIso.Classical.P6Orth.slA GroupIso.Classical.P6Orth.slA_false
  GroupIso.Classical.P6Orth.slA_true GroupIso.Classical.P6Orth.std_levi_pair
  GroupIso.Classical.P6Orth.std_levi_nat

-- `OrthGen.lean`: Generation.
#assert_proved GroupIso.Classical.P6Orth.dot_mk3 GroupIso.Classical.P6Orth.polar_std
  GroupIso.Classical.P6Orth.transvGL GroupIso.Classical.P6Orth.transvGL_mem_slG
  GroupIso.Classical.P6Orth.Q_half GroupIso.Classical.P6Orth.siegel_E
  GroupIso.Classical.P6Orth.polar_oG GroupIso.Classical.P6Orth.siegel_conj
  GroupIso.Classical.P6Orth.genSet GroupIso.Classical.P6Orth.genO GroupIso.Classical.P6Orth.Q_mk3
  GroupIso.Classical.P6Orth.radM_mk3 GroupIso.Classical.P6Orth.oradM_mk3
  GroupIso.Classical.P6Orth.rad_mem_genO GroupIso.Classical.P6Orth.orad_mem_genO
  GroupIso.Classical.P6Orth.exists_dot_one GroupIso.Classical.P6Orth.moveA'
  GroupIso.Classical.P6Orth.moveA GroupIso.Classical.P6Orth.moveB
  GroupIso.Classical.P6Orth.exists_perp GroupIso.Classical.P6Orth.moveC
  GroupIso.Classical.P6Orth.move_to_E GroupIso.Classical.P6Orth.std_generation

-- `OrthCore.lean`: Assembly.
#assert_proved GroupIso.Classical.P6Orth.exists_J GroupIso.Classical.P6Orth.glue_group
  GroupIso.Classical.P6Orth.siegel_compGL GroupIso.Classical.P6Orth.hsiegel_compGL
  GroupIso.Classical.P6Orth.orth_std_h1 GroupIso.Classical.P6Orth.orth_factor_h1

-- `OrthHom.lean`: Additive equivariant maps of `SL_m(K)`.
#assert_proved GroupIso.Classical.P6Orth.tGL_mem_slG GroupIso.Classical.P6Orth.twist_tGL
  GroupIso.Classical.P6Orth.twist_tGL_inv GroupIso.Classical.P6Orth.exists_third
  GroupIso.Classical.P6Orth.hom_dual GroupIso.Classical.P6Orth.hom_nat
  GroupIso.Classical.P6Orth.diag_two_mem_slG GroupIso.Classical.P6Orth.alt_invariant_zero

-- `OrthRadNat.lean`: The radical step for the basic modules.
#assert_proved GroupIso.Classical.P6Orth.cocycle_conj GroupIso.Classical.P6Orth.twist_radGL
  GroupIso.Classical.P6Orth.twist_wGL GroupIso.Classical.P6Orth.twist_neg_one
  GroupIso.Classical.P6Orth.conj_valid GroupIso.Classical.P6Orth.half_valid
  GroupIso.Classical.P6Orth.mul_valid GroupIso.Classical.P6Orth.vecMulVec_mulVec_right
  GroupIso.Classical.P6Orth.eq_sum_rows GroupIso.Classical.P6Orth.alt_valid
  GroupIso.Classical.P6Orth.std_radical_nat

-- `OrthAlt.lean`: Additive equivariant maps on alternating matrices.
#assert_proved GroupIso.Classical.P6Orth.altE GroupIso.Classical.P6Orth.altE_apply
  GroupIso.Classical.P6Orth.altE_transpose GroupIso.Classical.P6Orth.smul_altE_transpose
  GroupIso.Classical.P6Orth.altE_swap GroupIso.Classical.P6Orth.altE_self
  GroupIso.Classical.P6Orth.altE_map GroupIso.Classical.P6Orth.smul_altE_map
  GroupIso.Classical.P6Orth.alt_zero_of_elem GroupIso.Classical.P6Orth.transvection_transpose'
  GroupIso.Classical.P6Orth.transvection_congr_apply GroupIso.Classical.P6Orth.transvection_altE
  GroupIso.Classical.P6Orth.transvection_fix_altE GroupIso.Classical.P6Orth.transvection_fix_altE'
  GroupIso.Classical.P6Orth.alt_elem_of_one GroupIso.Classical.P6Orth.transvection_conj_apply
  GroupIso.Classical.P6Orth.transvection_dual_apply GroupIso.Classical.P6Orth.exists_fifth
  GroupIso.Classical.P6Orth.stab_EE GroupIso.Classical.P6Orth.stab_EF
  GroupIso.Classical.P6Orth.stab_FF GroupIso.Classical.P6Orth.diagonal_altE
  GroupIso.Classical.P6Orth.altE_mul_eq_zero GroupIso.Classical.P6Orth.transvection_map
  GroupIso.Classical.P6Orth.alt_hom_FF GroupIso.Classical.P6Orth.alt_hom_EF
  GroupIso.Classical.P6Orth.alt_hom_EE

-- `OrthCentre.lean`: The cocycle on the centre of the radical.
#assert_proved GroupIso.Classical.P6Orth.zsand GroupIso.Classical.P6Orth.osand
  GroupIso.Classical.P6Orth.wsand GroupIso.Classical.P6Orth.mat_eq_zero_of_eq_neg
  GroupIso.Classical.P6Orth.dd GroupIso.Classical.P6Orth.dd_i GroupIso.Classical.P6Orth.dd_x
  GroupIso.Classical.P6Orth.dd_other GroupIso.Classical.P6Orth.dd_ne_zero
  GroupIso.Classical.P6Orth.dd_mem GroupIso.Classical.P6Orth.twist_diagGL
  GroupIso.Classical.P6Orth.twist_diagGL_inv GroupIso.Classical.P6Orth.centre_form

-- `OrthChi.lean`: The cocycle on the radical outside its centre.
#assert_proved GroupIso.Classical.P6Orth.rad_sand_shape GroupIso.Classical.P6Orth.hom_cols
  GroupIso.Classical.P6Orth.single_sandwich GroupIso.Classical.P6Orth.single_one_map
  GroupIso.Classical.P6Orth.even_additive_zero GroupIso.Classical.P6Orth.chi_form

-- `OrthRadPair.lean`: The radical step for the two-sided modules.
#assert_proved GroupIso.Classical.P6Orth.wGL_conj_rad GroupIso.Classical.P6Orth.wconj_valid
  GroupIso.Classical.P6Orth.twist_oradGL GroupIso.Classical.P6Orth.std_radical_pair

-- The target.
#assert_proved GroupIso.Classical.odd_whole_hom_orthogonal

end GroupIso.Verification
