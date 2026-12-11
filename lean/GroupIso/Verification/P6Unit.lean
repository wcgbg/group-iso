import GroupIso.Classical.OddWhole.Unitary
import GroupIso.Verification.Audit

/-!
# Audit of step P6, key `Unit`: special unitary factors of `family:odd-whole-hom`

`GroupIso.Classical.odd_whole_hom_unitary` (`family:odd-whole-hom`,
`Classical/OddWhole/Unitary.lean`) is proved, following the paper's parabolic argument
(namespace `GroupIso.Classical.P6Unit`):

* the Witt basis (`unitary_witt_basis`), the index of the parabolic (`unitary_parabolic_index`),
  the change of basis and the glue;
* the Levi step `unitary_levi_h1` (`OddWhole/UnitaryLevi*.lean`), from the hypothesis `hgl`
  (`family:finite-gl` (i));
* the two radical steps (`OddWhole/UnitaryRad*.lean`): `unitary_radical_center` (`family:odd-whole-hom`), the matching calculation on the center `u(0, B)` of the radical, and
  `unitary_radical_odd` (`family:odd-whole-hom`), the radical calculation on the elements
  `u(X, 0)`.

No cited axiom is used. The hypotheses `hgen` (`family:unitary-coordinate-generators`) and
`hperf` of the target are not used; a third unused hypothesis, `htv` ([Taylor92, Thms 10.20,
10.23]), was dropped in wave 23 (key `Clean`). No new cited axiom on `GroupIso.headline`.
-/

namespace GroupIso.Verification

-- The target and the radical steps.
#assert_proved GroupIso.Classical.odd_whole_hom_unitary
  GroupIso.Classical.P6Unit.unitary_radical_center GroupIso.Classical.P6Unit.unitary_radical_odd
  GroupIso.Classical.P6Unit.radCenter_pair_nat GroupIso.Classical.P6Unit.radCenter_vec_nat
  GroupIso.Classical.P6Unit.radOdd_pair_nat GroupIso.Classical.P6Unit.radOdd_vec_nat

-- Additive equivariant maps (`UnitaryRadHom.lean`).
#assert_proved GroupIso.Classical.P6Unit.card_eq_pow_log GroupIso.Classical.P6Unit.pow_pow_log
  GroupIso.Classical.P6Unit.iterateFrobenius_log
  GroupIso.Classical.P6Unit.iterateFrobenius_comp_apply
  GroupIso.Classical.P6Unit.iterateFrobenius_mod
  GroupIso.Classical.P6Unit.iterateFrobenius_eq_of_mod GroupIso.Classical.P6Unit.glTwistF_self
  GroupIso.Classical.P6Unit.map_natCast_smul GroupIso.Classical.P6Unit.exists_semilinear_decomp
  GroupIso.Classical.P6Unit.exists_skew GroupIso.Classical.P6Unit.cT_sandwich
  GroupIso.Classical.P6Unit.map_sandwich GroupIso.Classical.P6Unit.antiherm_components
  GroupIso.Classical.P6Unit.mat_triv_hom_zero GroupIso.Classical.P6Unit.mat_dual_hom_zero
  GroupIso.Classical.P6Unit.mat_hom_classify2 GroupIso.Classical.P6Unit.vec_hom_classify
  GroupIso.Classical.P6Unit.sandLin_apply GroupIso.Classical.P6Unit.antiherm_triv_zero
  GroupIso.Classical.P6Unit.antiherm_dual_zero GroupIso.Classical.P6Unit.antiherm_nat
  GroupIso.Classical.P6Unit.vec_nat

-- Block calculus and cocycle identities (`UnitaryRadBlk.lean`).
#assert_proved GroupIso.Classical.P6Unit.eq_blk3 GroupIso.Classical.P6Unit.blk3_transpose
  GroupIso.Classical.P6Unit.blk3_map GroupIso.Classical.P6Unit.blk3_add
  GroupIso.Classical.P6Unit.blk3_sub GroupIso.Classical.P6Unit.levi_sandwich
  GroupIso.Classical.P6Unit.center_sandwich GroupIso.Classical.P6Unit.rad_sandwich
  GroupIso.Classical.P6Unit.eq_vec3 GroupIso.Classical.P6Unit.levi_mulVec
  GroupIso.Classical.P6Unit.center_mulVec GroupIso.Classical.P6Unit.rad_mulVec
  GroupIso.Classical.P6Unit.map_zero_frob GroupIso.Classical.P6Unit.map_one_frob
  GroupIso.Classical.P6Unit.tdI_levi GroupIso.Classical.P6Unit.tdI_center
  GroupIso.Classical.P6Unit.tdI_rad GroupIso.Classical.P6Unit.cT_mul_cT_inv
  GroupIso.Classical.P6Unit.cT_mul_cT_inv' GroupIso.Classical.P6Unit.centerMat_mul
  GroupIso.Classical.P6Unit.leviMat_centerMat GroupIso.Classical.P6Unit.centerMat_radMat
  GroupIso.Classical.P6Unit.leviMat_radMat GroupIso.Classical.P6Unit.radMat_mul_radMat
  GroupIso.Classical.P6Unit.radMat_param_antiherm GroupIso.Classical.P6Unit.coc_one
  GroupIso.Classical.P6Unit.coc_conj GroupIso.Classical.P6Unit.coc_intertwine
  GroupIso.Classical.P6Unit.centerGL_mem_parab GroupIso.Classical.P6Unit.radGL_mem_parab
  GroupIso.Classical.P6Unit.leviHom_mem_leviSub GroupIso.Classical.P6Unit.coc_center_add
  GroupIso.Classical.P6Unit.coc_center_levi GroupIso.Classical.P6Unit.coc_rad_add
  GroupIso.Classical.P6Unit.coc_rad_center GroupIso.Classical.P6Unit.coc_rad_levi

-- Natural modules and form identifications (`UnitaryRadNat.lean`, `UnitaryRadical.lean`).
#assert_proved GroupIso.Classical.P6Unit.slG_le_detK0 GroupIso.Classical.P6Unit.neg_one_mem_detK0
  GroupIso.Classical.P6Unit.eq_zero_of_eq_neg' GroupIso.Classical.P6Unit.cT_neg_one
  GroupIso.Classical.P6Unit.coe_neg_one_GL
  GroupIso.Classical.P6Unit.map_frob_neg_one
  GroupIso.Classical.P6Unit.tdI_eps GroupIso.Classical.P6Unit.map_smul_one_frob
  GroupIso.Classical.P6Unit.cT_inv_map GroupIso.Classical.P6Unit.cT_inv_map_mul
  GroupIso.Classical.P6Unit.two_ne_zero_of_odd GroupIso.Classical.P6Unit.mul_colMat
  GroupIso.Classical.P6Unit.colMat_add GroupIso.Classical.P6Unit.eq_sum_colMat
  GroupIso.Classical.P6Unit.add_even_zero GroupIso.Classical.P6Unit.mat_col_nat
  GroupIso.Classical.P6Unit.centerSet_subset_parab GroupIso.Classical.P6Unit.radXSet_subset_parab
  GroupIso.Classical.P6Unit.cocOn_equiv GroupIso.Classical.P6Unit.radCenterProp_of_equiv
  GroupIso.Classical.P6Unit.radOddProp_of_equiv GroupIso.Classical.P6Unit.sandwich_conj
  GroupIso.Classical.P6Unit.tdI_true_conj GroupIso.Classical.P6Unit.tdI_conj_nat
  GroupIso.Classical.P6Unit.stdJ_mul_inv GroupIso.Classical.P6Unit.inv_mul_stdJ

-- Main proved steps.
#assert_proved GroupIso.Classical.P6Unit.unitary_witt_basis
  GroupIso.Classical.P6Unit.unitary_parabolic_index GroupIso.Classical.P6Unit.allH1_conj
  GroupIso.Classical.P6Unit.factorH1_of_allH1 GroupIso.Classical.P6Unit.allH1_parab
  GroupIso.Classical.P6Unit.h1Zero_parab_of GroupIso.Classical.P6Unit.allH1_of_relIndex
  GroupIso.Classical.P6Unit.h1Zero_of_relIndex GroupIso.Classical.P6Unit.h1Zero_of_finiteIndex
  GroupIso.Classical.P6Unit.parab_le_suI

-- The Levi step.
#assert_proved GroupIso.Classical.P6Unit.unitary_levi_h1 GroupIso.Classical.P6Unit.exists_frob_eq
  GroupIso.Classical.P6Unit.h1Zero_of_split GroupIso.Classical.P6Unit.h1Zero_of_pi
  GroupIso.Classical.P6Unit.h1Zero_tsRep_rows GroupIso.Classical.P6Unit.h1Zero_tsRep_cols
  GroupIso.Classical.P6Unit.h1Zero_vec_split GroupIso.Classical.P6Unit.h1Zero_tsRep_one_right
  GroupIso.Classical.P6Unit.h1Zero_tsRep_one_left GroupIso.Classical.P6Unit.h1Zero_vRep_one
  GroupIso.Classical.P6Unit.h1Zero_gl_pair GroupIso.Classical.P6Unit.h1Zero_gl_vec
  GroupIso.Classical.P6Unit.h1Zero_gl_triv

-- Helpers.
#assert_proved GroupIso.Classical.P6Unit.cT_mul GroupIso.Classical.P6Unit.cT_one
  GroupIso.Classical.P6Unit.cT_zero GroupIso.Classical.P6Unit.cT_add
  GroupIso.Classical.P6Unit.cT_neg GroupIso.Classical.P6Unit.cT_sub
  GroupIso.Classical.P6Unit.cT_smul GroupIso.Classical.P6Unit.cT_cT
  GroupIso.Classical.P6Unit.mem_suI GroupIso.Classical.P6Unit.tdI_true_val
  GroupIso.Classical.P6Unit.h1Zero_of_equiv GroupIso.Classical.P6Unit.h1Zero_comp_iff
  GroupIso.Classical.P6Unit.cocOn_eq_zero_of_closure GroupIso.Classical.P6Unit.conj_mul_conj
  GroupIso.Classical.P6Unit.card_eq_of_inv GroupIso.Classical.P6Unit.det_conj_rect
  GroupIso.Classical.P6Unit.conjGL_mem GroupIso.Classical.P6Unit.cT_inv_conj
  GroupIso.Classical.P6Unit.map_frob_mul GroupIso.Classical.P6Unit.map_frob_one
  GroupIso.Classical.P6Unit.slotT_mul GroupIso.Classical.P6Unit.slotT'_mul
  GroupIso.Classical.P6Unit.tdI_conjGL GroupIso.Classical.P6Unit.suI_eq_suG
  GroupIso.Classical.P6Unit.tdI_eq_twistDualHom GroupIso.Classical.P6Unit.blk3_mul
  GroupIso.Classical.P6Unit.blk3_one GroupIso.Classical.P6Unit.blk3_ext
  GroupIso.Classical.P6Unit.cT_blk3 GroupIso.Classical.P6Unit.det_blk3_upper
  GroupIso.Classical.P6Unit.leviMat_mul GroupIso.Classical.P6Unit.leviMat_one
  GroupIso.Classical.P6Unit.leviSub_le_parab GroupIso.Classical.P6Unit.radSet_subset_parab
  GroupIso.Classical.P6Unit.radMat_zero_left GroupIso.Classical.P6Unit.centerSet_subset_radSet
  GroupIso.Classical.P6Unit.radXSet_subset_radSet GroupIso.Classical.P6Unit.radMat_decomp
  GroupIso.Classical.P6Unit.radMat_mul_neg GroupIso.Classical.P6Unit.centerMat_mul_neg
  GroupIso.Classical.P6Unit.det_cT GroupIso.Classical.P6Unit.cT_inv_of_cT
  GroupIso.Classical.P6Unit.leviHom_mem_suI GroupIso.Classical.P6Unit.leviSub_le_suI
  GroupIso.Classical.P6Unit.radSet_subset_suI GroupIso.Classical.P6Unit.cT_mulVec_left
  GroupIso.Classical.P6Unit.hform_mulVec GroupIso.Classical.P6Unit.cTmul_apply
  GroupIso.Classical.P6Unit.hform_symm GroupIso.Classical.P6Unit.hform_add_right
  GroupIso.Classical.P6Unit.hform_smul_right GroupIso.Classical.P6Unit.hform_add_left
  GroupIso.Classical.P6Unit.hform_smul_left GroupIso.Classical.P6Unit.cT_fromCols
  GroupIso.Classical.P6Unit.radCMat_mul GroupIso.Classical.P6Unit.radSet_subset_radSub
  GroupIso.Classical.P6Unit.radSub_pow_p GroupIso.Classical.P6Unit.radSub_isPGroup
  GroupIso.Classical.P6Unit.blk3_eta GroupIso.Classical.P6Unit.blk3_inj
  GroupIso.Classical.P6Unit.blk3_zero GroupIso.Classical.P6Unit.blk3_mulVec
  GroupIso.Classical.P6Unit.eLin_injective GroupIso.Classical.P6Unit.finrank_Esub
  GroupIso.Classical.P6Unit.mem_Esub GroupIso.Classical.P6Unit.eVec_mem
  GroupIso.Classical.P6Unit.single_mulVec' GroupIso.Classical.P6Unit.cT_single
  GroupIso.Classical.P6Unit.eVec_single GroupIso.Classical.P6Unit.eq_Esub_of_stable
  GroupIso.Classical.P6Unit.stab_blocks GroupIso.Classical.P6Unit.aniso_pow_p
  GroupIso.Classical.P6Unit.cocOn_sub_cob

end GroupIso.Verification
