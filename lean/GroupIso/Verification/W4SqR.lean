import GroupIso.Classical.CharTwo.Density
import GroupIso.Classical.CharTwo.Squares
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4 of Phase 2, key `SqR`: the Levi composition-disjointness steps of
Appendix C.4 (`family:general-linear-symplectic-unitary-tensor-squares`, `family:su-square`, `family:orthogonal-density`), with helpers in
`GroupIso/Classical/W4SqR/`. `leviGrade_compDisjoint` (hence `family:orthogonal-density`),
`sp_square_commutant_le_of_cited` (hence the first assertion of `family:sp-square` and
`family:sp-injectives`) and `su_square_contains_sl` are proved; `family:su-square` is reduced to
`family_derived_transfer` (another target). Cited axioms used: `steinberg_leviSquare_disjoint` (for
`SL(U)` in `leviGrade_compDisjoint`, where the paper cites [SteinbergLectures, Thms 41, 43]); no new
axiom. -/

namespace GroupIso.Verification

-- `W4SqR/CompDisj.lean`: the calculus of composition-disjointness.
#assert_proved GroupIso.W4SqR.subquotIso_trans GroupIso.W4SqR.subquotIso_symm
  GroupIso.W4SqR.compDisjoint_symm GroupIso.W4SqR.compDisjoint_mono_left
  GroupIso.W4SqR.compDisjoint_mono_right GroupIso.W4SqR.compDisjoint_bot_left
  GroupIso.W4SqR.simpleSubquot_inf GroupIso.W4SqR.simpleSubquot_map
  GroupIso.W4SqR.compDisjoint_map_left GroupIso.W4SqR.compDisjoint_map_right
  GroupIso.W4SqR.compDisjoint_split_left GroupIso.W4SqR.compDisjoint_split_right
  GroupIso.W4SqR.compDisjoint_sum_idem_left GroupIso.W4SqR.compDisjoint_sum_idem
  GroupIso.W4SqR.exists_simpleSubquot_top GroupIso.W4SqR.compDisjoint_of_comp
  GroupIso.W4SqR.compDisjoint_trivial_right GroupIso.W4SqR.aeval_restrict_apply
  GroupIso.W4SqR.exists_coprime_aeval

-- `W4SqR/LeviBlocks.lean`: blocks of the tensor square.
#assert_proved GroupIso.W4SqR.biMap_injective GroupIso.W4SqR.range_biMap_proj
  GroupIso.W4SqR.biMap_equivariant GroupIso.W4SqR.block_compDisjoint
  GroupIso.W4SqR.rectRep_transpose_right GroupIso.W4SqR.rectRep_transpose_left
  GroupIso.W4SqR.rectRep_cols GroupIso.W4SqR.rectRep_multiplicity
  GroupIso.W4SqR.rectRep_one_left GroupIso.W4SqR.matRep_compDisjoint_trivial
  GroupIso.W4SqR.compDisjoint_left_mul GroupIso.W4SqR.compDisjoint_right_mul
  GroupIso.W4SqR.sl_transv GroupIso.W4SqR.sl_dual_transv

-- `W4SqR/OrthCoords.lean`, `OrthLevi.lean`, `OrthMain.lean`: the orthogonal Levi grades.
#assert_proved GroupIso.W4SqR.exists_proj_coords GroupIso.W4SqR.exists_zero_three
  GroupIso.W4SqR.orth_coords GroupIso.W4SqR.leviHom_mem_omegaG GroupIso.W4SqR.torus_elt
  GroupIso.W4SqR.orthCoords_k_ne_one GroupIso.W4SqR.sep_right_block
  GroupIso.W4SqR.sep_left_block GroupIso.W4SqR.orth_leviGrade

-- `W4SqR/BaseChange.lean`, `SpLevi.lean`, `SpSquare.lean`: the symplectic square.
#assert_proved GroupIso.W4SqR.bcE_mul GroupIso.W4SqR.bcE_biMap GroupIso.W4SqR.bcE_transpose
  GroupIso.W4SqR.mem_of_bcE_mem_span GroupIso.W4SqR.exists_spCoords
  GroupIso.W4SqR.spLeviMat_mem GroupIso.W4SqR.sp_levi_proj_mem GroupIso.W4SqR.radical_parts
  GroupIso.W4SqR.rad_mem GroupIso.W4SqR.gen_mem GroupIso.W4SqR.yOp_eq_brauer
  GroupIso.W4SqR.bcE_brauer GroupIso.W4SqR.sp_commutant_le

-- `W4SqR/UCoords.lean`: hyperbolic coordinates for a Hermitian form in characteristic 2.
#assert_proved GroupIso.W4SqR.ct GroupIso.W4SqR.ct_apply GroupIso.W4SqR.ct_mul
  GroupIso.W4SqR.ct_add GroupIso.W4SqR.ct_zero GroupIso.W4SqR.ct_one GroupIso.W4SqR.ct_smul
  GroupIso.W4SqR.ct_ct GroupIso.W4SqR.UCoords GroupIso.W4SqR.UCoords.ctQa_H
  GroupIso.W4SqR.UCoords.ctQb_H GroupIso.W4SqR.UCoords.ctQz_H GroupIso.W4SqR.UCoords.H_Qa
  GroupIso.W4SqR.UCoords.H_Qb GroupIso.W4SqR.UCoords.H_Qz GroupIso.W4SqR.mkU
  GroupIso.W4SqR.mkU_coe GroupIso.W4SqR.UCoords.blk GroupIso.W4SqR.UCoords.blk_mul
  GroupIso.W4SqR.UCoords.blk_one GroupIso.W4SqR.UCoords.blk_Qa GroupIso.W4SqR.UCoords.blk_Qb
  GroupIso.W4SqR.UCoords.blk_Qz GroupIso.W4SqR.UCoords.Pa_blk GroupIso.W4SqR.UCoords.Pb_blk
  GroupIso.W4SqR.UCoords.Pz_blk GroupIso.W4SqR.UCoords.blk_unitary GroupIso.W4SqR.colM
  GroupIso.W4SqR.zCol GroupIso.W4SqR.colM_mul GroupIso.W4SqR.colM_mul_zCol
  GroupIso.W4SqR.zCol_mul_colM GroupIso.W4SqR.zCol_mul_zCol GroupIso.W4SqR.colM_sum
  GroupIso.W4SqR.ct_colMT GroupIso.W4SqR.ct_zColT GroupIso.W4SqR.reidx_mul
  GroupIso.W4SqR.sub_mul_sub GroupIso.W4SqR.sub_mul_sub_l GroupIso.W4SqR.sub3
  GroupIso.W4SqR.reidx_mul' GroupIso.W4SqR.ct_reidx GroupIso.W4SqR.exists_uCoords

-- `W4SqR/ULevi.lean`: the Levi `GL(m, K) × U_1`, the class projectors and the Levi torus.
#assert_proved GroupIso.W4SqR.compDisjoint_of_scalar GroupIso.W4SqR.normOne
  GroupIso.W4SqR.mem_normOne GroupIso.W4SqR.rZ GroupIso.W4SqR.rZ_coe GroupIso.W4SqR.twist_coe
  GroupIso.W4SqR.leviMat GroupIso.W4SqR.uLeviMat_mul GroupIso.W4SqR.uLeviMat_one
  GroupIso.W4SqR.uLeviMat_unitary GroupIso.W4SqR.leviU GroupIso.W4SqR.wE GroupIso.W4SqR.wZ
  GroupIso.W4SqR.ukey GroupIso.W4SqR.UCoords.pm GroupIso.W4SqR.UCoords.pm_mul
  GroupIso.W4SqR.UCoords.pm_sum GroupIso.W4SqR.UCoords.blk_pm GroupIso.W4SqR.pow_ne_pow_of_ne_one
  GroupIso.W4SqR.u_class_proj_mem GroupIso.W4SqR.sum_mem_of_fibres
  GroupIso.W4SqR.UCoords.blk_smul_one GroupIso.W4SqR.biMap_sum_smul GroupIso.W4SqR.u_torus_mem

-- `W4SqR/URoot.lean`: block unipotents and odd-dimensional root elements.
#assert_proved GroupIso.W4SqR.UCoords.swap GroupIso.W4SqR.UCoords.nm
  GroupIso.W4SqR.UCoords.one_nm_mul GroupIso.W4SqR.UCoords.blk_nm_blk
  GroupIso.W4SqR.UCoords.nm_unitary GroupIso.W4SqR.uMon GroupIso.W4SqR.mem_uMon_of_unitary
  GroupIso.W4SqR.ct_single GroupIso.W4SqR.mat_add_self' GroupIso.W4SqR.UCoords.swap_blk
  GroupIso.W4SqR.UCoords.up_mem GroupIso.W4SqR.UCoords.z_mem

-- `W4SqR/USquare.lean`, `SuSquare.lean`: generation of `SL_n` and the unitary square.
#assert_proved GroupIso.W4SqR.w_eq GroupIso.W4SqR.diag2n_eq GroupIso.W4SqR.comm_eq
  GroupIso.W4SqR.sl_mem_of_transvections GroupIso.W4SqR.mul_single_mul_apply
  GroupIso.W4SqR.UIdx GroupIso.W4SqR.UCoords.cM GroupIso.W4SqR.UCoords.cM'
  GroupIso.W4SqR.UCoords.cM'_cM GroupIso.W4SqR.UCoords.cM_cM' GroupIso.W4SqR.UCoords.gam
  GroupIso.W4SqR.UCoords.gam_transvection GroupIso.W4SqR.UCoords.sl_mem
  GroupIso.W4SqR.invol_eq_frob GroupIso.W4SqR.su_sl_le

-- The targets and what they complete.
#assert_proved GroupIso.Classical.leviGrade_compDisjoint GroupIso.Classical.wittGrade_mem_envAlg
  GroupIso.Classical.wittCochar_sq_mem GroupIso.Classical.family_orthogonal_density
#assert_proved GroupIso.Classical.sp_square_commutant_le_of_cited
  GroupIso.Classical.sp_square_envAlg_of_cited GroupIso.Classical.sp_square_envAlg
  GroupIso.Classical.family_sp_square GroupIso.Classical.family_sp_injectives
#assert_proved GroupIso.Classical.su_square_contains_sl
#assert_proved_modulo GroupIso.Classical.family_su_square
  [GroupIso.Classical.family_derived_transfer]

end GroupIso.Verification
