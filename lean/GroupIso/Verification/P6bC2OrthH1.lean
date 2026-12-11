import GroupIso.Classical.CharTwo.OrthH1
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 of Phase 2 (second wave), key `C2OrthH1`: the steps
`GroupIso.Classical.omegaStab_index_odd`, `omegaStab_h1_split` and `omegaStab_h1_nonsplit` of
`family:orthogonal-h1` (`family:first-cohomology-characteristic-two`), in `GroupIso/Classical/CharTwo/OrthH1.lean` with
helpers in `GroupIso/Classical/CharTwo/OrthH1/*.lean`. All three targets are proved. The only cited
axiom used is Witt's theorem `GroupIso.Cited.taylor92_witt_extension` ([Taylor92, Thm 7.4]), in
`omegaStab_index_odd` (through `P6bC2OrthH1.witt_conj`); the two cohomology steps use no cited
axiom. -/

namespace GroupIso.Verification

-- `OrthH1/Alt.lean`: Additive equivariant maps on alternating matrices and on `Y`.
#assert_proved GroupIso.Classical.P6bC2OrthH1.IsAlt GroupIso.Classical.P6bC2OrthH1.isAlt_zero
  GroupIso.Classical.P6bC2OrthH1.IsAlt.add GroupIso.Classical.P6bC2OrthH1.IsAlt.neg
  GroupIso.Classical.P6bC2OrthH1.IsAlt.sub GroupIso.Classical.P6bC2OrthH1.IsAlt.smul
  GroupIso.Classical.P6bC2OrthH1.isAlt_altE GroupIso.Classical.P6bC2OrthH1.isAlt_smul_altE
  GroupIso.Classical.P6bC2OrthH1.isAlt_sum GroupIso.Classical.P6bC2OrthH1.alt_decomp
  GroupIso.Classical.P6bC2OrthH1.congr_altE_diag GroupIso.Classical.P6bC2OrthH1.IsAlt.congr
  GroupIso.Classical.P6bC2OrthH1.IsAlt.map GroupIso.Classical.P6bC2OrthH1.alt_zero_of_elem'
  GroupIso.Classical.P6bC2OrthH1.alt_elem_of_one' GroupIso.Classical.P6bC2OrthH1.smul_altE_swap
  GroupIso.Classical.P6bC2OrthH1.transvection_fix_altE'' GroupIso.Classical.P6bC2OrthH1.fin_i₀_ne_j₀
  GroupIso.Classical.P6bC2OrthH1.alt_inv_zero GroupIso.Classical.P6bC2OrthH1.alt_hom_Ecols
  GroupIso.Classical.P6bC2OrthH1.alt_hom_Fcols
  GroupIso.Classical.P6bC2OrthH1.transvection_conj_scalar
  GroupIso.Classical.P6bC2OrthH1.eq_scalar_of_stab GroupIso.Classical.P6bC2OrthH1.alt_hom_EF'
  GroupIso.Classical.P6bC2OrthH1.alt_hom_FF' GroupIso.Classical.P6bC2OrthH1.alt_hom_EE'
  GroupIso.Classical.P6bC2OrthH1.single_mul_transvection_transpose_of_ne
  GroupIso.Classical.P6bC2OrthH1.single_mul_transvection_transpose_same
  GroupIso.Classical.P6bC2OrthH1.exists_ne_fin GroupIso.Classical.P6bC2OrthH1.y_zero_of_single
  GroupIso.Classical.P6bC2OrthH1.y_inv_zero GroupIso.Classical.P6bC2OrthH1.y_hom_EF
  GroupIso.Classical.P6bC2OrthH1.y_hom_EE

-- `OrthH1/Levi.lean`: `SL_m(K)` in the commutator subgroup; `family:finite-gl` (i) for `G`;
-- Levi normalization.
#assert_proved GroupIso.Classical.P6bC2OrthH1.single_mul_single_ne
  GroupIso.Classical.P6bC2OrthH1.ring_commutator_aux GroupIso.Classical.P6bC2OrthH1.tGL_commutator
  GroupIso.Classical.P6bC2OrthH1.tGL_mem_commutator'
  GroupIso.Classical.P6bC2OrthH1.slG_le_commutator' GroupIso.Classical.P6bC2OrthH1.gA
  GroupIso.Classical.P6bC2OrthH1.gA_false GroupIso.Classical.P6bC2OrthH1.gA_true
  GroupIso.Classical.P6bC2OrthH1.gl_tensor_h1 GroupIso.Classical.P6bC2OrthH1.levi_pair_coboundary
  GroupIso.Classical.P6bC2OrthH1.levi_nat_coboundary

-- `OrthH1/Radical.lean`: The radical condition; the cocycle on the centre and outside it.
#assert_proved GroupIso.Classical.P6bC2OrthH1.RadOK GroupIso.Classical.P6bC2OrthH1.alt_quad_zero
  GroupIso.Classical.P6bC2OrthH1.isAlt_of_quad GroupIso.Classical.P6bC2OrthH1.radOK_zero_iff
  GroupIso.Classical.P6bC2OrthH1.transpose_mulVec_dot GroupIso.Classical.P6bC2OrthH1.radOK_mul
  GroupIso.Classical.P6bC2OrthH1.radOK_conj GroupIso.Classical.P6bC2OrthH1.radOK_sub
  GroupIso.Classical.P6bC2OrthH1.exists_radOK GroupIso.Classical.P6bC2OrthH1.centre_form2
  GroupIso.Classical.P6bC2OrthH1.map_transpose_transvection GroupIso.Classical.P6bC2OrthH1.chi_form2

-- `OrthH1/Core.lean`: Vanishing on a subgroup with the structure of the parabolic.
#assert_proved GroupIso.Classical.P6bC2OrthH1.ParabolicData
  GroupIso.Classical.P6bC2OrthH1.twist_eq_of_frob GroupIso.Classical.P6bC2OrthH1.core_pair
  GroupIso.Classical.P6bC2OrthH1.rad_mulVec GroupIso.Classical.P6bC2OrthH1.alt_hom_Evec
  GroupIso.Classical.P6bC2OrthH1.alt_hom_Fvec GroupIso.Classical.P6bC2OrthH1.centre_nat2
  GroupIso.Classical.P6bC2OrthH1.chi_nat2 GroupIso.Classical.P6bC2OrthH1.core_nat

-- `OrthH1/Std.lean`: Standard coordinates, membership in `Ω(Q)`, the stabilizer of `E`, its
-- kernel on `Z`.
#assert_proved GroupIso.Classical.P6bC2OrthH1.IsStdForm GroupIso.Classical.P6bC2OrthH1.stdE
  GroupIso.Classical.P6bC2OrthH1.mem_stdE GroupIso.Classical.P6bC2OrthH1.mk3_mem_stdE
  GroupIso.Classical.P6bC2OrthH1.std_mk3 GroupIso.Classical.P6bC2OrthH1.mulVec_dot_mulVec
  GroupIso.Classical.P6bC2OrthH1.mat_eq_of_dot GroupIso.Classical.P6bC2OrthH1.leviGL_mem_oG_std
  GroupIso.Classical.P6bC2OrthH1.radGL_mem_oG_std GroupIso.Classical.P6bC2OrthH1.radOK_of_mem
  GroupIso.Classical.P6bC2OrthH1.leviGL_mem_omega_std GroupIso.Classical.P6bC2OrthH1.omegaG_le_oG
  GroupIso.Classical.P6bC2OrthH1.commutator_levi_rad
  GroupIso.Classical.P6bC2OrthH1.radGL_zero_mem_omega_std GroupIso.Classical.P6bC2OrthH1.colY
  GroupIso.Classical.P6bC2OrthH1.colY_mul_transvection
  GroupIso.Classical.P6bC2OrthH1.radGL_mem_omega_std GroupIso.Classical.P6bC2OrthH1.stab_mulVec
  GroupIso.Classical.P6bC2OrthH1.stab_blocks GroupIso.Classical.P6bC2OrthH1.stab_decomp
  GroupIso.Classical.P6bC2OrthH1.stabE GroupIso.Classical.P6bC2OrthH1.stabE_blocks
  GroupIso.Classical.P6bC2OrthH1.leviGL_stab GroupIso.Classical.P6bC2OrthH1.radGL_stab
  GroupIso.Classical.P6bC2OrthH1.stabE_FZ GroupIso.Classical.P6bC2OrthH1.stabE_ZZ_mul
  GroupIso.Classical.P6bC2OrthH1.zBlock GroupIso.Classical.P6bC2OrthH1.zBlock_coe
  GroupIso.Classical.P6bC2OrthH1.P0 GroupIso.Classical.P6bC2OrthH1.mem_P0
  GroupIso.Classical.P6bC2OrthH1.leviGL_mem_stabE GroupIso.Classical.P6bC2OrthH1.radGL_mem_stabE
  GroupIso.Classical.P6bC2OrthH1.parabolicData_P0

-- `OrthH1/Index.lean`: Dickson parity; the image on `Z` has odd order; vanishing on the kernel.
#assert_proved GroupIso.Classical.P6bC2OrthH1.dpar GroupIso.Classical.P6bC2OrthH1.dpar_mul
  GroupIso.Classical.P6bC2OrthH1.dpar_one GroupIso.Classical.P6bC2OrthH1.dpar_pow
  GroupIso.Classical.P6bC2OrthH1.dparKer GroupIso.Classical.P6bC2OrthH1.dpar_omega
  GroupIso.Classical.P6bC2OrthH1.zEmb GroupIso.Classical.P6bC2OrthH1.zProj
  GroupIso.Classical.P6bC2OrthH1.zEmb_injective GroupIso.Classical.P6bC2OrthH1.rank_mk9_ZZ
  GroupIso.Classical.P6bC2OrthH1.rank_one_sub_involution GroupIso.Classical.P6bC2OrthH1.lZGL
  GroupIso.Classical.P6bC2OrthH1.lZGL_mem_oG GroupIso.Classical.P6bC2OrthH1.dpar_lZ
  GroupIso.Classical.P6bC2OrthH1.dpar_levi GroupIso.Classical.P6bC2OrthH1.zBlock_range_odd
  GroupIso.Classical.P6bC2OrthH1.zBlock_ker_h1

-- `OrthH1/Coords.lean`: Coordinates adapted to a totally singular subspace.
#assert_proved GroupIso.Classical.P6bC2OrthH1.exists_dual_family
  GroupIso.Classical.P6bC2OrthH1.exists_std_coords

-- `OrthH1/Sylow.lean`: A two-subgroup fixes a maximal totally singular subspace; Witt conjugacy.
#assert_proved GroupIso.Classical.P6bC2OrthH1.sum_mul_eq_odd
  GroupIso.Classical.P6bC2OrthH1.valid_of_polar GroupIso.Classical.P6bC2OrthH1.even_card_isotropic
  GroupIso.Classical.P6bC2OrthH1.finrank_sup_span_singleton'
  GroupIso.Classical.P6bC2OrthH1.std_polar GroupIso.Classical.P6bC2OrthH1.conj_mulVec_left'
  GroupIso.Classical.P6bC2OrthH1.gl_mulVec_inv GroupIso.Classical.P6bC2OrthH1.exists_fixed_class
  GroupIso.Classical.P6bC2OrthH1.exists_fixed_maxTotSing
  GroupIso.Classical.P6bC2OrthH1.exists_injective_into GroupIso.Classical.P6bC2OrthH1.witt_conj

-- `OrthH1.lean`: the assembly and the three targets.
#assert_proved GroupIso.Classical.vvTensorMatEquiv_map₂ GroupIso.Classical.valid_compGL
  GroupIso.Classical.conj_mulVec_left GroupIso.Classical.conj_mulVec_right
  GroupIso.Classical.omegaStabConj GroupIso.Classical.omegaStab_h1_of_dim
  GroupIso.Classical.omegaStab_index_odd GroupIso.Classical.omegaStab_h1_split
  GroupIso.Classical.omegaStab_h1_nonsplit

-- `family:orthogonal-h1` is now proved (its remaining inputs were these three steps).
#assert_proved GroupIso.Classical.family_orthogonal_h1

-- The cohomology steps use no cited axiom.
#assert_axioms GroupIso.Classical.omegaStab_h1_split [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.Classical.omegaStab_h1_nonsplit [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.Classical.omegaStab_index_odd
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.taylor92_witt_extension]

end GroupIso.Verification
