import GroupIso.Classical.CharTwo.Density
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 of Phase 2 (second wave), key `C2Dens`: the cocharacter argument of
`family:orthogonal-density` (`family:orthogonal-statements`), in `GroupIso/Classical/CharTwo/Density.lean`
and `GroupIso/Classical/CharTwo/DensityAux/`. `siegel_subset_closure_unipRad` and
`wittCochar_radical_curves` are proved; `wittCochar_sq_mem` (hence `family_orthogonal_density`) is
reduced to `leviGrade_compDisjoint` (proved in wave 4, so these are now proved in full; see
`GroupIso/Verification/W4SqR.lean`). Cited axioms used: `taylor92_omega_two`
(`P6bC2Dens.isSieg_mem_omegaG`, for `wittCochar_radical_curves`) and `taylor92_omega_siegel`
(`omegaG_le_closure_unipRad`, as before). -/

namespace GroupIso.Verification

-- `DensityAux/Siegel.lean`: Siegel transformations.
#assert_proved GroupIso.Classical.P6bC2Dens.siegLin GroupIso.Classical.P6bC2Dens.siegLin_apply
  GroupIso.Classical.P6bC2Dens.IsSieg GroupIso.Classical.P6bC2Dens.mat_ext_mulVec'
  GroupIso.Classical.P6bC2Dens.gl_ext_mulVec GroupIso.Classical.P6bC2Dens.isSieg_unique
  GroupIso.Classical.P6bC2Dens.polar_self_eq_zero GroupIso.Classical.P6bC2Dens.siegLin_comp
  GroupIso.Classical.P6bC2Dens.siegLin_zero_right GroupIso.Classical.P6bC2Dens.siegLin_self_smul
  GroupIso.Classical.P6bC2Dens.siegLin_smul_left GroupIso.Classical.P6bC2Dens.isSieg_exists
  GroupIso.Classical.P6bC2Dens.IsSieg.mul GroupIso.Classical.P6bC2Dens.isSieg_one
  GroupIso.Classical.P6bC2Dens.isSieg_zero GroupIso.Classical.P6bC2Dens.IsSieg.inv
  GroupIso.Classical.P6bC2Dens.IsSieg.smul_left
  GroupIso.Classical.P6bC2Dens.polar_mulVec_of_mem_oG GroupIso.Classical.P6bC2Dens.IsSieg.conj
  GroupIso.Classical.P6bC2Dens.IsSieg.mem_oG GroupIso.Classical.P6bC2Dens.IsSieg.mem_siegelSet
  GroupIso.Classical.P6bC2Dens.isSieg_of_mem_siegelSet

-- `DensityAux/Generation.lean`: opposite radicals give every Siegel transformation.
#assert_proved GroupIso.Classical.P6bC2Dens.pB GroupIso.Classical.P6bC2Dens.pB_apply
  GroupIso.Classical.P6bC2Dens.polarBilin_isRefl GroupIso.Classical.P6bC2Dens.polar_sub_self_left
  GroupIso.Classical.P6bC2Dens.orbit_step GroupIso.Classical.P6bC2Dens.siegel_mem_of_conj
  GroupIso.Classical.P6bC2Dens.siegel_mem_of_line
  GroupIso.Classical.P6bC2Dens.finrank_span_singleton_le' GroupIso.Classical.P6bC2Dens.finrank_orth
  GroupIso.Classical.P6bC2Dens.two_mul_finrank_le GroupIso.Classical.P6bC2Dens.pair_symm
  GroupIso.Classical.P6bC2Dens.exists_decomp GroupIso.Classical.P6bC2Dens.exists_pair
  GroupIso.Classical.P6bC2Dens.siegel_line_of_radicals
  GroupIso.Classical.P6bC2Dens.siegel_mem_of_radicals

-- `DensityAux/Curves.lean`: line radicals, Siegel transformations in `Ω(Q)`, decompositions.
#assert_proved GroupIso.Classical.P6bC2Dens.line_isSieg GroupIso.Classical.P6bC2Dens.siegAdd
  GroupIso.Classical.P6bC2Dens.mem_siegAdd GroupIso.Classical.P6bC2Dens.isSieg_refl_mul
  GroupIso.Classical.P6bC2Dens.isSieg_mem_omegaG GroupIso.Classical.P6bC2Dens.exists_decomp3

-- `Density.lean`: scalar extension, the radical curves, the commutator step.
#assert_proved GroupIso.Classical.vecToF_add GroupIso.Classical.vecToF_sub
  GroupIso.Classical.vecToF_smul GroupIso.Classical.vecToF_single
  GroupIso.Classical.vecToF_injective GroupIso.Classical.vecToF_dot
  GroupIso.Classical.quadF_vecToF GroupIso.Classical.polar_quadF_vecToF
  GroupIso.Classical.polarBilin_quadF GroupIso.Classical.quadF_nondegenerate
  GroupIso.Classical.isSieg_glMapF GroupIso.Classical.dot_eq_zero_of_vecToF
  GroupIso.Classical.cochar_isometry GroupIso.Classical.unipRad_line_subset
  GroupIso.Classical.mem_polarOrth_iff GroupIso.Classical.isSieg_mem_unipRad
  GroupIso.Classical.wittCochar_radical_curves GroupIso.Classical.siegel_subset_closure_unipRad
  GroupIso.Classical.omegaG_le_closure_unipRad

-- `Density.lean`: grade projections and their scalar extension.
#assert_proved GroupIso.Classical.pairOp GroupIso.Classical.pairOp_apply
  GroupIso.Classical.pairOp_add_left GroupIso.Classical.pairOp_add_right
  GroupIso.Classical.pairOp_smul_left GroupIso.Classical.pairOp_smul_right
  GroupIso.Classical.pairOp_mul GroupIso.Classical.pairOp_zero_left
  GroupIso.Classical.pairOp_zero_right GroupIso.Classical.leviSub GroupIso.Classical.wittProj_mul
  GroupIso.Classical.bcEnd GroupIso.Classical.endF_ext GroupIso.Classical.bcEnd_single
  GroupIso.Classical.bcEnd_add GroupIso.Classical.bcEnd_smul GroupIso.Classical.bcEnd_pairOp
  GroupIso.Classical.bcEnd_mem

-- The reductions, modulo the Levi composition-disjointness (proved in full in wave 4:
-- `GroupIso/Verification/W4SqR.lean`).
#assert_proved_modulo GroupIso.Classical.wittGrade_mem_envAlg
  [GroupIso.Classical.leviGrade_compDisjoint]
#assert_proved_modulo GroupIso.Classical.wittCochar_sq_mem
  [GroupIso.Classical.leviGrade_compDisjoint]
#assert_proved_modulo GroupIso.Classical.family_orthogonal_density
  [GroupIso.Classical.leviGrade_compDisjoint]

end GroupIso.Verification
