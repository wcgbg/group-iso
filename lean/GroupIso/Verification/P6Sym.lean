import GroupIso.Classical.OddWhole.Symplectic
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 (`Sym`): `odd_whole_hom_symplectic`, the symplectic step of
`family:odd-whole-hom`, and its helpers in `GroupIso/Classical/OddWhole/Sym/`
(namespace `GroupIso.Classical.P6Sym`). Everything is proved: the target depends only on the core
axioms. -/

namespace GroupIso.Verification

-- `Sym/Basic`: transport of `H^1 = 0`, central elements, symplectic bases.
#assert_proved GroupIso.Classical.P6Sym.h1Zero_of_equiv
  GroupIso.Classical.P6Sym.h1Zero_of_central_neg GroupIso.Classical.P6Sym.J0
  GroupIso.Classical.P6Sym.hypGram GroupIso.Classical.P6Sym.exists_hyp_family
  GroupIso.Classical.P6Sym.sumBool GroupIso.Classical.P6Sym.exists_sympl_change

-- `Sym/Semilinear`: additive equivariant maps from symmetric matrices.
#assert_proved GroupIso.Classical.P6Sym.card_eq_pow_log GroupIso.Classical.P6Sym.log_card_pos
  GroupIso.Classical.P6Sym.pow_pow_log GroupIso.Classical.P6Sym.iterateFrobenius_log
  GroupIso.Classical.P6Sym.iterateFrobenius_comp_apply GroupIso.Classical.P6Sym.iterateFrobenius_mod
  GroupIso.Classical.P6Sym.map_natCast_smul GroupIso.Classical.P6Sym.exists_semilinear_decomp
  GroupIso.Classical.P6Sym.symFrob GroupIso.Classical.P6Sym.symFrob_coe
  GroupIso.Classical.P6Sym.symFrob_symFrob GroupIso.Classical.P6Sym.symFrob_log
  GroupIso.Classical.P6Sym.symFrob_smul GroupIso.Classical.P6Sym.glTwistF_self
  GroupIso.Classical.P6Sym.symConj GroupIso.Classical.P6Sym.symConj_coe
  GroupIso.Classical.P6Sym.sandLin GroupIso.Classical.P6Sym.semilinear_components
  GroupIso.Classical.P6Sym.sym_addHom_dual_zero GroupIso.Classical.P6Sym.sym_addHom_eq

-- `Sym/Parabolic`: the Siegel parabolic of `Sp(J0)`.
#assert_proved GroupIso.Classical.P6Sym.Ix GroupIso.Classical.P6Sym.sp0 GroupIso.Classical.P6Sym.L0
  GroupIso.Classical.P6Sym.L0equiv GroupIso.Classical.P6Sym.finrank_L0 GroupIso.Classical.P6Sym.gmap
  GroupIso.Classical.P6Sym.gmap_mul GroupIso.Classical.P6Sym.gmap_one
  GroupIso.Classical.P6Sym.finrank_gmap GroupIso.Classical.P6Sym.parP
  GroupIso.Classical.P6Sym.gmap_le_L0 GroupIso.Classical.P6Sym.mem_parP_of_block
  GroupIso.Classical.P6Sym.parP_block GroupIso.Classical.P6Sym.levMat
  GroupIso.Classical.P6Sym.levMat_mul GroupIso.Classical.P6Sym.levMat_one
  GroupIso.Classical.P6Sym.levGL GroupIso.Classical.P6Sym.levGL_coe
  GroupIso.Classical.P6Sym.levGL_mem GroupIso.Classical.P6Sym.lev GroupIso.Classical.P6Sym.lev_coe
  GroupIso.Classical.P6Sym.lev_mem_parP GroupIso.Classical.P6Sym.uMat
  GroupIso.Classical.P6Sym.uMat_add GroupIso.Classical.P6Sym.uMat_zero
  GroupIso.Classical.P6Sym.uMat_mem GroupIso.Classical.P6Sym.uHom GroupIso.Classical.P6Sym.uHom_coe
  GroupIso.Classical.P6Sym.uHom_mem_parP GroupIso.Classical.P6Sym.lev_mul_uHom
  GroupIso.Classical.P6Sym.parP_decomp

-- `Sym/Index`: the index of the Siegel parabolic, restriction.
#assert_proved GroupIso.Classical.P6Sym.eq_L0_of_stable GroupIso.Classical.P6Sym.mem_parP_of_conj
  GroupIso.Classical.P6Sym.parP_index_modEq GroupIso.Classical.P6Sym.parP_index_isUnit
  GroupIso.Classical.P6Sym.affCoboundary_of_restrict

-- `Sym/Core`: `H^1 = 0` for `Sp(J0)` on `Mat(2m, K)`.
#assert_proved GroupIso.Classical.P6Sym.pairRep GroupIso.Classical.P6Sym.pairRep_apply
  GroupIso.Classical.P6Sym.sandwich_blocks GroupIso.Classical.P6Sym.u_blocks
  GroupIso.Classical.P6Sym.twistDualHom_false_coe GroupIso.Classical.P6Sym.twistDualHom_true_coe
  GroupIso.Classical.P6Sym.levMat_map GroupIso.Classical.P6Sym.uMat_map
  GroupIso.Classical.P6Sym.twistDualHom_eq_glTwistF GroupIso.Classical.P6Sym.pairRep_lev'
  GroupIso.Classical.P6Sym.pairRep_lev GroupIso.Classical.P6Sym.pairRep_u
  GroupIso.Classical.P6Sym.gl_block_h1 GroupIso.Classical.P6Sym.levi_h1
  GroupIso.Classical.P6Sym.radical GroupIso.Classical.P6Sym.sp0_pairRep_h1

-- `Sym/Transport`: from `Sp(J0)` to `Sp(J)`.
#assert_proved GroupIso.Classical.P6Sym.two_ne_zero_of_odd GroupIso.Classical.P6Sym.neg_one_mem_spG
  GroupIso.Classical.P6Sym.twistDualHom_neg_one GroupIso.Classical.P6Sym.natRep_sp_h1
  GroupIso.Classical.P6Sym.mem_spG_iff GroupIso.Classical.P6Sym.twistHom_coe
  GroupIso.Classical.P6Sym.dualHom_sp GroupIso.Classical.P6Sym.dualHom_twistHom
  GroupIso.Classical.P6Sym.twistHom_mod GroupIso.Classical.P6Sym.twistDualHom_sp
  GroupIso.Classical.P6Sym.clPairRep_h1_of_untwisted GroupIso.Classical.P6Sym.conj_mul'
  GroupIso.Classical.P6Sym.conj_mul GroupIso.Classical.P6Sym.spEquiv
  GroupIso.Classical.P6Sym.spEquiv_coe GroupIso.Classical.P6Sym.clPairRep_untwisted_h1

-- The target.
#assert_proved GroupIso.Classical.odd_whole_hom_symplectic

end GroupIso.Verification
