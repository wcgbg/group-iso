import GroupIso.Classical.Pairing.CubicB
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4 of Phase 2, key `PrA`: the case steps of
`tensor:binary-insertion-support` in
`GroupIso/Classical/Pairing/CubicA.lean`, with helpers in `GroupIso/Classical/W4PrA/`.
`binary_same_linear_tri`, `binary_same_orthogonal_tri`, `binary_two_factors_tri` and
`binary_same_unitary_tri` are proved, with no cited axiom (Witt extension enters only as the
hypothesis `hWitt` of the statements), so `tensor:binary-insertion-support` and its consequences
in `Pairing/CubicA.lean` and `Pairing/CubicB.lean` listed at the end are proved. -/

namespace GroupIso.Verification

-- `LinCoord.lean`: zero-one coordinates for `SL_n`.
#assert_proved GroupIso.W4PrA.ee GroupIso.W4PrA.ee_dot GroupIso.W4PrA.sel GroupIso.W4PrA.sel_self
  GroupIso.W4PrA.Biorth GroupIso.W4PrA.Biorth.symm GroupIso.W4PrA.biorth_std GroupIso.W4PrA.LinForm
  GroupIso.W4PrA.LinForm.flip GroupIso.W4PrA.LinForm.rot GroupIso.W4PrA.shV GroupIso.W4PrA.shW
  GroupIso.W4PrA.biorth_sh GroupIso.W4PrA.dshV GroupIso.W4PrA.dshW GroupIso.W4PrA.biorth_dsh
  GroupIso.W4PrA.lf_dist GroupIso.W4PrA.lf_rep_tt GroupIso.W4PrA.lf_rep
  GroupIso.W4PrA.eq_of_add_eq_zero2 GroupIso.W4PrA.lf_const_tf GroupIso.W4PrA.lf_const
  GroupIso.W4PrA.lf_diag_ttt GroupIso.W4PrA.lf_diag_ttf GroupIso.W4PrA.lf_diag
  GroupIso.W4PrA.lin_coord

-- `LinBasic.lean`: functionals and admissible triples for `SL_n`.
#assert_proved GroupIso.W4PrA.linL GroupIso.W4PrA.linL_apply GroupIso.W4PrA.linL_add
  GroupIso.W4PrA.linL_smul GroupIso.W4PrA.linL_ee GroupIso.W4PrA.act GroupIso.W4PrA.linL_comp
  GroupIso.W4PrA.linL_comp_eP GroupIso.W4PrA.tpair_moved GroupIso.W4PrA.linF
  GroupIso.W4PrA.linF_smul GroupIso.W4PrA.linF_cube GroupIso.W4PrA.exists_spare
  GroupIso.W4PrA.lin_van

-- `LinAssembly.lean`: twists and assembly for `SL_n`.
#assert_proved GroupIso.W4PrA.dgF GroupIso.W4PrA.dgF_ne_zero GroupIso.W4PrA.dgF_of_ne
  GroupIso.W4PrA.dgF_left GroupIso.W4PrA.dgGL GroupIso.W4PrA.det_dgGL GroupIso.W4PrA.act_dg
  GroupIso.W4PrA.twist_abs GroupIso.W4PrA.twist_pair GroupIso.W4PrA.coord_basisFun
  GroupIso.W4PrA.ev3_basisFun GroupIso.W4PrA.kd GroupIso.W4PrA.ev2_linL_pairT
  GroupIso.W4PrA.act_dot_act GroupIso.W4PrA.pairT_lin_mem GroupIso.W4PrA.same_linear_coord

-- `OrthBasic.lean`: admissible triples in `Ω(Q)`.
#assert_proved GroupIso.W4PrA.oG_le_spG GroupIso.W4PrA.omega_le_spG GroupIso.W4PrA.polarMat_valid
  GroupIso.W4PrA.bJ_polarMat GroupIso.W4PrA.slotL_comp_eP' GroupIso.W4PrA.orth_van
  GroupIso.W4PrA.orth_van_conj

-- `OrthWitt.lean`: frames and blocks for `Ω(Q)`.
#assert_proved GroupIso.W4PrA.QFrame GroupIso.W4PrA.exists_qframe GroupIso.W4PrA.ix
  GroupIso.W4PrA.ix_inj GroupIso.W4PrA.ix_ne_of_ne GroupIso.W4PrA.blk GroupIso.W4PrA.QFrame.fe
  GroupIso.W4PrA.blk_orth GroupIso.W4PrA.ex_mem GroupIso.W4PrA.fx_mem GroupIso.W4PrA.PartOK
  GroupIso.W4PrA.ix_ne GroupIso.W4PrA.bvec GroupIso.W4PrA.partA GroupIso.W4PrA.partB
  GroupIso.W4PrA.bvec_eq GroupIso.W4PrA.frame_simp GroupIso.W4PrA.bvec_quad GroupIso.W4PrA.partA_ok
  GroupIso.W4PrA.partB_ok

-- `OrthTriple.lean`: vanishing on orthogonal triples.
#assert_proved GroupIso.W4PrA.slotL_zero GroupIso.W4PrA.triF_zero₁ GroupIso.W4PrA.triF_zero₂
  GroupIso.W4PrA.triF_zero₃ GroupIso.W4PrA.triF_add₁ GroupIso.W4PrA.triF_add₂
  GroupIso.W4PrA.triF_add₃ GroupIso.W4PrA.quad_sum3 GroupIso.W4PrA.orth_parts
  GroupIso.W4PrA.orth_triple

-- `OrthCoord.lean`: assembly for `Ω(Q)`.
#assert_proved GroupIso.W4PrA.li3_of_dual GroupIso.W4PrA.twist_rep GroupIso.W4PrA.pairT_mem_orth
  GroupIso.W4PrA.triF_smul₂ GroupIso.W4PrA.triF_smul₃ GroupIso.W4PrA.triF_smul₁
  GroupIso.W4PrA.same_orthogonal_coord

-- `Pair2.lean`: two-position coordinates for alternating forms.
#assert_proved GroupIso.W4PrA.PlanePair GroupIso.W4PrA.PT2Form GroupIso.W4PrA.planePair_of
  GroupIso.W4PrA.hB_sym GroupIso.W4PrA.pt2_coord GroupIso.W4PrA.twist2

-- `TwoGlue.lean`: two-factor glue: definitions, admissibility, slices.
#assert_proved GroupIso.W4PrA.PairKilled GroupIso.W4PrA.PairInvStmt GroupIso.W4PrA.adm3_perm
  GroupIso.W4PrA.adm3_mix GroupIso.W4PrA.sl₃ GroupIso.W4PrA.sl₂ GroupIso.W4PrA.sl₁
  GroupIso.W4PrA.sl₃_tmul GroupIso.W4PrA.sl₂_tmul GroupIso.W4PrA.sl₁_tmul GroupIso.W4PrA.recon₃
  GroupIso.W4PrA.recon₂ GroupIso.W4PrA.recon₁

-- `TwoFac.lean`: two-factor glue: the three placements.
#assert_proved GroupIso.W4PrA.map3_comp GroupIso.W4PrA.sl₃_map GroupIso.W4PrA.sl₂_map
  GroupIso.W4PrA.sl₁_map GroupIso.W4PrA.sep_slot GroupIso.W4PrA.two_factors_12
  GroupIso.W4PrA.two_factors_13 GroupIso.W4PrA.two_factors_23

-- `PairSp.lean`: two-position statement, symplectic.
#assert_proved GroupIso.W4PrA.ev2_add_left GroupIso.W4PrA.ev2_add_right GroupIso.W4PrA.ev2_smul_left
  GroupIso.W4PrA.ev2_smul_right GroupIso.W4PrA.pairF GroupIso.W4PrA.pairF_add₁
  GroupIso.W4PrA.pairF_add₂ GroupIso.W4PrA.bJ_symm GroupIso.W4PrA.pair_inv_core
  GroupIso.W4PrA.pairF_van GroupIso.W4PrA.pair_inv_sp

-- `PairOrth.lean`: two-position statement, orthogonal.
#assert_proved GroupIso.W4PrA.conj_adm GroupIso.W4PrA.orth_pair_parts GroupIso.W4PrA.quad_sum2
  GroupIso.W4PrA.orth_pair GroupIso.W4PrA.pair_inv_orth

-- `PairLin.lean`: two-position statement, special linear.
#assert_proved GroupIso.W4PrA.LinForm2 GroupIso.W4PrA.LinForm2.flip GroupIso.W4PrA.lf2_dist
  GroupIso.W4PrA.lf2_rep_tt GroupIso.W4PrA.lf2_const_tf GroupIso.W4PrA.twV GroupIso.W4PrA.twW
  GroupIso.W4PrA.biorth_tw GroupIso.W4PrA.lf2_twist_tf GroupIso.W4PrA.lin2_coord
  GroupIso.W4PrA.pair_inv_lin

-- `UnitBasic.lean`: Hermitian slot functionals and blocks.
#assert_proved GroupIso.W4PrA.σv GroupIso.W4PrA.uψ GroupIso.W4PrA.slotU GroupIso.W4PrA.slotU_add
  GroupIso.W4PrA.slotU_smul GroupIso.W4PrA.slotU_zero GroupIso.W4PrA.slotU_comp
  GroupIso.W4PrA.slotU_comp_eP GroupIso.W4PrA.unit_tq GroupIso.W4PrA.unit_moved

-- `UnitPair.lean`: two-position statement, special unitary.
#assert_proved GroupIso.W4PrA.conj_mat GroupIso.W4PrA.conj_mem_suG GroupIso.W4PrA.hf_uG
  GroupIso.W4PrA.slotU_coord GroupIso.W4PrA.pair_inv_unit

-- `UnitTriVan.lean`: one unitary factor, vanishing on orthogonal triples.
#assert_proved GroupIso.W4PrA.uF GroupIso.W4PrA.uF_add₁ GroupIso.W4PrA.uF_add₂
  GroupIso.W4PrA.uF_add₃ GroupIso.W4PrA.uF_smul₁ GroupIso.W4PrA.uF_smul₂ GroupIso.W4PrA.uF_smul₃
  GroupIso.W4PrA.HTriple GroupIso.W4PrA.HTriple.swap12 GroupIso.W4PrA.HTriple.swap23
  GroupIso.W4PrA.HTriple.li GroupIso.W4PrA.hf_sum_sum GroupIso.W4PrA.unit_witt_move
  GroupIso.W4PrA.unit_van GroupIso.W4PrA.unit_van_conj GroupIso.W4PrA.bA GroupIso.W4PrA.bB
  GroupIso.W4PrA.bA_inj GroupIso.W4PrA.bB_inj GroupIso.W4PrA.bA_ne_bB GroupIso.W4PrA.bB_ne_bA
  GroupIso.W4PrA.unit_triple

-- `UnitTriCoord.lean`: one unitary factor, the coordinate calculation.
#assert_proved GroupIso.W4PrA.UForm GroupIso.W4PrA.UForm.swap12 GroupIso.W4PrA.UForm.swap23
  GroupIso.W4PrA.fin_avoid GroupIso.W4PrA.u_dist GroupIso.W4PrA.u_rep12 GroupIso.W4PrA.u_ell3
  GroupIso.W4PrA.u_coord GroupIso.W4PrA.u_twist12

-- `UnitTriAsm.lean`: one unitary factor, slot bases and assembly.
#assert_proved GroupIso.W4PrA.pU GroupIso.W4PrA.cU GroupIso.W4PrA.pU_exp GroupIso.W4PrA.pU_orth
  GroupIso.W4PrA.slotU_expand GroupIso.W4PrA.slotLamU GroupIso.W4PrA.slotLamU_bijective
  GroupIso.W4PrA.slotBasisU GroupIso.W4PrA.slotBasisU_coord GroupIso.W4PrA.slotU_slotBasisU
  GroupIso.W4PrA.hf_cU GroupIso.W4PrA.pairTU_mem GroupIso.W4PrA.same_unitary_coord

-- `Pairing/CubicA.lean`: the proved case steps.
#assert_proved GroupIso.Classical.binary_same_linear_tri GroupIso.Classical.binary_same_linear
  GroupIso.Classical.binary_same_orthogonal_tri GroupIso.Classical.binary_same_orthogonal
  GroupIso.Classical.binary_two_factors_unitary_pair GroupIso.Classical.binary_pair_inv
  GroupIso.Classical.binary_two_factors_tri GroupIso.Classical.binary_two_factors
  GroupIso.Classical.binary_same_unitary_tri GroupIso.Classical.binary_same_unitary

-- `tensor:binary-insertion-support` and `tensor:binary-cubic-invariants`, now proved.
#assert_proved GroupIso.Classical.tensor_binary_insertion_support
  GroupIso.Classical.binary_invariants_eq_bot GroupIso.Classical.orth_hom_cubic_zero
  GroupIso.Classical.tensor_binary_cubic_invariants

-- Consequences in `Pairing/CubicB.lean` that are now proved.
#assert_proved GroupIso.Classical.binary_cubic_invariants_one GroupIso.Classical.sp_cubic_invariants
  GroupIso.Classical.su_cubic_invariants GroupIso.Classical.omega_cubic_invariants
  GroupIso.Classical.tensor_sp_cubic_cohomology

end GroupIso.Verification
