import GroupIso.Classical.Pairing.CubicA
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 of Phase 2 (second wave), key `PrCubA`: the case steps of
`tensor:binary-insertion-support` in
`GroupIso/Classical/Pairing/CubicA.lean`, with helpers in `GroupIso/Classical/P6bPrCubA/`.
`binary_distinct_factors` and `binary_same_symplectic` are proved, with no cited axiom. The other
four case steps use their coordinate arguments (`*_tri`) through the
proved weight-space step `P6bPrCubA.triKilled_of_weightKilled`. -/

namespace GroupIso.Verification


-- `TPair.lean`: Transvection pairs, `Rich`, separation in tensor products.
#assert_proved GroupIso.Classical.P6bPrCubA.tv GroupIso.Classical.P6bPrCubA.tv_mulVec
  GroupIso.Classical.P6bPrCubA.tv_transpose GroupIso.Classical.P6bPrCubA.tv_map
  GroupIso.Classical.P6bPrCubA.tpair GroupIso.Classical.P6bPrCubA.TQ
  GroupIso.Classical.P6bPrCubA.tpair_mulVec GroupIso.Classical.P6bPrCubA.mat_ext
  GroupIso.Classical.P6bPrCubA.tpair_pow_three GroupIso.Classical.P6bPrCubA.tpair_fix
  GroupIso.Classical.P6bPrCubA.tq_transpose GroupIso.Classical.P6bPrCubA.tpair_transpose
  GroupIso.Classical.P6bPrCubA.tpair_mul_self_mulVec_ne GroupIso.Classical.P6bPrCubA.fix_of_sq_fix
  GroupIso.Classical.P6bPrCubA.Rich GroupIso.Classical.P6bPrCubA.twistHom_coe
  GroupIso.Classical.P6bPrCubA.frob_bijective GroupIso.Classical.P6bPrCubA.map_frob_moves
  GroupIso.Classical.P6bPrCubA.rich_twistDual GroupIso.Classical.P6bPrCubA.sep_lTensor
  GroupIso.Classical.P6bPrCubA.sep_rTensor

-- `RichLin.lean`: Transvection pairs in `GL`; `SL` and `Sp` are `Rich`.
#assert_proved GroupIso.Classical.P6bPrCubA.tv_mul_self GroupIso.Classical.P6bPrCubA.tvGL
  GroupIso.Classical.P6bPrCubA.det_tv GroupIso.Classical.P6bPrCubA.tpairGL
  GroupIso.Classical.P6bPrCubA.tpairGL_coe GroupIso.Classical.P6bPrCubA.tpairGL_pow_three
  GroupIso.Classical.P6bPrCubA.tpairGL_moves GroupIso.Classical.P6bPrCubA.tpairGL_moves_transpose
  GroupIso.Classical.P6bPrCubA.det_tpairGL GroupIso.Classical.P6bPrCubA.exists_dot_eq_one
  GroupIso.Classical.P6bPrCubA.mem_formStab_of GroupIso.Classical.P6bPrCubA.rich_linear
  GroupIso.Classical.P6bPrCubA.alt_self GroupIso.Classical.P6bPrCubA.alt_skew
  GroupIso.Classical.P6bPrCubA.tvGL_mem_spG GroupIso.Classical.P6bPrCubA.tpairGL_mem_spG
  GroupIso.Classical.P6bPrCubA.tq_sympl GroupIso.Classical.P6bPrCubA.rich_symplectic

-- `RichForm.lean`: `Ω` and `SU` are `Rich`.
#assert_proved GroupIso.Classical.P6bPrCubA.mul_mem_commutator_of_invol
  GroupIso.Classical.P6bPrCubA.tvGL_mul_self GroupIso.Classical.P6bPrCubA.sum_single_eq
  GroupIso.Classical.P6bPrCubA.exists_ne_zero_of_span GroupIso.Classical.P6bPrCubA.dotL
  GroupIso.Classical.P6bPrCubA.dotL_ne_zero GroupIso.Classical.P6bPrCubA.polVec
  GroupIso.Classical.P6bPrCubA.polVec_dot GroupIso.Classical.P6bPrCubA.polar_self_two
  GroupIso.Classical.P6bPrCubA.refl_mem_oG GroupIso.Classical.P6bPrCubA.tq_orth
  GroupIso.Classical.P6bPrCubA.tpairGL_mem_omegaG GroupIso.Classical.P6bPrCubA.plane_value_partner
  GroupIso.Classical.P6bPrCubA.plane_value GroupIso.Classical.P6bPrCubA.adm_of
  GroupIso.Classical.P6bPrCubA.hypSn_two GroupIso.Classical.P6bPrCubA.orth_key
  GroupIso.Classical.P6bPrCubA.rich_orthogonal GroupIso.Classical.P6bPrCubA.hf
  GroupIso.Classical.P6bPrCubA.hf_add_left GroupIso.Classical.P6bPrCubA.hf_add_right
  GroupIso.Classical.P6bPrCubA.hf_smul_left GroupIso.Classical.P6bPrCubA.hf_smul_right
  GroupIso.Classical.P6bPrCubA.hf_zero_left GroupIso.Classical.P6bPrCubA.hf_swap
  GroupIso.Classical.P6bPrCubA.hf_dot GroupIso.Classical.P6bPrCubA.exists_trace_eq
  GroupIso.Classical.P6bPrCubA.hf_exists_one GroupIso.Classical.P6bPrCubA.iso_partner
  GroupIso.Classical.P6bPrCubA.iso_modify GroupIso.Classical.P6bPrCubA.unit_key
  GroupIso.Classical.P6bPrCubA.tvGL_mem_suG GroupIso.Classical.P6bPrCubA.rich_unitary

-- `Distinct.lean`: Glue of `binary_distinct_factors`.
#assert_proved GroupIso.Classical.P6bPrCubA.map_map_eq GroupIso.Classical.P6bPrCubA.sep3
  GroupIso.Classical.P6bPrCubA.sqE GroupIso.Classical.P6bPrCubA.asAlg_sqE
  GroupIso.Classical.P6bPrCubA.asAlg_sqE_of_one GroupIso.Classical.P6bPrCubA.basicRep_mulSingle_ne
  GroupIso.Classical.P6bPrCubA.basicRep_mulSingle_self GroupIso.Classical.P6bPrCubA.Miss
  GroupIso.Classical.P6bPrCubA.slotRep_mulSingle_of_miss GroupIso.Classical.P6bPrCubA.exists_miss
  GroupIso.Classical.P6bPrCubA.asAlg_sqE_cube₁ GroupIso.Classical.P6bPrCubA.asAlg_sqE_cube₂
  GroupIso.Classical.P6bPrCubA.asAlg_sqE_cube₃ GroupIso.Classical.P6bPrCubA.sq_add_idem
  GroupIso.Classical.P6bPrCubA.fix_of_sq_add GroupIso.Classical.P6bPrCubA.distinct_factors_of_rich
  GroupIso.Classical.P6bPrCubA.rich_of_inRange

-- `Weight.lean`: The weight-space step: `WeightKilled` implies `TriKilled`.
#assert_proved GroupIso.Classical.P6bPrCubA.eP GroupIso.Classical.P6bPrCubA.eP_mul_sub
  GroupIso.Classical.P6bPrCubA.sub_mul_eP GroupIso.Classical.P6bPrCubA.mul_eP_eq
  GroupIso.Classical.P6bPrCubA.eP_mul_eq GroupIso.Classical.P6bPrCubA.eP_idem
  GroupIso.Classical.P6bPrCubA.mul_one_add_eP GroupIso.Classical.P6bPrCubA.commute_of_sub
  GroupIso.Classical.P6bPrCubA.piece GroupIso.Classical.P6bPrCubA.sum_piece
  GroupIso.Classical.P6bPrCubA.mul_piece GroupIso.Classical.P6bPrCubA.exists_avoid
  GroupIso.Classical.P6bPrCubA.eT GroupIso.Classical.P6bPrCubA.eT_tmul_fix
  GroupIso.Classical.P6bPrCubA.eT_commute GroupIso.Classical.P6bPrCubA.kill_two
  GroupIso.Classical.P6bPrCubA.Adm3 GroupIso.Classical.P6bPrCubA.TriKilled
  GroupIso.Classical.P6bPrCubA.rep_cube GroupIso.Classical.P6bPrCubA.tprod_apply_eq
  GroupIso.Classical.P6bPrCubA.asAlg_sqE_tprod GroupIso.Classical.P6bPrCubA.killsDeg2_adm
  GroupIso.Classical.P6bPrCubA.adm_slot GroupIso.Classical.P6bPrCubA.cube_apply_eq
  GroupIso.Classical.P6bPrCubA.asAlg_sqE_cube GroupIso.Classical.P6bPrCubA.sq_of_mul
  GroupIso.Classical.P6bPrCubA.proj_sqE₁ GroupIso.Classical.P6bPrCubA.proj_sqE₂
  GroupIso.Classical.P6bPrCubA.proj_sqE₃ GroupIso.Classical.P6bPrCubA.commute_sqE
  GroupIso.Classical.P6bPrCubA.triKilled_of_weightKilled

-- `SpBasic.lean`: Admissible triples, slot functionals, vanishing on orthogonal planes.
#assert_proved GroupIso.Classical.P6bPrCubA.sub_one_mul_toLin
  GroupIso.Classical.P6bPrCubA.mat_add_self GroupIso.Classical.P6bPrCubA.sq_sub_one
  GroupIso.Classical.P6bPrCubA.twistDual_sub_mul GroupIso.Classical.P6bPrCubA.basicRep_mulSingle_eq
  GroupIso.Classical.P6bPrCubA.adm3_single GroupIso.Classical.P6bPrCubA.tpair_mulVec'
  GroupIso.Classical.P6bPrCubA.tpair_sub_one_mulVec GroupIso.Classical.P6bPrCubA.tpair_sub_mul
  GroupIso.Classical.P6bPrCubA.vec_add_self GroupIso.Classical.P6bPrCubA.tpair_mulVec_v
  GroupIso.Classical.P6bPrCubA.tpair_mulVec_w GroupIso.Classical.P6bPrCubA.tpair_add_sq
  GroupIso.Classical.P6bPrCubA.frobV GroupIso.Classical.P6bPrCubA.frobV_add
  GroupIso.Classical.P6bPrCubA.frobV_smul GroupIso.Classical.P6bPrCubA.slotVec
  GroupIso.Classical.P6bPrCubA.slotL GroupIso.Classical.P6bPrCubA.slotL_apply
  GroupIso.Classical.P6bPrCubA.slotVec_add GroupIso.Classical.P6bPrCubA.slotVec_smul
  GroupIso.Classical.P6bPrCubA.slotL_add GroupIso.Classical.P6bPrCubA.slotL_smul
  GroupIso.Classical.P6bPrCubA.dot_mulVec_eq GroupIso.Classical.P6bPrCubA.frobV_mulVec
  GroupIso.Classical.P6bPrCubA.slotL_comp GroupIso.Classical.P6bPrCubA.ev3
  GroupIso.Classical.P6bPrCubA.ev3_tmul GroupIso.Classical.P6bPrCubA.ev3_map
  GroupIso.Classical.P6bPrCubA.ev3_add_left GroupIso.Classical.P6bPrCubA.ev3_add_mid
  GroupIso.Classical.P6bPrCubA.ev3_add_right GroupIso.Classical.P6bPrCubA.ev3_smul_left
  GroupIso.Classical.P6bPrCubA.ev3_smul_mid GroupIso.Classical.P6bPrCubA.ev3_smul_right
  GroupIso.Classical.P6bPrCubA.PlaneTriple GroupIso.Classical.P6bPrCubA.bJ
  GroupIso.Classical.P6bPrCubA.bJ_apply GroupIso.Classical.P6bPrCubA.triF
  GroupIso.Classical.P6bPrCubA.slotL_comp_eP GroupIso.Classical.P6bPrCubA.planeTriple_orth
  GroupIso.Classical.P6bPrCubA.sp_planes_vanish

-- `Coord.lean`: The zero-one coordinate proof of `tensor:isotropic-trilinear` for additive forms.
#assert_proved GroupIso.Classical.P6bPrCubA.PTForm GroupIso.Classical.P6bPrCubA.planeTriple_rot
  GroupIso.Classical.P6bPrCubA.frot GroupIso.Classical.P6bPrCubA.PTForm.rot
  GroupIso.Classical.P6bPrCubA.hypGram_two GroupIso.Classical.P6bPrCubA.add_self_K
  GroupIso.Classical.P6bPrCubA.hB_eq GroupIso.Classical.P6bPrCubA.pt_basis
  GroupIso.Classical.P6bPrCubA.pt_rel GroupIso.Classical.P6bPrCubA.pt_rep
  GroupIso.Classical.P6bPrCubA.pt_rep3 GroupIso.Classical.P6bPrCubA.pt_plane
  GroupIso.Classical.P6bPrCubA.eq_of_add_eq_zero' GroupIso.Classical.P6bPrCubA.ptF_basis
  GroupIso.Classical.P6bPrCubA.ptF_rel GroupIso.Classical.P6bPrCubA.ptF_pair
  GroupIso.Classical.P6bPrCubA.ptF_rep GroupIso.Classical.P6bPrCubA.ptF_rep3
  GroupIso.Classical.P6bPrCubA.ptF_inplane GroupIso.Classical.P6bPrCubA.pt_coord

-- `SpCoordA.lean`: Coordinates in product bases and slot bases.
#assert_proved GroupIso.Classical.P6bPrCubA.ev2 GroupIso.Classical.P6bPrCubA.ev2_tmul
  GroupIso.Classical.P6bPrCubA.ev2_map GroupIso.Classical.P6bPrCubA.tb2_repr
  GroupIso.Classical.P6bPrCubA.tb_repr GroupIso.Classical.P6bPrCubA.sep_coord3
  GroupIso.Classical.P6bPrCubA.sep_coord2 GroupIso.Classical.P6bPrCubA.frobV_single
  GroupIso.Classical.P6bPrCubA.slotVecAdd GroupIso.Classical.P6bPrCubA.slotVec_expand
  GroupIso.Classical.P6bPrCubA.slotL_expand GroupIso.Classical.P6bPrCubA.slotLam
  GroupIso.Classical.P6bPrCubA.slotLam_injective GroupIso.Classical.P6bPrCubA.slotLam_bijective
  GroupIso.Classical.P6bPrCubA.slotBasis GroupIso.Classical.P6bPrCubA.slotBasis_coord

-- `SpCoordB.lean`: Hyperbolic scalings and the twist computation.
#assert_proved GroupIso.Classical.P6bPrCubA.scl GroupIso.Classical.P6bPrCubA.scl_mul_inv
  GroupIso.Classical.P6bPrCubA.scl_ne GroupIso.Classical.P6bPrCubA.sclMap
  GroupIso.Classical.P6bPrCubA.sclMap_basis GroupIso.Classical.P6bPrCubA.sclMap_comp
  GroupIso.Classical.P6bPrCubA.sclGL GroupIso.Classical.P6bPrCubA.sclGL_mulVec
  GroupIso.Classical.P6bPrCubA.sclGL_inv_mulVec GroupIso.Classical.P6bPrCubA.sclGL_mem
  GroupIso.Classical.P6bPrCubA.twist_core

-- `SpCoordC.lean`: Assembly of the symplectic coordinate argument.
#assert_proved GroupIso.Classical.P6bPrCubA.ev3_tmul_ev2 GroupIso.Classical.P6bPrCubA.ev3_kappa₂
  GroupIso.Classical.P6bPrCubA.ev3_kappa₃ GroupIso.Classical.P6bPrCubA.coord_sum
  GroupIso.Classical.P6bPrCubA.pairT GroupIso.Classical.P6bPrCubA.ev2_pairT
  GroupIso.Classical.P6bPrCubA.ev2_coord_pairT GroupIso.Classical.P6bPrCubA.basicRep_apply_eq
  GroupIso.Classical.P6bPrCubA.triF_smul GroupIso.Classical.P6bPrCubA.triF_ptForm
  GroupIso.Classical.P6bPrCubA.triF_cube GroupIso.Classical.P6bPrCubA.bJ_sp
  GroupIso.Classical.P6bPrCubA.bJ_expand GroupIso.Classical.P6bPrCubA.frob_hypGram
  GroupIso.Classical.P6bPrCubA.slotL_basis GroupIso.Classical.P6bPrCubA.pairT_mem
  GroupIso.Classical.P6bPrCubA.ev3_slotBasis GroupIso.Classical.P6bPrCubA.same_symplectic_coord

-- `Pairing/CubicA.lean`: the proved case steps.
#assert_proved GroupIso.Classical.binary_distinct_factors
  GroupIso.Classical.binary_same_symplectic_tri GroupIso.Classical.binary_same_symplectic

-- `Pairing/CubicA.lean`: the reduced case steps.
#assert_proved_modulo GroupIso.Classical.binary_two_factors
  [GroupIso.Classical.binary_two_factors_tri]
#assert_proved_modulo GroupIso.Classical.binary_same_orthogonal
  [GroupIso.Classical.binary_same_orthogonal_tri]
#assert_proved_modulo GroupIso.Classical.binary_same_unitary
  [GroupIso.Classical.binary_same_unitary_tri]
#assert_proved_modulo GroupIso.Classical.binary_same_linear
  [GroupIso.Classical.binary_same_linear_tri]

-- `tensor:binary-insertion-support` modulo the four remaining coordinate arguments.
#assert_proved_modulo GroupIso.Classical.tensor_binary_insertion_support
  [GroupIso.Classical.binary_two_factors_tri, GroupIso.Classical.binary_same_orthogonal_tri,
    GroupIso.Classical.binary_same_unitary_tri, GroupIso.Classical.binary_same_linear_tri]

end GroupIso.Verification
