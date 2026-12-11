import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 14, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–13 proved `SL_n(K)` and `SU(σ, H)` in characteristic
`p > 3`.

Proved in Lean in wave 14, without any citation: the symplectic groups in characteristic `p > 3`
(`W14Ax.cubic_witness_symplectic`: `Sp(J)`, `n ≥ 64`, twisted natural and dual positions with
exponents congruent modulo `[K : F_p]`). The hypothesis `hrest` of the residual axiom now excludes
`3 < p ∧ (F = ClForm.linear ∨ (∃ σ H, F = ClForm.unitary σ H) ∨ ∃ J, F = ClForm.symplectic J)`
(weaker axiom; its name, its consumers and their statements are unchanged). The proof works over
every finite field of characteristic `p > 3`, including `F_5` and `F_7`, where the torus does not
separate the weights: the Cartan elements of the Lie algebra (commutators of the derivations of
root elements, obtained by truncated exponentials) separate them modulo `p ≥ 5`.
-/

namespace GroupIso.Verification

-- `W14Ax/Core.lean`: the cube over a letter type, pure tensors, derivations.
#assert_proved GroupIso.W14Ax.kr_apply GroupIso.W14Ax.kr_mul GroupIso.W14Ax.kr_one
  GroupIso.W14Ax.kr_zero_left GroupIso.W14Ax.kr_zero_mid GroupIso.W14Ax.kr_zero_right
  GroupIso.W14Ax.kr_add_left GroupIso.W14Ax.kr_add_mid GroupIso.W14Ax.kr_add_right
  GroupIso.W14Ax.kr_smul_left GroupIso.W14Ax.kr_smul_mid GroupIso.W14Ax.kr_smul_right
  GroupIso.W14Ax.kr_sub_left GroupIso.W14Ax.kr_sub_mid GroupIso.W14Ax.kr_sub_right
  GroupIso.W14Ax.t3_apply GroupIso.W14Ax.kr_t3 GroupIso.W14Ax.t3_add_left
  GroupIso.W14Ax.t3_add_mid GroupIso.W14Ax.t3_add_right GroupIso.W14Ax.t3_sub_left
  GroupIso.W14Ax.t3_sub_mid GroupIso.W14Ax.t3_sub_right GroupIso.W14Ax.t3_smul_left
  GroupIso.W14Ax.t3_smul_mid GroupIso.W14Ax.t3_smul_right GroupIso.W14Ax.t3_zero_left
  GroupIso.W14Ax.t3_zero_mid GroupIso.W14Ax.t3_zero_right GroupIso.W14Ax.bv_eq_t3
  GroupIso.W14Ax.dv_t3 GroupIso.W14Ax.dv_add GroupIso.W14Ax.dv_smul GroupIso.W14Ax.dv_sub
  GroupIso.W14Ax.dv_lie GroupIso.W14Ax.dv_diagonal GroupIso.W14Ax.kr_one_add
  GroupIso.W14Ax.pres_one GroupIso.W14Ax.pres_add GroupIso.W14Ax.pres_sub GroupIso.W14Ax.pres_smul
  GroupIso.W14Ax.pres_mul GroupIso.W14Ax.pres_pow GroupIso.W14Ax.pres_of_smul
  GroupIso.W14Ax.pres_dv_of_pres

-- `W14Ax/Sp.lean`: standard symplectic coordinates, root vectors, Cartan elements.
#assert_proved GroupIso.W14Ax.pt_pt GroupIso.W14Ax.pt_fst GroupIso.W14Ax.pt_ne
  GroupIso.W14Ax.ne_pt GroupIso.W14Ax.pt_inj GroupIso.W14Ax.eq_pt_iff GroupIso.W14Ax.pt_eq_iff
  GroupIso.W14Ax.ne_of_fst_ne GroupIso.W14Ax.ne_pt_of_fst_ne GroupIso.W14Ax.eq_or_eq_pt
  GroupIso.W14Ax.sg_pt GroupIso.W14Ax.sg_mul_self GroupIso.W14Ax.sg_ne_zero
  GroupIso.W14Ax.Jm_apply GroupIso.W14Ax.isSp_one_add GroupIso.W14Ax.sum_eq_pt
  GroupIso.W14Ax.isLie_iff GroupIso.W14Ax.rv_apply GroupIso.W14Ax.eq_pt_comm
  GroupIso.W14Ax.isLie_rv GroupIso.W14Ax.rv_sq GroupIso.W14Ax.lv_apply GroupIso.W14Ax.isLie_lv
  GroupIso.W14Ax.lv_sq GroupIso.W14Ax.mulVec_ev GroupIso.W14Ax.rv_ev_b GroupIso.W14Ax.rv_ev_pta
  GroupIso.W14Ax.rv_ev_other GroupIso.W14Ax.lv_ev GroupIso.W14Ax.pres_dv GroupIso.W14Ax.pres_dv_rv
  GroupIso.W14Ax.pres_dv_lv GroupIso.W14Ax.wz_pt GroupIso.W14Ax.lv_comm GroupIso.W14Ax.pres_wt

-- `W14Ax/Proj.lean`: weight separation modulo `p ≥ 5` and the weight projections.
#assert_proved GroupIso.W14Ax.intCast_pow_pred GroupIso.W14Ax.sum_abs_wz GroupIso.W14Ax.sum_wz
  GroupIso.W14Ax.sgz_cases GroupIso.W14Ax.wt_eq_of_dvd GroupIso.W14Ax.wt_eq_of_cast
  GroupIso.W14Ax.prjM_mulVec GroupIso.W14Ax.pres_prjS GroupIso.W14Ax.pres_prj
  GroupIso.W14Ax.prj_mem GroupIso.W14Ax.sum_prj

-- `W14Ax/Weights.lean`: the four kinds of weights and the weight shifts of root vectors.
#assert_proved GroupIso.W14Ax.wz_apply GroupIso.W14Ax.sgz_cases' GroupIso.W14Ax.letter_eq
  GroupIso.W14Ax.sgz_pt GroupIso.W14Ax.wz_self GroupIso.W14Ax.wz_of_eq GroupIso.W14Ax.wz_of_ne
  GroupIso.W14Ax.wz_inj GroupIso.W14Ax.form4_or_noPair GroupIso.W14Ax.wt_of_form4
  GroupIso.W14Ax.not_form4_of_noPair GroupIso.W14Ax.form4_unique GroupIso.W14Ax.eq_of_same_class
  GroupIso.W14Ax.wz_eq_of_noPair GroupIso.W14Ax.wt_fst_of_noPair GroupIso.W14Ax.wt_snd_of_noPair
  GroupIso.W14Ax.wt_thd_of_noPair GroupIso.W14Ax.ind_cases GroupIso.W14Ax.ind_symm
  GroupIso.W14Ax.ind_01 GroupIso.W14Ax.ind_eq_one GroupIso.W14Ax.ind_self
  GroupIso.W14Ax.class_eq_of_wt GroupIso.W14Ax.form4_of_wt GroupIso.W14Ax.eq_of_wt_T3
  GroupIso.W14Ax.ind_eq_zero GroupIso.W14Ax.ind_of_ne GroupIso.W14Ax.pos_T2
  GroupIso.W14Ax.eq_of_wt_T2 GroupIso.W14Ax.pos_T1 GroupIso.W14Ax.eq_of_wt_T1
  GroupIso.W14Ax.supp_dv GroupIso.W14Ax.rv_shift GroupIso.W14Ax.lv_shift

-- `W14Ax/Contract.lean`: contractions, insertions and root vectors in coordinates.
#assert_proved GroupIso.W14Ax.c12_apply GroupIso.W14Ax.c13_apply GroupIso.W14Ax.c23_apply
  GroupIso.W14Ax.c23_bv GroupIso.W14Ax.c13_bv GroupIso.W14Ax.c12_bv GroupIso.W14Ax.ins23_apply
  GroupIso.W14Ax.ins13_apply GroupIso.W14Ax.ins12_apply GroupIso.W14Ax.kr_X11_apply
  GroupIso.W14Ax.kr_1X1_apply GroupIso.W14Ax.kr_11X_apply GroupIso.W14Ax.dv_apply
  GroupIso.W14Ax.sum_rv GroupIso.W14Ax.sum_lv GroupIso.W14Ax.dv_rv_apply
  GroupIso.W14Ax.dv_lv_apply

-- `W14Ax/Equivar.lean`: equivariance of the contractions and insertions.
#assert_proved GroupIso.W14Ax.Jm_mulVec GroupIso.W14Ax.om_eq GroupIso.W14Ax.dot_mulVec_mulVec
  GroupIso.W14Ax.om_kr GroupIso.W14Ax.om_dv GroupIso.W14Ax.Jm_mul_Jm
  GroupIso.W14Ax.isSp_mul_transpose GroupIso.W14Ax.sum_sg_mul GroupIso.W14Ax.c23_t3
  GroupIso.W14Ax.c13_t3 GroupIso.W14Ax.c12_t3 GroupIso.W14Ax.lin_ext_t3 GroupIso.W14Ax.c23_kr
  GroupIso.W14Ax.c13_kr GroupIso.W14Ax.c12_kr GroupIso.W14Ax.c23_dv GroupIso.W14Ax.c13_dv
  GroupIso.W14Ax.c12_dv GroupIso.W14Ax.kr_apply3 GroupIso.W14Ax.ins23_kr GroupIso.W14Ax.ins13_kr
  GroupIso.W14Ax.ins12_kr

-- `W14Ax/Reach4.lean`: vectors of weight `ε_a` killed by raising root vectors.
#assert_proved GroupIso.W14Ax.sg_cases GroupIso.W14Ax.exists_fin_ne3 GroupIso.W14Ax.const_of_pt
  GroupIso.W14Ax.t4_reach

-- `W14Ax/Gen4.lean`: generation of the weight `ε_a` modulo the contractions.
#assert_proved GroupIso.W14Ax.rv_ev_pt' GroupIso.W14Ax.dv_bv GroupIso.W14Ax.gen4

-- `W14Ax/Low.lean`: the weights `3ε_a`, `2ε_a + ε_b`, `ε_a + ε_b + ε_c`.
#assert_proved GroupIso.W14Ax.supp_congr GroupIso.W14Ax.low_C GroupIso.W14Ax.low_B
  GroupIso.W14Ax.low_A GroupIso.W14Ax.noPair_cases GroupIso.W14Ax.wt_T1 GroupIso.W14Ax.wt_T2a
  GroupIso.W14Ax.wt_T2b GroupIso.W14Ax.wt_T2c GroupIso.W14Ax.wt_T3 GroupIso.W14Ax.supp_T1_of_T4
  GroupIso.W14Ax.supp_T2_of_T4 GroupIso.W14Ax.supp_T2_of_T1 GroupIso.W14Ax.supp_T2_of_T1'
  GroupIso.W14Ax.supp_T3_of_T2

-- `W14Ax/Simple.lean`: the simplicity criterion for a contraction-kernel layer.
#assert_proved GroupIso.W14Ax.supp_pj GroupIso.W14Ax.Layer.eq_of_mem
  GroupIso.W14Ax.Layer.rangeE_inv GroupIso.W14Ax.Layer.KX_inv GroupIso.W14Ax.Layer.rangeι_inv
  GroupIso.W14Ax.Layer.AX_inv GroupIso.W14Ax.Layer.gen GroupIso.W14Ax.Layer.chain_T2
  GroupIso.W14Ax.Layer.chain_T1 GroupIso.W14Ax.Layer.reach GroupIso.W14Ax.Layer.simple

-- `W14Ax/Weyl.lean`: signed permutation matrices in `Sp`.
#assert_proved GroupIso.W14Ax.wm_ev GroupIso.W14Ax.wσ_pt GroupIso.W14Ax.wσ_inj
  GroupIso.W14Ax.entry_eq_dot GroupIso.W14Ax.om_ev GroupIso.W14Ax.isSp_of_om
  GroupIso.W14Ax.wsg_mul GroupIso.W14Ax.sg_wσ GroupIso.W14Ax.isSp_wm
  GroupIso.W14Ax.exists_perm_ext GroupIso.W14Ax.inj3' GroupIso.W14Ax.exists_weyl3
  GroupIso.W14Ax.weyl_bv

-- `W14Ax/Pos.lean`: position permutations and the position idempotents.
#assert_proved GroupIso.W14Ax.P12_apply GroupIso.W14Ax.P13_apply GroupIso.W14Ax.P23_apply
  GroupIso.W14Ax.C1_apply GroupIso.W14Ax.C2_apply GroupIso.W14Ax.P12_t3 GroupIso.W14Ax.P13_t3
  GroupIso.W14Ax.P23_t3 GroupIso.W14Ax.C1_t3 GroupIso.W14Ax.C2_t3 GroupIso.W14Ax.P12_bv
  GroupIso.W14Ax.P13_bv GroupIso.W14Ax.P23_bv GroupIso.W14Ax.C1_bv GroupIso.W14Ax.C2_bv
  GroupIso.W14Ax.perm_comm_kr GroupIso.W14Ax.P12_kr GroupIso.W14Ax.P13_kr GroupIso.W14Ax.P23_kr
  GroupIso.W14Ax.C1_kr GroupIso.W14Ax.C2_kr GroupIso.W14Ax.perm_comm_dv GroupIso.W14Ax.P12_dv
  GroupIso.W14Ax.P13_dv GroupIso.W14Ax.P23_dv GroupIso.W14Ax.C1_dv GroupIso.W14Ax.C2_dv
  GroupIso.W14Ax.Es_apply GroupIso.W14Ax.Ea_apply GroupIso.W14Ax.E1_apply GroupIso.W14Ax.E2_apply
  GroupIso.W14Ax.six_ne_zero' GroupIso.W14Ax.E_sum GroupIso.W14Ax.Es_idem GroupIso.W14Ax.Ea_idem
  GroupIso.W14Ax.E1_idem GroupIso.W14Ax.E2_idem GroupIso.W14Ax.Es_Ea GroupIso.W14Ax.Es_E1
  GroupIso.W14Ax.Ea_E1 GroupIso.W14Ax.Es_kr GroupIso.W14Ax.Ea_kr GroupIso.W14Ax.E1_kr
  GroupIso.W14Ax.E2_kr GroupIso.W14Ax.Es_dv GroupIso.W14Ax.Ea_dv GroupIso.W14Ax.E1_dv
  GroupIso.W14Ax.E2_dv

-- `W14Ax/Summand.lean`: contractions, insertions and generators on the summands.
#assert_proved GroupIso.W14Ax.om_antisymm GroupIso.W14Ax.Jm_antisymm GroupIso.W14Ax.P12_ins12
  GroupIso.W14Ax.P23_ins12 GroupIso.W14Ax.C1_ins12 GroupIso.W14Ax.P12_ins13
  GroupIso.W14Ax.c12_perm_t3 GroupIso.W14Ax.c13_perm_t3 GroupIso.W14Ax.c23_perm_t3
  GroupIso.W14Ax.contr_ext GroupIso.W14Ax.c12_Es GroupIso.W14Ax.c13_Es GroupIso.W14Ax.c23_Es
  GroupIso.W14Ax.c13_Ea GroupIso.W14Ax.c23_Ea GroupIso.W14Ax.c12_E1 GroupIso.W14Ax.c23_E1
  GroupIso.W14Ax.c23_E2 GroupIso.W14Ax.c12_E2 GroupIso.W14Ax.Es_P12 GroupIso.W14Ax.Es_P13
  GroupIso.W14Ax.Es_P23 GroupIso.W14Ax.Es_C1 GroupIso.W14Ax.Ea_P12 GroupIso.W14Ax.Ea_P13
  GroupIso.W14Ax.Ea_P23 GroupIso.W14Ax.Ea_C1 GroupIso.W14Ax.E1_P12 GroupIso.W14Ax.E2_P12
  GroupIso.W14Ax.eq_zero_of_eq_neg GroupIso.W14Ax.E1_P23_of_sym GroupIso.W14Ax.E2_P23_of_anti
  GroupIso.W14Ax.P13_ins13 GroupIso.W14Ax.Es_ins12 GroupIso.W14Ax.Es_ins13 GroupIso.W14Ax.Es_ins23
  GroupIso.W14Ax.Ea_ins13 GroupIso.W14Ax.Ea_ins23 GroupIso.W14Ax.E1_ins12 GroupIso.W14Ax.E1_ins23
  GroupIso.W14Ax.E2_ins23 GroupIso.W14Ax.E2_ins12 GroupIso.W14Ax.comap_inv
  GroupIso.W14Ax.comap_pres GroupIso.W14Ax.mem_of_smul_mem GroupIso.W14Ax.weyl_move
  GroupIso.W14Ax.move_aab GroupIso.W14Ax.move_aba GroupIso.W14Ax.move_aaa GroupIso.W14Ax.move_abc

-- `W14Ax/Layers.lean`: the four position summands satisfy the criterion.
#assert_proved GroupIso.W14Ax.decomp_T2 GroupIso.W14Ax.P12_alt GroupIso.W14Ax.P13_alt
  GroupIso.W14Ax.P23_alt GroupIso.W14Ax.C1_alt GroupIso.W14Ax.C2_alt GroupIso.W14Ax.alt_ne_zero
  GroupIso.W14Ax.Ea_bv GroupIso.W14Ax.low_ccc GroupIso.W14Ax.low_ccd GroupIso.W14Ax.low_cdc
  GroupIso.W14Ax.genAll_of GroupIso.W14Ax.gen_sym GroupIso.W14Ax.layer_sym GroupIso.W14Ax.Ea_fix12
  GroupIso.W14Ax.Ea_fix13 GroupIso.W14Ax.Ea_fix23 GroupIso.W14Ax.gen_alt GroupIso.W14Ax.layer_alt
  GroupIso.W14Ax.E1_fix GroupIso.W14Ax.gen_E1 GroupIso.W14Ax.layer_E1 GroupIso.W14Ax.E2_fix12
  GroupIso.W14Ax.E2_cyc GroupIso.W14Ax.E2_alt GroupIso.W14Ax.gen_E2 GroupIso.W14Ax.layer_E2

-- `W14Ax/Witness.lean`: classification along the summands, witness in coordinates.
#assert_proved GroupIso.W14Ax.classify_idem GroupIso.W14Ax.classify_four
  GroupIso.W14Ax.witness_of_half GroupIso.W14Ax.inj_of_eval GroupIso.W14Ax.inj_alt
  GroupIso.W14Ax.inj_E1 GroupIso.W14Ax.inj_E2 GroupIso.W14Ax.half_of_layer
  GroupIso.W14Ax.conj_comm GroupIso.W14Ax.range_conj GroupIso.W14Ax.witness_sp

-- `W14Ax/SpCoords.lean`: symplectic slots in standard coordinates.
#assert_proved GroupIso.W14Ax.spG_iff GroupIso.W14Ax.twM_transpose GroupIso.W14Ax.twJ_valid
  GroupIso.W14Ax.twM_sp GroupIso.W14Ax.twM_inv_twM GroupIso.W14Ax.twM_twM_inv
  GroupIso.W14Ax.exists_sp_untwist GroupIso.W14Ax.J0_submatrix GroupIso.W14Ax.exists_stdCoords
  GroupIso.W14Ax.slot_sp

-- `W14Ax/SpCube.lean`: the witnesses for `Sp(J)`, `p > 3`.
#assert_proved GroupIso.W14Ax.sRep_symplectic GroupIso.W14Ax.cubic_witness_symplectic

-- The symplectic case uses no cited axiom.
#assert_axioms GroupIso.W14Ax.cubic_witness_symplectic [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
