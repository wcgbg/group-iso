import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 15, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–14 proved `SL_n(K)`, `SU(σ, H)` and `Sp(J)` in
characteristic `p > 3`.

Proved in Lean in wave 15, without any citation: the orthogonal groups in characteristic `p > 3`
(`W15Ax.cubic_witness_orthogonal`: `Ω(Q)`, `n ≥ 64`, Witt index `≥ 32`, twisted natural and dual
positions with exponents congruent modulo `[K : F_p]`). The hypothesis `hrest` of the residual
axiom is now `p ≤ 3` (weaker axiom: only characteristic `2` and `3` remain; its name, its
consumers and their statements are unchanged). The proof uses coordinates of `32` hyperbolic pairs
and an orthogonal anisotropic part of any dimension; the root elements of `Ω(Q) = [O(Q), O(Q)]` are
commutators of isometries, the short root vectors sums of two square-zero ones, and for `p = 5` the
weights are separated by a parity element (a commutator) as well as the Cartan elements.
-/

namespace GroupIso.Verification

-- `W15Ax/Pos.lean`: the position action of `S₃` on a cube over a general letter type.
#assert_proved GroupIso.W15Ax.P12_apply GroupIso.W15Ax.P13_apply GroupIso.W15Ax.P23_apply
  GroupIso.W15Ax.C1_apply GroupIso.W15Ax.C2_apply GroupIso.W15Ax.P12_t3 GroupIso.W15Ax.P13_t3
  GroupIso.W15Ax.P23_t3 GroupIso.W15Ax.C1_t3 GroupIso.W15Ax.C2_t3 GroupIso.W15Ax.P12_bv
  GroupIso.W15Ax.P13_bv GroupIso.W15Ax.P23_bv GroupIso.W15Ax.C1_bv GroupIso.W15Ax.C2_bv
  GroupIso.W15Ax.lin_ext_t3 GroupIso.W15Ax.kr_X11_apply GroupIso.W15Ax.kr_1X1_apply
  GroupIso.W15Ax.kr_11X_apply GroupIso.W15Ax.dv_apply GroupIso.W15Ax.kr_apply3 GroupIso.W15Ax.dv_bv
  GroupIso.W15Ax.mulVec_ev GroupIso.W15Ax.perm_comm_kr GroupIso.W15Ax.P12_kr GroupIso.W15Ax.P13_kr
  GroupIso.W15Ax.P23_kr GroupIso.W15Ax.C1_kr GroupIso.W15Ax.C2_kr GroupIso.W15Ax.perm_comm_dv
  GroupIso.W15Ax.P12_dv GroupIso.W15Ax.P13_dv GroupIso.W15Ax.P23_dv GroupIso.W15Ax.C1_dv
  GroupIso.W15Ax.C2_dv GroupIso.W15Ax.Es_apply GroupIso.W15Ax.Ea_apply GroupIso.W15Ax.E1_apply
  GroupIso.W15Ax.E2_apply GroupIso.W15Ax.six_ne_zero' GroupIso.W15Ax.E_sum GroupIso.W15Ax.Es_idem
  GroupIso.W15Ax.Ea_idem GroupIso.W15Ax.E1_idem GroupIso.W15Ax.E2_idem GroupIso.W15Ax.Es_Ea
  GroupIso.W15Ax.Es_E1 GroupIso.W15Ax.Ea_E1 GroupIso.W15Ax.Es_kr GroupIso.W15Ax.Ea_kr
  GroupIso.W15Ax.E1_kr GroupIso.W15Ax.E2_kr GroupIso.W15Ax.Es_dv GroupIso.W15Ax.Ea_dv
  GroupIso.W15Ax.E1_dv GroupIso.W15Ax.E2_dv

-- `W15Ax/OLet.lean`: orthogonal letters, the standard symmetric form, root vectors in `Ω`.
#assert_proved GroupIso.W15Ax.ptO_inl GroupIso.W15Ax.ptO_inr GroupIso.W15Ax.clO_inl
  GroupIso.W15Ax.clO_inr GroupIso.W15Ax.ptO_ptO GroupIso.W15Ax.clO_ptO GroupIso.W15Ax.ptO_eq_iff
  GroupIso.W15Ax.eq_ptO_comm GroupIso.W15Ax.ptO_inj GroupIso.W15Ax.ne_of_clO_ne
  GroupIso.W15Ax.ne_ptO_of_clO_ne GroupIso.W15Ax.eq_or_eq_ptO GroupIso.W15Ax.gs_inl
  GroupIso.W15Ax.gs_inr GroupIso.W15Ax.gs_ptO GroupIso.W15Ax.gs_ne_zero GroupIso.W15Ax.Go_apply
  GroupIso.W15Ax.Go_symm GroupIso.W15Ax.Go_transpose GroupIso.W15Ax.sum_eq_ptO
  GroupIso.W15Ax.mul_Go_apply GroupIso.W15Ax.Go_mul_apply GroupIso.W15Ax.isLieO_iff
  GroupIso.W15Ax.isO_one_add GroupIso.W15Ax.R_apply GroupIso.W15Ax.isLie_R GroupIso.W15Ax.R_mul_R
  GroupIso.W15Ax.R_swap GroupIso.W15Ax.hs_mul_hs GroupIso.W15Ax.isO_hs GroupIso.W15Ax.hs_R_hs
  GroupIso.W15Ax.comm_one_add GroupIso.W15Ax.pres_dv_of_conj GroupIso.W15Ax.two_ne_zero_of_12
  GroupIso.W15Ax.pres_R_hh GroupIso.W15Ax.exists_other GroupIso.W15Ax.lie_comb
  GroupIso.W15Ax.hs_comb GroupIso.W15Ax.sq_comb_hz GroupIso.W15Ax.pres_R_hz GroupIso.W15Ax.pres_R

-- `W15Ax/OProj.lean`: weights, Cartan elements, the parity element for `p = 5`, weight projections.
#assert_proved GroupIso.W15Ax.wzO_inl GroupIso.W15Ax.wzO_inr GroupIso.W15Ax.wzO_ptO
  GroupIso.W15Ax.abs_wzO_le GroupIso.W15Ax.abs_wtO_le GroupIso.W15Ax.single_mul_single'
  GroupIso.W15Ax.R_hh GroupIso.W15Ax.hw_eq GroupIso.W15Ax.cartan GroupIso.W15Ax.pres_wt
  GroupIso.W15Ax.sw_sw GroupIso.W15Ax.sw_ptO GroupIso.W15Ax.gs_sw GroupIso.W15Ax.swp_mul_apply
  GroupIso.W15Ax.mul_swp_apply GroupIso.W15Ax.swp_mul_swp GroupIso.W15Ax.isO_swp
  GroupIso.W15Ax.diag_swp_diag_swp GroupIso.W15Ax.tdg_eq_comm GroupIso.W15Ax.pres_tdg
  GroupIso.W15Ax.kr_tdg GroupIso.W15Ax.wtO_eq_of GroupIso.W15Ax.prjO_mulVec
  GroupIso.W15Ax.neg_one_zpow_cases GroupIso.W15Ax.eW_eq GroupIso.W15Ax.pres_prjS
  GroupIso.W15Ax.pres_prjO GroupIso.W15Ax.prjO_mem GroupIso.W15Ax.sum_prjO GroupIso.W15Ax.suppO_dv
  GroupIso.W15Ax.R_shift GroupIso.W15Ax.suppO_dv_R

-- `W15Ax/OContract.lean`: contractions and insertions of the orthogonal cube.
#assert_proved GroupIso.W15Ax.Go_mulVec GroupIso.W15Ax.om_eq GroupIso.W15Ax.om_symm
  GroupIso.W15Ax.om_kr GroupIso.W15Ax.om_dv GroupIso.W15Ax.c12_apply GroupIso.W15Ax.c13_apply
  GroupIso.W15Ax.c23_apply GroupIso.W15Ax.c23_bv GroupIso.W15Ax.c13_bv GroupIso.W15Ax.c12_bv
  GroupIso.W15Ax.c23_t3 GroupIso.W15Ax.c13_t3 GroupIso.W15Ax.c12_t3 GroupIso.W15Ax.c23_kr
  GroupIso.W15Ax.c13_kr GroupIso.W15Ax.c12_kr GroupIso.W15Ax.c23_dv GroupIso.W15Ax.c13_dv
  GroupIso.W15Ax.c12_dv GroupIso.W15Ax.Hm_apply GroupIso.W15Ax.Hm_symm GroupIso.W15Ax.Go_mul_Hm
  GroupIso.W15Ax.Hm_mul_Go GroupIso.W15Ax.isO_mul_transpose GroupIso.W15Ax.sum_gs_mul
  GroupIso.W15Ax.ins23_apply GroupIso.W15Ax.ins13_apply GroupIso.W15Ax.ins12_apply
  GroupIso.W15Ax.ins23_kr GroupIso.W15Ax.ins13_kr GroupIso.W15Ax.ins12_kr GroupIso.W15Ax.lie_Hm
  GroupIso.W15Ax.lie_Hm_apply GroupIso.W15Ax.ins23_dv GroupIso.W15Ax.ins13_dv
  GroupIso.W15Ax.ins12_dv GroupIso.W15Ax.c12_perm_t3 GroupIso.W15Ax.c13_perm_t3
  GroupIso.W15Ax.c23_perm_t3 GroupIso.W15Ax.contr_ext GroupIso.W15Ax.c13_Es GroupIso.W15Ax.c23_Es
  GroupIso.W15Ax.c12_Ea GroupIso.W15Ax.c13_Ea GroupIso.W15Ax.c23_Ea GroupIso.W15Ax.c23_E1
  GroupIso.W15Ax.c12_E1 GroupIso.W15Ax.c12_E2 GroupIso.W15Ax.c23_E2 GroupIso.W15Ax.P12_ins12
  GroupIso.W15Ax.P23_ins12 GroupIso.W15Ax.C1_ins12 GroupIso.W15Ax.P12_ins13 GroupIso.W15Ax.P13_ins13
  GroupIso.W15Ax.P23_ins23 GroupIso.W15Ax.Es_P12 GroupIso.W15Ax.Es_P13 GroupIso.W15Ax.Es_P23
  GroupIso.W15Ax.Es_C1 GroupIso.W15Ax.Ea_P12 GroupIso.W15Ax.Ea_P13 GroupIso.W15Ax.Ea_P23
  GroupIso.W15Ax.E1_P12 GroupIso.W15Ax.E2_P12 GroupIso.W15Ax.eq_zero_of_eq_neg
  GroupIso.W15Ax.Es_ins13 GroupIso.W15Ax.Es_ins23 GroupIso.W15Ax.Ea_ins12 GroupIso.W15Ax.Ea_ins13
  GroupIso.W15Ax.Ea_ins23 GroupIso.W15Ax.E1_ins23 GroupIso.W15Ax.E2_ins23 GroupIso.W15Ax.E2_ins12
  GroupIso.W15Ax.E1_ins12

-- `W15Ax/OGen.lean`: generation of the contraction kernels.
#assert_proved GroupIso.W15Ax.single_ev GroupIso.W15Ax.R_ev GroupIso.W15Ax.dvR_bv
  GroupIso.W15Ax.exists_fin_ne3' GroupIso.W15Ax.exists_class_ne GroupIso.W15Ax.rep1
  GroupIso.W15Ax.rep2 GroupIso.W15Ax.rep3 GroupIso.W15Ax.npo_cl GroupIso.W15Ax.npc
  GroupIso.W15Ax.npw GroupIso.W15Ax.nec GroupIso.W15Ax.allNP GroupIso.W15Ax.GenHyp.comap
  GroupIso.W15Ax.GenHyp.comap12 GroupIso.W15Ax.GenHyp.comapC2 GroupIso.W15Ax.GenHyp.comap23
  GroupIso.W15Ax.GenHyp.comap13 GroupIso.W15Ax.rel_hh GroupIso.W15Ax.rel_hz GroupIso.W15Ax.rel_p1
  GroupIso.W15Ax.rel_p2 GroupIso.W15Ax.rel_p3 GroupIso.W15Ax.rel_diag GroupIso.W15Ax.rel_zzz
  GroupIso.W15Ax.mkQ_eq_of_sub GroupIso.W15Ax.gen_all

-- `W15Ax/OWeights.lean`: weight spaces of the orthogonal cube.
#assert_proved GroupIso.W15Ax.nrm_add_le GroupIso.W15Ax.nrm_wz GroupIso.W15Ax.nrm_zero
  GroupIso.W15Ax.csum_wz GroupIso.W15Ax.csum_add GroupIso.W15Ax.wtO_eq GroupIso.W15Ax.nrm_wzO_le
  GroupIso.W15Ax.nrm_le_two_of_isZ GroupIso.W15Ax.nrm_T3 GroupIso.W15Ax.abs_sum_of_disjoint
  GroupIso.W15Ax.nrm_T2 GroupIso.W15Ax.nrm_B GroupIso.W15Ax.nrm_T1 GroupIso.W15Ax.all_inl_of_nrm
  GroupIso.W15Ax.wtO_inl GroupIso.W15Ax.eqO_T3 GroupIso.W15Ax.eqO_T2 GroupIso.W15Ax.eqO_T1
  GroupIso.W15Ax.wzO_add_of_cancel GroupIso.W15Ax.cancel_of_wz GroupIso.W15Ax.csum_odd
  GroupIso.W15Ax.eqO_C GroupIso.W15Ax.eqO_D GroupIso.W15Ax.eqO_B

-- `W15Ax/OLow.lean`: the weights `3ε_a`, `2ε_a + ε_b`, `ε_a + ε_b + ε_c`.
#assert_proved GroupIso.W15Ax.sum_R GroupIso.W15Ax.dvR_apply GroupIso.W15Ax.altO_ne_zero
  GroupIso.W15Ax.lowO_C GroupIso.W15Ax.lowO_B GroupIso.W15Ax.lowO_A GroupIso.W15Ax.decompO_T2
  GroupIso.W15Ax.suppO_congr GroupIso.W15Ax.suppO_T2_of_T1 GroupIso.W15Ax.suppO_T2_of_T1'
  GroupIso.W15Ax.suppO_T3_of_T2 GroupIso.W15Ax.suppO_T1_of_C GroupIso.W15Ax.suppO_T2_of_C
  GroupIso.W15Ax.suppO_B_of_C GroupIso.W15Ax.suppO_B_of_D GroupIso.W15Ax.suppO_B_of_DD
  GroupIso.W15Ax.suppO_T_of_B

-- `W15Ax/OReach.lean`: weight vectors of weight `ε_a` and `0` killed by raising root vectors.
#assert_proved GroupIso.W15Ax.constO GroupIso.W15Ax.constO' GroupIso.W15Ax.ne6
  GroupIso.W15Ax.t4o_reach GroupIso.W15Ax.insZ_apply GroupIso.W15Ax.t0o_reach

-- `W15Ax/OLayer.lean`: the simplicity criterion for a contraction-kernel layer.
#assert_proved GroupIso.W15Ax.LayerO.eq_of_mem GroupIso.W15Ax.LayerO.KX_pres
  GroupIso.W15Ax.LayerO.AX_pres GroupIso.W15Ax.LayerO.pres_R GroupIso.W15Ax.LayerO.gen
  GroupIso.W15Ax.LayerO.pres_hh GroupIso.W15Ax.LayerO.chain_T2 GroupIso.W15Ax.LayerO.chain_T1
  GroupIso.W15Ax.class_ne_of GroupIso.W15Ax.LayerO.chain_B GroupIso.W15Ax.LayerO.chain_B'
  GroupIso.W15Ax.LayerO.ins_mem GroupIso.W15Ax.LayerO.reachC GroupIso.W15Ax.LayerO.insZ_mem
  GroupIso.W15Ax.dvR_ins_zero GroupIso.W15Ax.LayerO.reachD GroupIso.W15Ax.triple_cases
  GroupIso.W15Ax.LayerO.reach GroupIso.W15Ax.LayerO.simple

-- `W15Ax/OMove.lean`: moving basis tensors between letters by root vectors.
#assert_proved GroupIso.W15Ax.exists_fresh GroupIso.W15Ax.card6 GroupIso.W15Ax.fresh6
  GroupIso.W15Ax.mv1 GroupIso.W15Ax.mv2 GroupIso.W15Ax.mv3 GroupIso.W15Ax.mem_of_smul_mem'
  GroupIso.W15Ax.mv_cc GroupIso.W15Ax.mv_cbc GroupIso.W15Ax.mv_ccc GroupIso.W15Ax.mv_abc
  GroupIso.W15Ax.mv_aab GroupIso.W15Ax.mv_aba GroupIso.W15Ax.mv_aaa

-- `W15Ax/OLayers.lean`: the four position summands satisfy the criterion.
#assert_proved GroupIso.W15Ax.P12_altO GroupIso.W15Ax.P13_altO GroupIso.W15Ax.P23_altO
  GroupIso.W15Ax.C1_altO GroupIso.W15Ax.C2_altO GroupIso.W15Ax.Ea_bvO GroupIso.W15Ax.Ea_fix12
  GroupIso.W15Ax.Ea_fix13 GroupIso.W15Ax.Ea_fix23 GroupIso.W15Ax.E1_P23_of_sym GroupIso.W15Ax.E1_fix
  GroupIso.W15Ax.E2_fix12 GroupIso.W15Ax.E2_cyc GroupIso.W15Ax.E2_altO GroupIso.W15Ax.memY_of_smul
  GroupIso.W15Ax.genAllO_of GroupIso.W15Ax.comapO_pres GroupIso.W15Ax.low_ccc GroupIso.W15Ax.low_ccd
  GroupIso.W15Ax.low_cdc GroupIso.W15Ax.gen_symO GroupIso.W15Ax.layerO_sym GroupIso.W15Ax.gen_altO
  GroupIso.W15Ax.layerO_alt GroupIso.W15Ax.gen_E1O GroupIso.W15Ax.layerO_E1 GroupIso.W15Ax.gen_E2O
  GroupIso.W15Ax.layerO_E2

-- `W15Ax/OWitness.lean`: classification along the summands, witness in coordinates.
#assert_proved GroupIso.W15Ax.classify_idemO GroupIso.W15Ax.classify_fourO
  GroupIso.W15Ax.witness_of_halfO GroupIso.W15Ax.inj_of_evalO GroupIso.W15Ax.exists_hyp_ne
  GroupIso.W15Ax.inj_facts GroupIso.W15Ax.inj_symO GroupIso.W15Ax.inj_E1O GroupIso.W15Ax.inj_E2O
  GroupIso.W15Ax.half_of_layerO GroupIso.W15Ax.conj_commO GroupIso.W15Ax.range_conjO
  GroupIso.W15Ax.witness_om

-- `W15Ax/OCoords.lean`: standard orthogonal coordinates, twists, slots.
#assert_proved GroupIso.W15Ax.exists_diag GroupIso.W15Ax.stdB_val GroupIso.W15Ax.bil_sum_left
  GroupIso.W15Ax.bil_sum_right GroupIso.W15Ax.exists_orth_family GroupIso.W15Ax.exists_stdCoordsO
  GroupIso.W15Ax.twR_mul GroupIso.W15Ax.twR_transpose GroupIso.W15Ax.twR_one
  GroupIso.W15Ax.twR_eq_twM GroupIso.W15Ax.twR_Go GroupIso.W15Ax.twM_inv_twM'
  GroupIso.W15Ax.twM_twM_inv' GroupIso.W15Ax.exists_oG_untwist GroupIso.W15Ax.slot_om

-- `W15Ax/OCube.lean`: the witnesses for `Ω(Q)`, `p > 3`.
#assert_proved GroupIso.W15Ax.sRep_orthogonal GroupIso.W15Ax.cubic_witness_orthogonal

-- The orthogonal case uses no cited axiom.
#assert_axioms GroupIso.W15Ax.cubic_witness_orthogonal [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
