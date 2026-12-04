import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`, and
waves 16–17 `SL_n(K)` in characteristic `2` and `3`.

Proved in Lean in wave 18, without any citation: the cubes of `Sp(J)` in characteristic `2` and `3`
over every finite field. In a symplectic basis the cube is the pure cube of the standard `Sp_{2m}`
(`W18Ax.sp_setup`). For `p = 3` (`W18Ax.cubic_witness_symplectic_three`, `cubic:ternary-pure-powers`) the
position operators filter it with layers the invariant tensors with zero diagonal `GamP` (simple,
`W18Ax.gamP_simple`: the type `ω₁ + ω₂`), the alternating tensors (a half: the contraction `chA`
onto `V`, the alternating insertion of `V` and the simple layer `KA / AA`,
`W18Ax.alt_layer_simple`: the type `ω₃`) and `V^{[1]}`, so `Γ³V` and the image of `Λ³V` are the
witnesses (`W18Ax.witness_sp3`). For `p = 2` (`W18Ax.cubic_witness_symplectic_two`, `cubic:binary-pure-powers`) `e V^{⊗3}` has layers embedding into `E1` (a half: the contraction `c₁₂`, the insertion
`ins₁₂ + ins₁₃` and the simple layer `K1 / A1`, `W18Ax.e1_layer_simple`: the type `ω₁ + ω₂`) and
`(1 - e) V^{⊗3}` the layers `V^{[1]} ⊗ V` and the alternating tensors, so the two position summands
are the witnesses (`W18Ax.witness_sp2`). The simplicity is proved by long root elements
`1 + E_{aa'}` lowering partner letters, short root elements and signed permutations, without
weights. The residual axiom gains the hypothesis `hsp : ∀ J, F ≠ ClForm.symplectic J` (weaker
axiom; its name, its consumers and their statements are unchanged).
-/

namespace GroupIso.Verification


-- `W18Ax/Cls.lean`: generic classification of simple subquotients along a filtration.
#assert_proved GroupIso.W18Ax.isoClosed_typD GroupIso.W18Ax.isoClosed_typX
  GroupIso.W18Ax.IsoClosed.or GroupIso.W18Ax.Cls.mono GroupIso.W18Ax.cls_half
  GroupIso.W18Ax.cls_halfT GroupIso.W18Ax.cls_simple GroupIso.W18Ax.cls_ext
  GroupIso.W18Ax.cls_ext_rep GroupIso.W18Ax.cls_witness

-- `W18Ax/Pos.lean`: position operators on the cube over an arbitrary index type.
#assert_proved GroupIso.W18Ax.kr_apply3L GroupIso.W18Ax.sw_kr GroupIso.W18Ax.rot_kr
  GroupIso.W18Ax.cyc_kr GroupIso.W18Ax.psi_kr GroupIso.W18Ax.pim_kr GroupIso.W18Ax.om2_kr
  GroupIso.W18Ax.mem_Tp GroupIso.W18Ax.mem_Tm GroupIso.W18Ax.mem_RotK GroupIso.W18Ax.mem_ker_repL
  GroupIso.W18Ax.mem_ker_diagL GroupIso.W18Ax.mem_ker_cyc GroupIso.W18Ax.mem_Gam
  GroupIso.W18Ax.mem_Alt GroupIso.W18Ax.gam_vals GroupIso.W18Ax.alt_vals GroupIso.W18Ax.alt_rep
  GroupIso.W18Ax.allInvL_ker GroupIso.W18Ax.AllInvL.inf GroupIso.W18Ax.allInvL_Tp
  GroupIso.W18Ax.allInvL_Tm GroupIso.W18Ax.allInvL_RotK GroupIso.W18Ax.allInvL_cyc
  GroupIso.W18Ax.allInvL_Gam GroupIso.W18Ax.allInvL_Zp GroupIso.W18Ax.allInvL_Zm
  GroupIso.W18Ax.sum_alt_zero GroupIso.W18Ax.allInvL_Alt GroupIso.W18Ax.cyc_mem_Gam
  GroupIso.W18Ax.cyc_mem_TmRot GroupIso.W18Ax.rot_of_psi GroupIso.W18Ax.pim_mem_Tm
  GroupIso.W18Ax.pim_ker GroupIso.W18Ax.two_ne_zero_of3 GroupIso.W18Ax.cyc_of_rot3
  GroupIso.W18Ax.cyc_diag3 GroupIso.W18Ax.cyc_mem_GamP GroupIso.W18Ax.tm_rep
  GroupIso.W18Ax.cyc_mem_Alt GroupIso.W18Ax.gam_le_zp GroupIso.W18Ax.alt_le_zm
  GroupIso.W18Ax.psi_mem_Alt GroupIso.W18Ax.psi_mem_GamP GroupIso.W18Ax.neg_eq_self2
  GroupIso.W18Ax.cyc_cyc2 GroupIso.W18Ax.cyc_mem_RotK GroupIso.W18Ax.cyc_eq_of_rotK2
  GroupIso.W18Ax.om2_mem_Zp GroupIso.W18Ax.om2_ker GroupIso.W18Ax.om2_mem_Alt
  GroupIso.W18Ax.triL_add1 GroupIso.W18Ax.triL_add2 GroupIso.W18Ax.triL_add3
  GroupIso.W18Ax.triL_sw23 GroupIso.W18Ax.triL_sw12 GroupIso.W18Ax.triL_cube_add
  GroupIso.W18Ax.triL_single GroupIso.W18Ax.triL_cube_sum GroupIso.W18Ax.diagL_kr
  GroupIso.W18Ax.allInvL_GamP GroupIso.W18Ax.biL_sq_add GroupIso.W18Ax.biL_single
  GroupIso.W18Ax.biL_sq_sum GroupIso.W18Ax.phiL_kr

-- `W18Ax/Low.lean`: lowering by long root elements on the symplectic cube.
#assert_proved GroupIso.W18Ax.kr_nested GroupIso.W18Ax.sum_one_add_rv GroupIso.W18Ax.sum_one_add_lv
  GroupIso.W18Ax.isSp_yL GroupIso.W18Ax.isSp_xS GroupIso.W18Ax.kr_yL_apply
  GroupIso.W18Ax.kr_xS_apply GroupIso.W18Ax.nopL_mem GroupIso.W18Ax.nopL_lacks
  GroupIso.W18Ax.nopL_keep GroupIso.W18Ax.nopL_eval1 GroupIso.W18Ax.nopL_eval2
  GroupIso.W18Ax.nopL_eval3 GroupIso.W18Ax.ne_of_cls GroupIso.W18Ax.pt_ne_of_cls
  GroupIso.W18Ax.lowerL3 GroupIso.W18Ax.kr_symT GroupIso.W18Ax.kr_altT GroupIso.W18Ax.symT_add1
  GroupIso.W18Ax.symT_add2 GroupIso.W18Ax.symT_add3 GroupIso.W18Ax.symT_smul1
  GroupIso.W18Ax.symT_smul2 GroupIso.W18Ax.symT_smul3 GroupIso.W18Ax.symT_swap12
  GroupIso.W18Ax.symT_swap23 GroupIso.W18Ax.symT_swap13 GroupIso.W18Ax.altT_add1
  GroupIso.W18Ax.altT_add2 GroupIso.W18Ax.altT_add3 GroupIso.W18Ax.altT_smul1
  GroupIso.W18Ax.altT_smul2 GroupIso.W18Ax.altT_smul3 GroupIso.W18Ax.altT_swap12
  GroupIso.W18Ax.altT_swap23 GroupIso.W18Ax.altT_swap13 GroupIso.W18Ax.altT_rep12
  GroupIso.W18Ax.altT_rep23 GroupIso.W18Ax.altT_rep13 GroupIso.W18Ax.t3_ev_apply
  GroupIso.W18Ax.altT_mem GroupIso.W18Ax.symT_mem GroupIso.W18Ax.hasL3
  GroupIso.W18Ax.alt_eq_of_supportL GroupIso.W18Ax.sym_eq_of_supportL
  GroupIso.W18Ax.mem_of_smul_memL GroupIso.W18Ax.weyl_altT GroupIso.W18Ax.weyl_symT
  GroupIso.W18Ax.xS_ev_a GroupIso.W18Ax.xS_ev_pta GroupIso.W18Ax.xS_ev_other GroupIso.W18Ax.yL_ev_pt
  GroupIso.W18Ax.yL_ev_other

-- `W18Ax/AltHalf.lean`: the alternating half: contraction, insertion, equivariance.
#assert_proved GroupIso.W18Ax.chA_apply GroupIso.W18Ax.insA_apply GroupIso.W18Ax.Jm_anti
  GroupIso.W18Ax.Jm_diag GroupIso.W18Ax.Jm_ne GroupIso.W18Ax.insA_mem GroupIso.W18Ax.insA_kr
  GroupIso.W18Ax.exists_other_cls GroupIso.W18Ax.exists_third_cls GroupIso.W18Ax.insA_inj
  GroupIso.W18Ax.sum_sym_alt GroupIso.W18Ax.sum_lt GroupIso.W18Ax.sum_B_alt GroupIso.W18Ax.isSp_col
  GroupIso.W18Ax.isSp_B GroupIso.W18Ax.sum4_comm GroupIso.W18Ax.chA_kr

-- `W18Ax/AltSimple.lean`: simplicity of the alternating layer `KA / AA` in every characteristic.
#assert_proved GroupIso.W18Ax.distC_perm GroupIso.W18Ax.distC_pt GroupIso.W18Ax.t3_ev_ne
  GroupIso.W18Ax.altT_supp GroupIso.W18Ax.altT_dist_supp GroupIso.W18Ax.altT_self
  GroupIso.W18Ax.pt_false GroupIso.W18Ax.pt_true GroupIso.W18Ax.alt_zero_of GroupIso.W18Ax.conc_alt
  GroupIso.W18Ax.kr_xS_eval_a GroupIso.W18Ax.ins_case GroupIso.W18Ax.Dv_mem GroupIso.W18Ax.rk_inj
  GroupIso.W18Ax.alt_inc_zero GroupIso.W18Ax.altT_nondist GroupIso.W18Ax.altT_eval_P
  GroupIso.W18Ax.genKA GroupIso.W18Ax.alt_layer_simple GroupIso.W18Ax.spInv_KA
  GroupIso.W18Ax.spInv_AA

-- `W18Ax/GamPSimple.lean`: simplicity of the invariant tensors with zero diagonal, characteristic three.
#assert_proved GroupIso.W18Ax.kr_xS_eval_B GroupIso.W18Ax.kr_xS_eval_D GroupIso.W18Ax.conc_symA
  GroupIso.W18Ax.hasD_of_B GroupIso.W18Ax.hasD_of_C GroupIso.W18Ax.hasD_of_E
  GroupIso.W18Ax.gam_zero_of GroupIso.W18Ax.conc_sym GroupIso.W18Ax.gen_aad GroupIso.W18Ax.gen_apd
  GroupIso.W18Ax.gen_aapa GroupIso.W18Ax.symT_triple GroupIso.W18Ax.allSym GroupIso.W18Ax.rk_eq_iff
  GroupIso.W18Ax.wQ_sw GroupIso.W18Ax.gamP_cyc GroupIso.W18Ax.sw_t3 GroupIso.W18Ax.cyc_t3_pair
  GroupIso.W18Ax.sum_t3_ev GroupIso.W18Ax.gamP_le_span GroupIso.W18Ax.gamP_simple

-- `W18Ax/SpWit3.lean`: the witness in coordinates, characteristic three.
#assert_proved GroupIso.W18Ax.inv_comapSp GroupIso.W18Ax.simple_transfer GroupIso.W18Ax.comap_bot_e
  GroupIso.W18Ax.half_alt GroupIso.W18Ax.chA_eq GroupIso.W18Ax.tL_mem GroupIso.W18Ax.tL_zero
  GroupIso.W18Ax.tL_eq GroupIso.W18Ax.witness_sp3

-- `W18Ax/SpSetup.lean`: standard coordinates for the symplectic cube.
#assert_proved GroupIso.W18Ax.sp_setup GroupIso.W18Ax.natRepL_apply GroupIso.W18Ax.frob_map_one
  GroupIso.W18Ax.frob_map_mul GroupIso.W18Ax.occurs_of_intertwiner

-- `W18Ax/SpCube3.lean`: cubes of `Sp(J)` in characteristic three.
#assert_proved GroupIso.W18Ax.twM_one GroupIso.W18Ax.sp_reps
  GroupIso.W18Ax.cubic_witness_symplectic_three

-- `W18Ax/E1Half.lean`: the layer `E1` in characteristic two: insertion, projection, spanning vectors.
#assert_proved GroupIso.W18Ax.sg_two GroupIso.W18Ax.neg_two GroupIso.W18Ax.insE_apply
  GroupIso.W18Ax.insE_mem GroupIso.W18Ax.insE_kr GroupIso.W18Ax.insE_inj GroupIso.W18Ax.card_lt_two
  GroupIso.W18Ax.c12_insE GroupIso.W18Ax.Pm_apply GroupIso.W18Ax.Pm_mem GroupIso.W18Ax.Pm_fix
  GroupIso.W18Ax.Pm_kr GroupIso.W18Ax.Pm_insE GroupIso.W18Ax.kr_uT GroupIso.W18Ax.uT_add1
  GroupIso.W18Ax.uT_add2 GroupIso.W18Ax.uT_add3 GroupIso.W18Ax.uT_smul1 GroupIso.W18Ax.uT_smul2
  GroupIso.W18Ax.uT_smul3 GroupIso.W18Ax.uT_swap23 GroupIso.W18Ax.uT_mem GroupIso.W18Ax.uT_cyc
  GroupIso.W18Ax.uT_rep GroupIso.W18Ax.c12_uT_dist GroupIso.W18Ax.sum_uT_ev GroupIso.W18Ax.ite_rk
  GroupIso.W18Ax.zp_span

-- `W18Ax/E1Conc.lean`: the layer `E1`: concentration.
#assert_proved GroupIso.W18Ax.zp_eq_of_support GroupIso.W18Ax.uT_third GroupIso.W18Ax.weyl_uT
  GroupIso.W18Ax.conc_E GroupIso.W18Ax.zp_zero_of

-- `W18Ax/E1Ins.lean`: the layer `E1`: the insertion case.
#assert_proved GroupIso.W18Ax.insE_valsB GroupIso.W18Ax.insE_valsRel GroupIso.W18Ax.insE_valsMu
  GroupIso.W18Ax.insE_valsC GroupIso.W18Ax.insE_valsE GroupIso.W18Ax.ins_caseE

-- `W18Ax/E1Gen.lean`: the layer `E1`: generation and simplicity of `K1 / A1`.
#assert_proved GroupIso.W18Ax.kr_pT GroupIso.W18Ax.pT_add1 GroupIso.W18Ax.pT_add2
  GroupIso.W18Ax.pT_add3 GroupIso.W18Ax.pT_sub3 GroupIso.W18Ax.pT_sub2 GroupIso.W18Ax.pT_swap23
  GroupIso.W18Ax.pT_cyc GroupIso.W18Ax.pT_rep GroupIso.W18Ax.pT_dist GroupIso.W18Ax.ev_apply'
  GroupIso.W18Ax.Jm_two GroupIso.W18Ax.insE_ev GroupIso.W18Ax.uT_pair GroupIso.W18Ax.Qi_self
  GroupIso.W18Ax.sum_pairs_eq GroupIso.W18Ax.pT_D GroupIso.W18Ax.genB1 GroupIso.W18Ax.genS1
  GroupIso.W18Ax.genB2 GroupIso.W18Ax.genXrel GroupIso.W18Ax.genZ GroupIso.W18Ax.genR3
  GroupIso.W18Ax.genX GroupIso.W18Ax.allP GroupIso.W18Ax.genK1 GroupIso.W18Ax.e1_layer_simple
  GroupIso.W18Ax.spInv_K1 GroupIso.W18Ax.spInv_A1

-- `W18Ax/SpWit2.lean`: the witness in coordinates, characteristic two.
#assert_proved GroupIso.W18Ax.alt_le_gam2 GroupIso.W18Ax.phiL_ker2 GroupIso.W18Ax.half_E1
  GroupIso.W18Ax.witness_sp2

-- `W18Ax/SpCube2.lean`: cubes of `Sp(J)` in characteristic two.
#assert_proved GroupIso.W18Ax.sp_rep2 GroupIso.W18Ax.cubic_witness_symplectic_two

-- The new cases use no cited axiom.
#assert_axioms GroupIso.W18Ax.cubic_witness_symplectic_three [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.W18Ax.cubic_witness_symplectic_two [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
