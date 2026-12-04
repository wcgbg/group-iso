import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`.

Proved in Lean in wave 16, without any citation: for `SL_n(K)`, the pure cubes (three natural or
three dual positions) in characteristic `3` (`W16Ax.cubic_witness_linear_char3`, `cubic:ternary-pure-powers`: the witnesses `Γ³V` and the image of `Λ³V`) and in characteristic `2`
(`W16Ax.cubic_witness_linear_char2`, `cubic:binary-pure-powers`: the witnesses `e V^{⊗3}` and
`(1 - e) V^{⊗3}`, `e = (123) + (132)`), over every finite field (including `F_2` and `F_3`), and the
mixed products in characteristic `3` over fields with at least `9` elements
(`W16Ax.cubic_witness_linear_mixed_q`). The residual axiom gains the hypothesis `hlin` excluding
these cases (weaker axiom; its name, its consumers and their statements are unchanged). Instead of
highest weights, the proof exhibits a filtration of the cube by position operators whose layers
are two explicit simple modules (simple by root elements and permutation matrices, without
weights) and quotients of degree at most two.
-/

namespace GroupIso.Verification

-- `W16Ax/Pos.lean`: position operators and the layers in characteristic three.
#assert_proved GroupIso.W16Ax.sw_apply GroupIso.W16Ax.rot_apply GroupIso.W16Ax.cyc_apply
  GroupIso.W16Ax.psi_apply GroupIso.W16Ax.pi3_apply GroupIso.W16Ax.sw_act GroupIso.W16Ax.rot_act
  GroupIso.W16Ax.cyc_act GroupIso.W16Ax.psi_act GroupIso.W16Ax.pi3_act GroupIso.W16Ax.mem_Tp3
  GroupIso.W16Ax.mem_Tm3 GroupIso.W16Ax.mem_rotKer GroupIso.W16Ax.mem_Gam3 GroupIso.W16Ax.mem_Alt3
  GroupIso.W16Ax.mem_ker_cyc GroupIso.W16Ax.allInv_ker GroupIso.W16Ax.allInv_map
  GroupIso.W16Ax.AllInv.inf GroupIso.W16Ax.allInv_Tp3 GroupIso.W16Ax.allInv_Tm3
  GroupIso.W16Ax.allInv_rotKer GroupIso.W16Ax.allInv_Zp3 GroupIso.W16Ax.allInv_Zm3
  GroupIso.W16Ax.allInv_Gam3 GroupIso.W16Ax.allInv_GamP3 GroupIso.W16Ax.allInv_Lam3
  GroupIso.W16Ax.two_ne_zero_of GroupIso.W16Ax.cyc_mem_Gam3 GroupIso.W16Ax.cyc_mem_Alt3
  GroupIso.W16Ax.cyc_of_rot GroupIso.W16Ax.cyc_diag GroupIso.W16Ax.gam3_le_zp3
  GroupIso.W16Ax.alt3_le_zm3 GroupIso.W16Ax.lam3_le_alt3 GroupIso.W16Ax.gamP3_le_gam3
  GroupIso.W16Ax.lam3_le_zm3 GroupIso.W16Ax.gamP3_le_zp3 GroupIso.W16Ax.rot_of_psi
  GroupIso.W16Ax.psi_mem_Alt3 GroupIso.W16Ax.psi_mem_Gam3 GroupIso.W16Ax.psi_diag
  GroupIso.W16Ax.alt3_rep GroupIso.W16Ax.alt3_le_lam3 GroupIso.W16Ax.wP_sw
  GroupIso.W16Ax.symZero_le_gamP3

-- `W16Ax/Lower.lean`: simple layers `Lam3`, `GamP3` in characteristic three.
#assert_proved GroupIso.W16Ax.tens_apply GroupIso.W16Ax.act_tens GroupIso.W16Ax.altv_apply
  GroupIso.W16Ax.symv_apply GroupIso.W16Ax.tens_sub_mem_Tm3 GroupIso.W16Ax.tens_add_mem_Tp3
  GroupIso.W16Ax.altv_mem_lam3 GroupIso.W16Ax.symv_mem_gamP3 GroupIso.W16Ax.act_altv
  GroupIso.W16Ax.act_symv GroupIso.W16Ax.act_perm_altv GroupIso.W16Ax.act_perm_symv
  GroupIso.W16Ax.ev_apply GroupIso.W16Ax.ev_comp_perm GroupIso.W16Ax.sum_single_eq
  GroupIso.W16Ax.sw_tens GroupIso.W16Ax.lam3_le_span GroupIso.W16Ax.gamP3_le_span
  GroupIso.W16Ax.nop_mem GroupIso.W16Ax.nop_lacks GroupIso.W16Ax.nop_keep GroupIso.W16Ax.nop_eval1
  GroupIso.W16Ax.nop_eval2 GroupIso.W16Ax.nop_eval3 GroupIso.W16Ax.lower3 GroupIso.W16Ax.has3
  GroupIso.W16Ax.alt_vals GroupIso.W16Ax.sym_vals GroupIso.W16Ax.alt_eq_of_support
  GroupIso.W16Ax.sym_eq_of_support GroupIso.W16Ax.exists_three_new GroupIso.W16Ax.inj3
  GroupIso.W16Ax.exists_perm3 GroupIso.W16Ax.lam3_basic GroupIso.W16Ax.altv_rep23
  GroupIso.W16Ax.altv_rep12 GroupIso.W16Ax.altv_rep13 GroupIso.W16Ax.lam3_simple
  GroupIso.W16Ax.gamP3_distinct GroupIso.W16Ax.gamP3_basic GroupIso.W16Ax.transvection_mulVec_ev
  GroupIso.W16Ax.symv_add2 GroupIso.W16Ax.symv_swap23 GroupIso.W16Ax.symv_rot
  GroupIso.W16Ax.symv_triple GroupIso.W16Ax.gamP3_simple

-- `W16Ax/Frob.lean`: the diagonal `Γ³V → V^{[1]}` in characteristic three.
#assert_proved GroupIso.W16Ax.tri_add1 GroupIso.W16Ax.tri_add2 GroupIso.W16Ax.tri_add3
  GroupIso.W16Ax.tri_sw23 GroupIso.W16Ax.tri_sw12 GroupIso.W16Ax.tri_cube_add
  GroupIso.W16Ax.tri_single GroupIso.W16Ax.tri_cube_sum GroupIso.W16Ax.diag3_apply
  GroupIso.W16Ax.diag3_act GroupIso.W16Ax.diag3_ker

-- `W16Ax/Classify.lean`: the filtration in characteristic three: classification and witness.
#assert_proved GroupIso.W16Ax.simp_bot GroupIso.W16Ax.to_simple GroupIso.W16Ax.gam_layer
  GroupIso.W16Ax.tm_layer GroupIso.W16Ax.classify3 GroupIso.W16Ax.witness3

-- `W16Ax/Linear3.lean`: the pure cube of `SL_n(K)`, `p = 3`.
#assert_proved GroupIso.W16Ax.twistHom_succ GroupIso.W16Ax.twistDualHom_succ
  GroupIso.W16Ax.inv_comap3 GroupIso.W16Ax.simp_comap3 GroupIso.W16Ax.filt3_of_coords
  GroupIso.W16Ax.cubic_witness_linear_char3

-- `W16Ax/Mixed3.lean`: the mixed products of `SL_n(K)`, `|K| ≥ 5`, `2 ≠ 0`.
#assert_proved GroupIso.W16Ax.witness_cube_q GroupIso.W16Ax.cubic_witness_linear_mixed_q

-- `W16Ax/SL3.lean`: `SL_n(K)` in characteristic three.
#assert_proved GroupIso.W16Ax.cubic_witness_linear_three

-- `W16Ax/Pos2.lean`: position operators and the layers in characteristic two.
#assert_proved GroupIso.W16Ax.ps2_apply GroupIso.W16Ax.om_apply GroupIso.W16Ax.ps2_act
  GroupIso.W16Ax.om_act GroupIso.W16Ax.ps2cyc_act GroupIso.W16Ax.allInv_E2
  GroupIso.W16Ax.allInv_range GroupIso.W16Ax.allInv_R2 GroupIso.W16Ax.allInv_E1
  GroupIso.W16Ax.allInv_Lam2 GroupIso.W16Ax.om_mem_E2 GroupIso.W16Ax.om_mem_Tp3 GroupIso.W16Ax.e1_le
  GroupIso.W16Ax.ps2_mem_E1 GroupIso.W16Ax.tp3_of_ps2 GroupIso.W16Ax.rot_le_R2
  GroupIso.W16Ax.gam3_le_R2 GroupIso.W16Ax.R2_rot GroupIso.W16Ax.gam3_of_R2
  GroupIso.W16Ax.ps2_mem_Lam2 GroupIso.W16Ax.lam2_le_gam3 GroupIso.W16Ax.e2tp_rep
  GroupIso.W16Ax.e2_diag GroupIso.W16Ax.e2tp_le_e1 GroupIso.W16Ax.gam_zero_rep
  GroupIso.W16Ax.gamZero_le_lam2

-- `W16Ax/Frob2.lean`: the map `Γ³V → V^{[1]} ⊗ V` in characteristic two.
#assert_proved GroupIso.W16Ax.bi_sq_add GroupIso.W16Ax.bi_single GroupIso.W16Ax.bi_sq_sum
  GroupIso.W16Ax.phi2_apply GroupIso.W16Ax.phi2_act GroupIso.W16Ax.basis2_equivariant

-- `W16Ax/Lower2.lean`: simple layers `Lam2`, `E1` in characteristic two.
#assert_proved GroupIso.W16Ax.range_le_span GroupIso.W16Ax.act_perm_tens GroupIso.W16Ax.slot3
  GroupIso.W16Ax.slot2 GroupIso.W16Ax.gen_all GroupIso.W16Ax.ps2_cyc_tens GroupIso.W16Ax.symv_add3
  GroupIso.W16Ax.lam2_rep GroupIso.W16Ax.lam2_simple GroupIso.W16Ax.omT_add2 GroupIso.W16Ax.omT_add3
  GroupIso.W16Ax.act_omT GroupIso.W16Ax.act_perm_omT GroupIso.W16Ax.e1_pair GroupIso.W16Ax.e1_simple

-- `W16Ax/Classify2.lean`: the filtration in characteristic two: classification and witness.
#assert_proved GroupIso.W16Ax.e_layer GroupIso.W16Ax.gam_layer2 GroupIso.W16Ax.r_layer
  GroupIso.W16Ax.classify2 GroupIso.W16Ax.witness2

-- `W16Ax/Linear2.lean`: the pure cube of `SL_n(K)`, `p = 2`.
#assert_proved GroupIso.W16Ax.filt2_of_coords GroupIso.W16Ax.cubic_witness_linear_char2

-- `W16Ax/SLLow.lean`: `SL_n(K)` in characteristic two and three.
#assert_proved GroupIso.W16Ax.cubic_witness_linear_low

-- The new cases use no cited axiom.
#assert_axioms GroupIso.W16Ax.cubic_witness_linear_low [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
