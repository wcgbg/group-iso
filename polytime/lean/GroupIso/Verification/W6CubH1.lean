import GroupIso.Classical.Pairing.CubicB
import GroupIso.Verification.Audit

/-! Axiom audit for wave 6, key `CubH1`: the characteristic-two cubic quotients on the parabolic
(`family:cohomology-cubic-pairing-quotients`). The abstract core for a parabolic with abelian radical (`block_core`:
Levi normalization, weights, additive Levi maps from the radical parameters) is proved, and with it
the split orthogonal case (`omega_split_core`) and the even-dimensional unitary case
(`su_even_core`). The odd-dimensional unitary parabolic, whose radical is not abelian, is proved
through the abstract core `odd_core` (Levi, center and quotient steps, `tensor:su-cubic-cohomology`) and its
instantiation `su_odd_core` (`tensor:su-cubic-cohomology`), so `su_cubic_h1_stab_trivChar` and
`tensor_su_cubic_cohomology` are proved. The nonsplit orthogonal parabolic (Levi
`GL(m, K) × SO(Z)`, radical with center `Λ²A` and quotient `Hom(Z, A)`) is proved through the
abstract core `ons_core` (`tensor:omega-cubic-cohomology`) and its instantiation
`omega_nonsplit_core` (`tensor:omega-cubic-cohomology`), so `omega_cubic_h1_stab` and
`tensor_omega_cubic_cohomology` are proved. Helpers in `Classical/W6CubH1/` (namespace
`GroupIso.W6CubH1`). The cores use no cited axiom beyond: `odd_core` needs
`H^2(GL(m, K), K_ψ) = 0` for determinant characters (`chr_h2`, through `family:trivial-h2`,
`tensor:gl-cohomology`: `GroupIso.Cited.steinberg81_derived_perfect_centralExt_split`) and the
stable range (`GroupIso.Cited.putman23_sl_stabilization_injective`,
`GroupIso.Cited.ffss99_gl_h1_short`); `ons_core` needs `family:finite-gl` (i) for the Levi part
(the same three axioms); the inputs of `tensor:gl-cohomology` are hypotheses. The
targets fill these hypotheses with `tensor_gl_cohomology` and `tensor_gl_cohomology_invariants`, so
they depend on the cited axioms behind `tensor:gl-cohomology` (used at
`tensor:su-cubic-cohomology` and `tensor:omega-cubic-cohomology`): `GroupIso.Cited.ffss99_gl_h1_cubic_char2`,
`GroupIso.Cited.ffss99_gl_h1_short`, `GroupIso.Cited.ffss99_gl_h2_natural_char2` and
`GroupIso.Cited.putman23_sl_stabilization_injective`, and on
`GroupIso.Cited.steinberg81_derived_perfect_centralExt_split`. Of these, only `ffss99_gl_h1_short`,
`putman23_sl_stabilization_injective` and `steinberg81_derived_perfect_centralExt_split` are on
the headline (`GroupIso.headline` does not depend on the targets of this file). -/

namespace GroupIso.Verification

-- `Grade`: the weight argument on the radical and the Levi normalization.
#assert_proved GroupIso.W6CubH1.radical_mem_of_grading GroupIso.W6CubH1.h1QuotZero_of_levi_radical

-- `Tensor`, `Blocks`, `PairJ`: Kronecker coordinates, block decompositions, the pairing submodule.
#assert_proved GroupIso.W6CubH1.cube_glTensor_equiv GroupIso.W6CubH1.quint_glTensor_equiv
  GroupIso.W6CubH1.one_glTensor_equiv GroupIso.W6CubH1.cube_h1 GroupIso.W6CubH1.cube_pre_h0
  GroupIso.W6CubH1.block_pre_h1 GroupIso.W6CubH1.block_h2 GroupIso.W6CubH1.pairing_param
  GroupIso.W6CubH1.pairing_h2 GroupIso.W6CubH1.pairing_pre_h1

-- `HomVan`: additive Levi maps from the twisted matrices vanish modulo `J`.
#assert_proved GroupIso.W6CubH1.map_enc GroupIso.W6CubH1.lin_hom_mem GroupIso.W6CubH1.add_hom_mem

-- `Weights`, `Homog`: the weight grading and the homogeneity of `J(T)`.
#assert_proved GroupIso.W6CubH1.piW_sum GroupIso.W6CubH1.piW_mul GroupIso.W6CubH1.piW_comm
  GroupIso.W6CubH1.piW_rad GroupIso.W6CubH1.pair_glTensor_equiv GroupIso.W6CubH1.pair_h0
  GroupIso.W6CubH1.pair_homog GroupIso.W6CubH1.piW_tmul_left GroupIso.W6CubH1.piW_kappa₂
  GroupIso.W6CubH1.piW_kappa₃

-- `Core`: the cubic quotient on a parabolic with abelian radical.
#assert_proved GroupIso.W6CubH1.piW_mem_pairingSub GroupIso.W6CubH1.block_core

-- `OmegaSplit`: the split orthogonal parabolic.
#assert_proved GroupIso.W6CubH1.twistDual_leviGL GroupIso.W6CubH1.blocksE
  GroupIso.W6CubH1.alt_eq_add_transpose GroupIso.W6CubH1.omega_split_core

-- `SUCoords`, `SUEven`: hyperbolic coordinates and the even-dimensional unitary parabolic.
#assert_proved GroupIso.W6CubH1.exists_dual GroupIso.W6CubH1.exists_hyp_dual
  GroupIso.W6CubH1.sigma_eq_pow GroupIso.W6CubH1.finrank_maxTotIso
  GroupIso.W6CubH1.exists_hyp_coords GroupIso.W6CubH1.herm_eq_add_cT
  GroupIso.W6CubH1.blk_levU_nd GroupIso.W6CubH1.blk_levU_d GroupIso.W6CubH1.su_even_core

-- `OddMods` … `OddCore`: the abstract odd unitary core.
#assert_proved GroupIso.W6CubH1.det_leaf GroupIso.W6CubH1.chr_h2 GroupIso.W6CubH1.levi3_h1
  GroupIso.W6CubH1.levi3_h2 GroupIso.W6CubH1.piW3_pairing GroupIso.W6CubH1.twist_schur
  GroupIso.W6CubH1.cen_h1 GroupIso.W6CubH1.quo_h1 GroupIso.W6CubH1.quo_h0_beta
  GroupIso.W6CubH1.quo_nomap GroupIso.W6CubH1.quo_wt4 GroupIso.W6CubH1.gammas_eq
  GroupIso.W6CubH1.odd_core

-- `SUOddCoords` … `SUOdd`: the odd-dimensional unitary parabolic.
#assert_proved GroupIso.W6CubH1.exists_odd_coords GroupIso.W6CubH1.parO_decomp_full
  GroupIso.W6CubH1.parO_of_preserves GroupIso.W6CubH1.uOG_split GroupIso.W6CubH1.dch_ne_one
  GroupIso.W6CubH1.not_dvd_twist GroupIso.W6CubH1.dch_sum_trivial GroupIso.W6CubH1.levN_act
  GroupIso.W6CubH1.levD_act GroupIso.W6CubH1.uN_act GroupIso.W6CubH1.uD_act
  GroupIso.W6CubH1.su_odd_core

-- `OnsLevi` … `OnsCore`: the abstract nonsplit orthogonal core.
#assert_proved GroupIso.W6CubH1.kill_h0 GroupIso.W6CubH1.kill_h1 GroupIso.W6CubH1.kill_h2
  GroupIso.W6CubH1.infl_h1 GroupIso.W6CubH1.infl_h1_triv GroupIso.W6CubH1.h1_of_card
  GroupIso.W6CubH1.infl_h2 GroupIso.W6CubH1.levi_h1_ons GroupIso.W6CubH1.levi_h2_ons
  GroupIso.W6CubH1.pairWt2_ons GroupIso.W6CubH1.cen_h0_ons GroupIso.W6CubH1.cen_h1_ons
  GroupIso.W6CubH1.quo_h1_ons GroupIso.W6CubH1.quo_h0_ons GroupIso.W6CubH1.lin_rect_lift
  GroupIso.W6CubH1.add_rect_lift GroupIso.W6CubH1.add_rect_van GroupIso.W6CubH1.fixed_rect_equiv
  GroupIso.W6CubH1.schur₁ GroupIso.W6CubH1.schur₂ GroupIso.W6CubH1.schur₃ GroupIso.W6CubH1.inv₁
  GroupIso.W6CubH1.quo_nomap_ons GroupIso.W6CubH1.quo_wt4_ons GroupIso.W6CubH1.bs_eq
  GroupIso.W6CubH1.tbZ_levi GroupIso.W6CubH1.piW3_act_tbZ_lt GroupIso.W6CubH1.piW3_act_tbZ_four
  GroupIso.W6CubH1.ons_core

-- `OnsTorus` … `OnsInst`: the nonsplit orthogonal parabolic.
#assert_proved GroupIso.W6CubH1.exists_torus_elt GroupIso.W6CubH1.lZ_conj_rad
  GroupIso.W6CubH1.oZ_gram GroupIso.W6CubH1.conjC_S GroupIso.W6CubH1.addQ_S
  GroupIso.W6CubH1.conjQ_S GroupIso.W6CubH1.dec_S GroupIso.W6CubH1.parS_index_odd
  GroupIso.W6CubH1.card_S_odd GroupIso.W6CubH1.dual_eq_conj GroupIso.W6CubH1.facE_conj
  GroupIso.W6CubH1.torus_bij GroupIso.W6CubH1.aniso_qZ GroupIso.W6CubH1.omega_nonsplit_core

-- The targets and their consumers: both proved.
#assert_proved GroupIso.Classical.su_cubic_h1_stab_trivChar_odd
  GroupIso.Classical.su_cubic_h1_stab_trivChar GroupIso.Classical.su_cubic_h1_quot_trivChar
  GroupIso.Classical.tensor_su_cubic_cohomology
#assert_proved GroupIso.Classical.omega_cubic_h1_stab_nonsplit
  GroupIso.Classical.omega_cubic_h1_stab GroupIso.Classical.omega_cubic_h1_quot
  GroupIso.Classical.tensor_omega_cubic_cohomology

end GroupIso.Verification
