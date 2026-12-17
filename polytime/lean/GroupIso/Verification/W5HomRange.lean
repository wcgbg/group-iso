import GroupIso.Classical.OddChainInj
import GroupIso.Classical.Pairing.InsertionSupport
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key `HomRange`.

* `W4OddR.crossFactor_semisimple` (`family:odd-image`; the sub-step of
  `family:chain-injectives` introduced in wave 4) is proved, with no citation
  (`Classical/W5HomRange/RectSimple.lean`, `Cross.lean`): a tensor product of basic modules of
  two distinct factors is identified with `V ⊗_{K_i} (K_i ⊗_L Y)`, the extension of scalars is a
  sum of simple `K_i`-modules (an equivariant projection averaged over `K_iˣ`), and each
  `V ⊗ Z` is simple (Schur's lemma for the absolutely irreducible `V`). Hence
  `chain_injectives_embedding` and `family:chain-injectives` are proved (from the cited inputs
  of `family:odd-image`).
* `odd_same_factor_hom_range` (`tensor:insertion-support`, the one-factor case of
  `tensor:insertion-support`) is proved, with no citation, by a coordinate computation for each
  classical type (a recorded deviation from the paper's currying argument). Hence
  `odd_basic_hom_range`, `odd_containment` and `tensor_insertion_support` are proved (from the
  cited inputs they already used).
  - Special linear (`Classical/W5HomRange/Coord.lean`, `SLMats.lean`, `SLCoef.lean`,
    `SLTrans.lean`, `SLFinal.lean`): the coordinates of `φ(e_a)` are determined by the sign
    elements, signed swaps and transvections of `SL_n(K)`, and equal `α ι_A + β ι_B + γ ι_C` with
    invariant pairing tensors.
  - Symplectic (`SpSlot.lean`, `SpPT.lean`, `SpVanish.lean`, `SpFinal.lean`): the plane involutions
    show that the form of `φ(s)` vanishes on triples in mutually orthogonal hyperbolic planes, and
    the coordinate argument of `tensor:binary-insertion-support`, redone with signs, gives three pairing terms
    with eligible twists.
  - Special unitary (`Frame.lean`, `UMats.lean`, `UFinal.lean`): in an orthonormal frame of the
    Hermitian form the sign elements and signed swaps lie in `SU`, so the special linear closed
    form holds; the blocks `[[a, b], [-σ b, σ a]]` give the pairing conditions (`τ₃ = τ₂ ∘ σ`) and
    kill the diagonal term.
  - Orthogonal (`OFrame.lean`, `OReflect.lean`, `OCoef.lean`, `OCond.lean`, `OInd.lean`,
    `OEta.lean`, `OSetup.lean`, `OFinal.lean`): in an orthogonal frame with an orthonormal block,
    products of two reflections of equal value lie in `Ω = [O, O]`; signs, swaps and the
    reflections in `e_x + c e_y` and `e_x + e_y + e_s + e_t` give the closed form, the twist
    conditions and the vanishing of the diagonal term on the block, and the reflections in
    `e_z - s e_x - t e_y` carry the vanishing of `φ - α φ_A - β φ_B - γ φ_C` to all coordinates.
-/

namespace GroupIso.Verification

-- Helpers (`Classical/W5HomRange/RectSimple.lean`, `Cross.lean`).
#assert_proved GroupIso.W5HomRange.sumSimple_map GroupIso.W5HomRange.exists_simpleK_le
  GroupIso.W5HomRange.card_units_cast GroupIso.W5HomRange.exists_complK
  GroupIso.W5HomRange.iSup_simpleK_eq_top GroupIso.W5HomRange.rowSub_inv
  GroupIso.W5HomRange.rowSub_simple GroupIso.W5HomRange.sumSimple_rect
  GroupIso.W5HomRange.sumSimple_of_hasDecomp_false GroupIso.W5HomRange.sumSimple_natZ_map
  GroupIso.W5HomRange.sumSimple_natZ_basic GroupIso.W5HomRange.sumSimple_rectZ_cross
  GroupIso.W5HomRange.sumSimple_rectZ_of_ne

-- The target and what it completes.
#assert_proved GroupIso.Classical.W4OddR.crossFactor_semisimple
  GroupIso.Classical.W4OddR.summand_decomp GroupIso.Classical.W4OddR.homSum_decomp
  GroupIso.Classical.W4OddR.embeds_of_odd_image GroupIso.Classical.chain_injectives_embedding
  GroupIso.Classical.family_chain_injectives

-- The special linear case of `odd_same_factor_hom_range`.
#assert_proved GroupIso.W5HomRange.cf_eq_repr GroupIso.W5HomRange.cf_ext GroupIso.W5HomRange.cf_map
  GroupIso.W5HomRange.coef_eq GroupIso.W5HomRange.map_pairT GroupIso.W5HomRange.cf_tmul_pairT
  GroupIso.W5HomRange.cf_kappa₂_pairT GroupIso.W5HomRange.cf_kappa₃_pairT
  GroupIso.W5HomRange.range_insA_le GroupIso.W5HomRange.range_insB_le
  GroupIso.W5HomRange.range_insC_le
  GroupIso.W5HomRange.tw_fixed GroupIso.W5HomRange.tGL_mem GroupIso.W5HomRange.tw_tGL
  GroupIso.W5HomRange.sum_transvection_row GroupIso.W5HomRange.sum_transvection_col
  GroupIso.W5HomRange.sGL_mem GroupIso.W5HomRange.tw_sGL GroupIso.W5HomRange.wGL_mem
  GroupIso.W5HomRange.tw_wGL GroupIso.W5HomRange.sum_wMat_row GroupIso.W5HomRange.sum_wMat_col
  GroupIso.W5HomRange.CoefEq.swap12 GroupIso.W5HomRange.CoefEq.swap13
  GroupIso.W5HomRange.CoefEq.sub_smul GroupIso.W5HomRange.support_of_sign
  GroupIso.W5HomRange.closed_form GroupIso.W5HomRange.alpha_cond GroupIso.W5HomRange.beta_cond
  GroupIso.W5HomRange.gamma_cond GroupIso.W5HomRange.coefEq_FA GroupIso.W5HomRange.coefEq_FB
  GroupIso.W5HomRange.coefEq_FC GroupIso.W5HomRange.delta_zero
  GroupIso.W5HomRange.pairT_mem_invariants GroupIso.W5HomRange.same_factor_hom_range_linear

-- The symplectic case of `odd_same_factor_hom_range`.
#assert_proved GroupIso.W5HomRange.slotLP_comp GroupIso.W5HomRange.slotBasisP_coord
  GroupIso.W5HomRange.slotLP_basis GroupIso.W5HomRange.triFP_cube
  GroupIso.W5HomRange.sclGL_mem_sp GroupIso.W5HomRange.pairTP_mem
  GroupIso.W5HomRange.ptA_rel GroupIso.W5HomRange.ptA_pair GroupIso.W5HomRange.ptA_rep
  GroupIso.W5HomRange.ptA_rep3 GroupIso.W5HomRange.ptA_inplane GroupIso.W5HomRange.pt_coord_any
  GroupIso.W5HomRange.lam_eq_zero GroupIso.W5HomRange.plGL_mem
  GroupIso.W5HomRange.tw_plMat_sub_mul GroupIso.W5HomRange.sp_plane_vanish
  GroupIso.W5HomRange.twist_core_any GroupIso.W5HomRange.same_factor_hom_range_symplectic

-- The unitary case of `odd_same_factor_hom_range`.
#assert_proved GroupIso.W5HomRange.map3_mul GroupIso.W5HomRange.map3_one
  GroupIso.W5HomRange.map3_tmul GroupIso.W5HomRange.map3_kappa₂ GroupIso.W5HomRange.map3_kappa₃
  GroupIso.W5HomRange.tw_mul GroupIso.W5HomRange.tw_one' GroupIso.W5HomRange.tw_mul_inv
  GroupIso.W5HomRange.tw_inv_mul GroupIso.W5HomRange.cubeRep_eq_map3
  GroupIso.W5HomRange.conjMap_inv GroupIso.W5HomRange.conj_coefEq
  GroupIso.W5HomRange.framePair_mem GroupIso.W5HomRange.frame_range
  GroupIso.W5HomRange.sum_blk_row GroupIso.W5HomRange.blk_transpose
  GroupIso.W5HomRange.sum_blk_col GroupIso.W5HomRange.blk_map GroupIso.W5HomRange.blk_one
  GroupIso.W5HomRange.blk_mul GroupIso.W5HomRange.blk_det GroupIso.W5HomRange.uGL_unitary
  GroupIso.W5HomRange.uGL_det GroupIso.W5HomRange.tw_unitary GroupIso.W5HomRange.tw_uGL
  GroupIso.W5HomRange.exists_norm_eq' GroupIso.W5HomRange.ringHom_eq_of_norm
  GroupIso.W5HomRange.u_alpha_cond GroupIso.W5HomRange.u_beta_cond
  GroupIso.W5HomRange.u_gamma_cond GroupIso.W5HomRange.u_delta_zero
  GroupIso.W5HomRange.coefEq_FA_of GroupIso.W5HomRange.coefEq_FB_of
  GroupIso.W5HomRange.coefEq_FC_of GroupIso.W5HomRange.isUnitaryI_sGL
  GroupIso.W5HomRange.isUnitaryI_wGL GroupIso.W5HomRange.tw_eq_of_tau
  GroupIso.W5HomRange.tw_pair_of_tau GroupIso.W5HomRange.tw_pair_of_tau'
  GroupIso.W5HomRange.conj_mem_suG GroupIso.W5HomRange.conj_unitaryI
  GroupIso.W5HomRange.same_factor_hom_range_unitary

-- The orthogonal case of `odd_same_factor_hom_range`.
#assert_proved GroupIso.W5HomRange.mul_apply_col GroupIso.W5HomRange.mul_apply_row
  GroupIso.W5HomRange.coefAt_mul_restrict GroupIso.W5HomRange.conjF_coefAt
  GroupIso.W5HomRange.conjMapF_inv GroupIso.W5HomRange.conjF_equiv
  GroupIso.W5HomRange.conj_tmul_mem GroupIso.W5HomRange.conj_kappa₂_mem
  GroupIso.W5HomRange.conj_kappa₃_mem GroupIso.W5HomRange.frame_map_fixed
  GroupIso.W5HomRange.sum_reflM_row GroupIso.W5HomRange.sum_reflM_col
  GroupIso.W5HomRange.reflM_map GroupIso.W5HomRange.supp_reflM GroupIso.W5HomRange.Q_frame
  GroupIso.W5HomRange.polar_frame GroupIso.W5HomRange.conj_refl
  GroupIso.W5HomRange.reflPair_mem_omega GroupIso.W5HomRange.frame_orth
  GroupIso.W5HomRange.twFrame_mul GroupIso.W5HomRange.exists_fresh2
  GroupIso.W5HomRange.sign_eq GroupIso.W5HomRange.swap_eq GroupIso.W5HomRange.support_R
  GroupIso.W5HomRange.swap_inv GroupIso.W5HomRange.closed_form_R
  GroupIso.W5HomRange.ringHom_eq_of_sq GroupIso.W5HomRange.sq_of_k
  GroupIso.W5HomRange.sum_reflM_two_row GroupIso.W5HomRange.sum_reflM_two_col
  GroupIso.W5HomRange.RE_two GroupIso.W5HomRange.o_alpha_cond GroupIso.W5HomRange.o_beta_cond
  GroupIso.W5HomRange.o_gamma_cond GroupIso.W5HomRange.coefAt_swap12
  GroupIso.W5HomRange.coefAt_swap13 GroupIso.W5HomRange.o_delta_zero
  GroupIso.W5HomRange.sum3_eq_single GroupIso.W5HomRange.o_induct
  GroupIso.W5HomRange.etaW_fixed GroupIso.W5HomRange.cf_tmul_etaW
  GroupIso.W5HomRange.cf_kappa₂_etaW GroupIso.W5HomRange.cf_kappa₃_etaW
  GroupIso.W5HomRange.orth_frame_R GroupIso.W5HomRange.twFrame_act
  GroupIso.W5HomRange.orthEqs_of_equiv GroupIso.W5HomRange.Qw_uz
  GroupIso.W5HomRange.testMats_refl GroupIso.W5HomRange.conjMapF_conj
  GroupIso.W5HomRange.matEquiv_of_frame GroupIso.W5HomRange.etaW_mem
  GroupIso.W5HomRange.same_factor_hom_range_orthogonal

-- The target and what it completes.
#assert_proved GroupIso.Classical.odd_same_factor_hom_range_unitary
  GroupIso.Classical.odd_same_factor_hom_range_orthogonal
  GroupIso.Classical.odd_same_factor_hom_range_nonlinear
  GroupIso.Classical.odd_same_factor_hom_range GroupIso.Classical.odd_basic_hom_range
  GroupIso.Classical.odd_containment GroupIso.Classical.tensor_insertion_support

end GroupIso.Verification
