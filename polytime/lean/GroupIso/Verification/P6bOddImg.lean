import GroupIso.Classical.OddWhole.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2 (second wave), key `OddImg`: `tensor:odd-cubic-cohomology`
(`tensor:odd-cubic-cohomology`, proof of `tensor:odd-cubic-cohomology`), and the elementary steps of `family:odd-image`
in `Classical/OddCharBase.lean` and of `family:chain-injectives`. The statements of
both were moved in wave 4, unchanged, to `Classical/OddImage.lean` and
`Classical/OddChainInj.lean`. Helpers are in `Classical/P6bOddImg/`.
-/

namespace GroupIso.Verification

-- `P6bOddImg/SignAvg`: averaging over a group of order prime to `p` (`tensor:odd-cubic-cohomology`).
#assert_proved GroupIso.Classical.P6bOddImg.exists_zsmul_inv
  GroupIso.Classical.P6bOddImg.not_dvd_card_of_sq GroupIso.Classical.P6bOddImg.mem_of_fixed_mod
  GroupIso.Classical.P6bOddImg.cocycle_avg GroupIso.Classical.P6bOddImg.cocycle_mem_of_commute
  GroupIso.Classical.P6bOddImg.cocycleKer GroupIso.Classical.P6bOddImg.quot_vanish_of_signs

-- `P6bOddImg/SignTensor`: sign characters on odd tensor modules (`tensor:odd-cubic-cohomology`).
#assert_proved GroupIso.Classical.P6bOddImg.odd_factor_weight
  GroupIso.Classical.P6bOddImg.sum_compWeight_emod GroupIso.Classical.P6bOddImg.shapeWeight_eq_comp
  GroupIso.Classical.P6bOddImg.sum_shapeWeight_odd GroupIso.Classical.P6bOddImg.signOf
  GroupIso.Classical.P6bOddImg.signOf_sq GroupIso.Classical.P6bOddImg.prod_signOf
  GroupIso.Classical.P6bOddImg.prod_zpow_eq GroupIso.Classical.P6bOddImg.prod_signOf_zpow
  GroupIso.Classical.P6bOddImg.neg_one_zpow_of_odd GroupIso.Classical.P6bOddImg.sum_emod_two
  GroupIso.Classical.P6bOddImg.exists_sign_finset GroupIso.Classical.P6bOddImg.glTensorRep_diag
  GroupIso.Classical.P6bOddImg.fixed_eq_zero_of_neg
  GroupIso.Classical.P6bOddImg.degree_le_of_forall GroupIso.Classical.P6bOddImg.signLocal
  GroupIso.Classical.P6bOddImg.exists_signLocal_neg
  GroupIso.Classical.P6bOddImg.fixed_eq_zero_local GroupIso.Classical.P6bOddImg.IsLocal
  GroupIso.Classical.P6bOddImg.commute_torusHom_of_isLocal

-- `P6bOddImg/OddCubic`: sign frames and the sign argument for one factor (`tensor:odd-cubic-cohomology`).
-- `suG_signFrame`, `omegaG_signFrame` and `signFrame_or_central` use the frame statements
-- `unitary_frame`, `orthogonal_frame`, `signTorus_mem_omega` (`Classical/DerivedTransfer.lean`),
-- so they are not listed here.
#assert_proved GroupIso.Classical.P6bOddImg.mem_closure_subtype
  GroupIso.Classical.P6bOddImg.SignFrame GroupIso.Classical.P6bOddImg.gens_of_local
  GroupIso.Classical.P6bOddImg.torusHom_one GroupIso.Classical.P6bOddImg.units_sq_eq_one
  GroupIso.Classical.P6bOddImg.isLocal_transvection GroupIso.Classical.P6bOddImg.slG_gens
  GroupIso.Classical.P6bOddImg.slG_signFrame GroupIso.Classical.P6bOddImg.cT_mul'
  GroupIso.Classical.P6bOddImg.cT_one' GroupIso.Classical.P6bOddImg.suG_conj
  GroupIso.Classical.P6bOddImg.suG_gens GroupIso.Classical.P6bOddImg.signGroup
  GroupIso.Classical.P6bOddImg.localSub GroupIso.Classical.P6bOddImg.mem_signLocal_of_localSub
  GroupIso.Classical.P6bOddImg.factorTensorRep GroupIso.Classical.P6bOddImg.exponent_p
  GroupIso.Classical.P6bOddImg.prod_decomp GroupIso.Classical.P6bOddImg.commute_update_mulSingle
  GroupIso.Classical.P6bOddImg.quot_vanish_of_frame
  GroupIso.Classical.P6bOddImg.quot_vanish_of_central

-- `tensor:odd-cubic-cohomology` is proved from the frame statements of
-- `Classical/DerivedTransfer.lean`.
#assert_proved_modulo GroupIso.Classical.tensor_odd_cubic_cohomology
  [GroupIso.Classical.unitary_frame, GroupIso.Classical.orthogonal_frame,
    GroupIso.Classical.signTorus_mem_omega]

-- `P6bOddImg/SimpleCrit`: the simplicity criterion over `F_p` (`family:odd-image`), complements.
#assert_proved GroupIso.Classical.P6bOddImg.envFp_apply_mem
  GroupIso.Classical.P6bOddImg.four_mem_envFp GroupIso.Classical.P6bOddImg.simple_crit
  GroupIso.Classical.P6bOddImg.exists_compl_le GroupIso.Classical.P6bOddImg.isInv_sup
  GroupIso.Classical.P6bOddImg.isInv_inf GroupIso.Classical.P6bOddImg.two_ne_zero'

-- `P6bOddImg/RootElt`: root elements of the four types, transitivity (`family:odd-image`).
#assert_proved GroupIso.Classical.P6bOddImg.trans_of_absIrred
  GroupIso.Classical.P6bOddImg.trans_descent GroupIso.Classical.P6bOddImg.rootUnit
  GroupIso.Classical.P6bOddImg.rootUnit_val GroupIso.Classical.P6bOddImg.rootUnit_inv_val
  GroupIso.Classical.P6bOddImg.rootUnit_conj GroupIso.Classical.P6bOddImg.root_four
  GroupIso.Classical.P6bOddImg.br GroupIso.Classical.P6bOddImg.br_mul_br
  GroupIso.Classical.P6bOddImg.trace_br GroupIso.Classical.P6bOddImg.sl_root
  GroupIso.Classical.P6bOddImg.su_root GroupIso.Classical.P6bOddImg.br_mulVec
  GroupIso.Classical.P6bOddImg.dot_transpose GroupIso.Classical.P6bOddImg.exists_indep_pair
  GroupIso.Classical.P6bOddImg.notMem_span_of_form GroupIso.Classical.P6bOddImg.sp_root
  GroupIso.Classical.P6bOddImg.pm GroupIso.Classical.P6bOddImg.pm_eq
  GroupIso.Classical.P6bOddImg.dot_pm GroupIso.Classical.P6bOddImg.pm_transpose
  GroupIso.Classical.P6bOddImg.isUnit_pm_det GroupIso.Classical.P6bOddImg.omega_root

-- `P6bOddImg/Centralizer`: the centralizer of the derived group is the scalars (`family:odd-image`).
#assert_proved GroupIso.Classical.P6bOddImg.derived_centralizer

-- `Classical/OddCharBase`, namespace `P6bOddImg`: the chain of one factor (`family:matrix-enveloping-algebras-injective-quotients`).
#assert_proved GroupIso.Classical.P6bOddImg.conjRep_apply' GroupIso.Classical.P6bOddImg.conjRep_smul
  GroupIso.Classical.P6bOddImg.trace_conjRep GroupIso.Classical.P6bOddImg.mem_adjM0
  GroupIso.Classical.P6bOddImg.mem_scalM GroupIso.Classical.P6bOddImg.isInv_adjM
  GroupIso.Classical.P6bOddImg.isInv_adjM0 GroupIso.Classical.P6bOddImg.isInv_scalM
  GroupIso.Classical.P6bOddImg.one_mem_defField GroupIso.Classical.P6bOddImg.mul_mem_defField
  GroupIso.Classical.P6bOddImg.exists_skew_of_ne GroupIso.Classical.P6bOddImg.rootData
  GroupIso.Classical.P6bOddImg.clPairRep_zero GroupIso.Classical.P6bOddImg.mem_traceZeroSub
  GroupIso.Classical.P6bOddImg.mem_scalarLine GroupIso.Classical.P6bOddImg.mem_formAdjKer
  GroupIso.Classical.P6bOddImg.formAdj_conj_eq GroupIso.Classical.P6bOddImg.trans_of_iff
  GroupIso.Classical.P6bOddImg.adjM0_trans GroupIso.Classical.P6bOddImg.sandwich
  GroupIso.Classical.P6bOddImg.sandwich_apply GroupIso.Classical.P6bOddImg.scalar_mem_inf_iff
  GroupIso.Classical.P6bOddImg.trace_mul_scalar_of_mem GroupIso.Classical.P6bOddImg.adjM0_simple
  GroupIso.Classical.P6bOddImg.exponent_p_mat GroupIso.Classical.P6bOddImg.scalM_le_adjM
  GroupIso.Classical.P6bOddImg.adjM0_le_adjM GroupIso.Classical.P6bOddImg.chain_semisimple'
  GroupIso.Classical.P6bOddImg.formAdj_mul GroupIso.Classical.P6bOddImg.jordan_mem_adjM
  GroupIso.Classical.P6bOddImg.exists_trace_pair GroupIso.Classical.P6bOddImg.exists_trace_ne_zero
  GroupIso.Classical.P6bOddImg.commute_of_conjRep_eq
  GroupIso.Classical.P6bOddImg.trace_scalar_of_dvd GroupIso.Classical.P6bOddImg.chain_top_nonsplit
  GroupIso.Classical.P6bOddImg.scalM_le_adjM0 GroupIso.Classical.P6bOddImg.chain_simple_parts

-- `P6bOddImg/Card`: cardinalities of matrix spaces (`family:odd-image`).
#assert_proved GroupIso.Classical.P6bOddImg.card_mat GroupIso.Classical.P6bOddImg.card_sym
  GroupIso.Classical.P6bOddImg.card_sym_mul_skew GroupIso.Classical.P6bOddImg.card_skew
  GroupIso.Classical.P6bOddImg.card_fixed_sq

-- `P6bOddImg/Dual`: representing functionals by the trace form (`family:odd-image`).
#assert_proved GroupIso.Classical.P6bOddImg.exists_dual_scalar
  GroupIso.Classical.P6bOddImg.scalar_mul_eq_smul GroupIso.Classical.P6bOddImg.trace_adj_mul
  GroupIso.Classical.P6bOddImg.exists_dual_symm GroupIso.Classical.P6bOddImg.exists_dual_herm
  GroupIso.Classical.P6bOddImg.formAdjHom GroupIso.Classical.P6bOddImg.formAdjHom_apply
  GroupIso.Classical.P6bOddImg.formAdjHom_smul GroupIso.Classical.P6bOddImg.formAdjHom_mul
  GroupIso.Classical.P6bOddImg.formAdjHom_trace GroupIso.Classical.P6bOddImg.formAdjHom_scalar
  GroupIso.Classical.P6bOddImg.formAdjHom_inv

-- `Classical/OddCharBase`, namespace `P6bOddImg`: the bottom extension and the cardinality.
#assert_proved GroupIso.Classical.P6bOddImg.compl_smul_mem GroupIso.Classical.P6bOddImg.scalar_inj
  GroupIso.Classical.P6bOddImg.conjRep_inv_apply GroupIso.Classical.P6bOddImg.trace_conjRep_mul
  GroupIso.Classical.P6bOddImg.bottom_contra GroupIso.Classical.P6bOddImg.exists_dual_elt
  GroupIso.Classical.P6bOddImg.chain_bottom_nonsplit'
  GroupIso.Classical.P6bOddImg.chain_bottom_nonsplit GroupIso.Classical.P6bOddImg.inv_mem_defField
  GroupIso.Classical.P6bOddImg.mem_defField_of_scalar GroupIso.Classical.P6bOddImg.card_scalM
  GroupIso.Classical.P6bOddImg.card_adjM_eq GroupIso.Classical.P6bOddImg.card_adjM_pow
  GroupIso.Classical.P6bOddImg.chain_card' GroupIso.Classical.P6bOddImg.chain_card

-- `family:odd-image`, the chain of one factor (`family:matrix-enveloping-algebras-injective-quotients`): proved.
#assert_proved GroupIso.Classical.odd_image_chain_semisimple
  GroupIso.Classical.odd_image_chain_nonsplit GroupIso.Classical.odd_image_chainProps

-- `Classical/OddCharBase`, namespace `P6bOddImg`: the single-chain algebra (`family:odd-image`).
#assert_proved GroupIso.Classical.P6bOddImg.sub_one_mem_aug
  GroupIso.Classical.P6bOddImg.aug_mul_left GroupIso.Classical.P6bOddImg.aug_mul_right
  GroupIso.Classical.P6bOddImg.aug_mul_envFp GroupIso.Classical.P6bOddImg.four_mem_aug
  GroupIso.Classical.P6bOddImg.RankOneAug GroupIso.Classical.P6bOddImg.RankOneAug'
  GroupIso.Classical.P6bOddImg.rankOneAug_zero GroupIso.Classical.P6bOddImg.rankOneAug_add
  GroupIso.Classical.P6bOddImg.rankOneAug_neg GroupIso.Classical.P6bOddImg.rankOneAug_add_left
  GroupIso.Classical.P6bOddImg.rankOneAug_neg_left GroupIso.Classical.P6bOddImg.rankOneAug_conj
  GroupIso.Classical.P6bOddImg.rankOneAug_conj_left GroupIso.Classical.P6bOddImg.rankOneAug'_smul
  GroupIso.Classical.P6bOddImg.rankOneAug'_smul_left GroupIso.Classical.P6bOddImg.rightSet
  GroupIso.Classical.P6bOddImg.leftSet GroupIso.Classical.P6bOddImg.uniserial
  GroupIso.Classical.P6bOddImg.smul_mem_adjM0 GroupIso.Classical.P6bOddImg.rankOneAug'_all
  GroupIso.Classical.P6bOddImg.trace_single_one_mul GroupIso.Classical.P6bOddImg.sum_single_smul
  GroupIso.Classical.P6bOddImg.dual_family_lin GroupIso.Classical.P6bOddImg.dual_family_herm
  GroupIso.Classical.P6bOddImg.dual_family_adj GroupIso.Classical.P6bOddImg.dual_family
  GroupIso.Classical.P6bOddImg.trace_mul_mem_defField GroupIso.Classical.P6bOddImg.surj_of_rankOne
  GroupIso.Classical.P6bOddImg.coeffs_of_absIrred GroupIso.Classical.P6bOddImg.descentCoeffs
  GroupIso.Classical.P6bOddImg.descentCoeffs_fixed GroupIso.Classical.P6bOddImg.descentCoeffs_spec
  GroupIso.Classical.P6bOddImg.rankOneEnd GroupIso.Classical.P6bOddImg.rankOneEnd_apply
  GroupIso.Classical.P6bOddImg.absIrr_coeffs GroupIso.Classical.P6bOddImg.rankOne_root
  GroupIso.Classical.P6bOddImg.singleChain_surj'

-- `family:odd-image`, the single-chain algebra (`family:odd-image`): proved.
#assert_proved GroupIso.Classical.odd_image_singleChain_surj GroupIso.Classical.odd_image_singleChain

-- `Classical/OddCharBase`, namespace `P6bOddImg`, and `P6bOddImg/FieldTrace`: the essential socles
-- of the chain injectives (`family:chain-injectives`).
#assert_proved GroupIso.Classical.P6bOddImg.mem_atIdx GroupIso.Classical.P6bOddImg.exists_trace_ne
  GroupIso.Classical.P6bOddImg.isChainBlock_rankOne GroupIso.Classical.P6bOddImg.exists_envFp_move
  GroupIso.Classical.P6bOddImg.socle_single GroupIso.Classical.P6bOddImg.trZ_exists_ne
  GroupIso.Classical.P6bOddImg.trZ_ringEquiv GroupIso.Classical.P6bOddImg.halfElt_spec
  GroupIso.Classical.P6bOddImg.mem_defFieldSub GroupIso.Classical.P6bOddImg.trDef_exists_ne
  GroupIso.Classical.P6bOddImg.mem_traceDen GroupIso.Classical.P6bOddImg.socle_of_gen
  GroupIso.Classical.P6bOddImg.socle_trace GroupIso.Classical.P6bOddImg.trace_zmod_exists_ne
  GroupIso.Classical.P6bOddImg.trace_zmod_ringEquiv

-- `family:odd-image` is proved from the same-factor step `odd_image_sameFactor`, itself proved in
-- wave 4 (`#assert_proved` in `Verification/W4OddR.lean`); the assertion below is weaker.
#assert_proved_modulo GroupIso.Classical.family_odd_image [GroupIso.Classical.odd_image_sameFactor]

-- The injective chain models: the essential socles are proved here; the injectivity
-- `chain_injectives_injective` was proved in wave 4, so `chain_injectives_models` is now fully
-- proved (`#assert_proved` in `Verification/W4OddR.lean`); the assertion below is weaker.
#assert_proved_modulo GroupIso.Classical.chain_injectives_models
  [GroupIso.Classical.chain_injectives_injective]

-- `P6bOddImg/OmegaGen` and `omega_local_gens`: generation of `Ω(Q)` by elements on at most five
-- coordinates (`tensor:odd-cubic-cohomology`; cited `taylor92_omega_odd`, `taylor92_spinor_mul`).
#assert_proved GroupIso.Classical.P6bOddImg.dβ GroupIso.Classical.P6bOddImg.dβ_comm
  GroupIso.Classical.P6bOddImg.dβ_add_left GroupIso.Classical.P6bOddImg.dβ_add_right
  GroupIso.Classical.P6bOddImg.dβ_smul_left GroupIso.Classical.P6bOddImg.dβ_smul_right
  GroupIso.Classical.P6bOddImg.dβ_neg_left GroupIso.Classical.P6bOddImg.dβ_sub_left
  GroupIso.Classical.P6bOddImg.dβ_sub_right GroupIso.Classical.P6bOddImg.dβ_single_right
  GroupIso.Classical.P6bOddImg.reflMat GroupIso.Classical.P6bOddImg.reflMat_mulVec
  GroupIso.Classical.P6bOddImg.reflMat_mulVec_self GroupIso.Classical.P6bOddImg.dβ_reflMat_left
  GroupIso.Classical.P6bOddImg.reflMat_mul_self GroupIso.Classical.P6bOddImg.dβ_reflMat
  GroupIso.Classical.P6bOddImg.reflGL GroupIso.Classical.P6bOddImg.reflGL_val
  GroupIso.Classical.P6bOddImg.vsupp GroupIso.Classical.P6bOddImg.RS
  GroupIso.Classical.P6bOddImg.FixOut GroupIso.Classical.P6bOddImg.Isom
  GroupIso.Classical.P6bOddImg.Good GroupIso.Classical.P6bOddImg.good_mul
  GroupIso.Classical.P6bOddImg.good_mono GroupIso.Classical.P6bOddImg.good_one
  GroupIso.Classical.P6bOddImg.card_vsupp_le GroupIso.Classical.P6bOddImg.good_refl
  GroupIso.Classical.P6bOddImg.fixOut_mulVec GroupIso.Classical.P6bOddImg.exists_swap
  GroupIso.Classical.P6bOddImg.restr GroupIso.Classical.P6bOddImg.dβ_restr
  GroupIso.Classical.P6bOddImg.dβ_eq_sum_vsupp GroupIso.Classical.P6bOddImg.mem_vsupp
  GroupIso.Classical.P6bOddImg.exists_axis GroupIso.Classical.P6bOddImg.exists_axis_block
  GroupIso.Classical.P6bOddImg.exists_block GroupIso.Classical.P6bOddImg.fixOut_iff
  GroupIso.Classical.P6bOddImg.dβ_single_single GroupIso.Classical.P6bOddImg.dβ_single_self
  GroupIso.Classical.P6bOddImg.exists_move GroupIso.Classical.P6bOddImg.isom_mem_closure
  GroupIso.Classical.P6bOddImg.mulVec_eq_sum_colv GroupIso.Classical.P6bOddImg.polar_mulVec
  GroupIso.Classical.P6bOddImg.Q_mulVec GroupIso.Classical.P6bOddImg.mulVec_inv_mulVec
  GroupIso.Classical.P6bOddImg.Q_colv_ne_zero GroupIso.Classical.P6bOddImg.isom_conj
  GroupIso.Classical.P6bOddImg.refl_mem_oG GroupIso.Classical.P6bOddImg.det_reflMat
  GroupIso.Classical.P6bOddImg.conjRefl_mulVec GroupIso.Classical.P6bOddImg.conjRefl_isLocal
  GroupIso.Classical.P6bOddImg.det_conjRefl GroupIso.Classical.P6bOddImg.polar_eq_dot
  GroupIso.Classical.P6bOddImg.isSquare_wallDet_refl GroupIso.Classical.P6bOddImg.isLocal_mono
  GroupIso.Classical.P6bOddImg.isLocal_mul GroupIso.Classical.P6bOddImg.isLocal_inv
  GroupIso.Classical.P6bOddImg.isLocal_one GroupIso.Classical.P6bOddImg.two_ne_zero_of_charP
  GroupIso.Classical.P6bOddImg.omega_gens GroupIso.Classical.P6bOddImg.omega_local_gens

end GroupIso.Verification
