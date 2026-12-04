import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.CharTwo.BinaryAcyclic
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4 of Phase 2, key `AdjR`: the remaining steps of `family:binary-adjoint`
(`family:adjoint-modules`) in `Classical/P6bC2Adj/AdjSteps.lean`, with helpers in
`Classical/W4AdjR/` (namespace `GroupIso.W4AdjR`).

* `binary_adjoint_chain_nonsplit`, `binary_adjoint_chain_semisimple` and
  `binary_adjoint_singleChain_surj` are proved, without cited axioms (the cited inputs are
  hypotheses); the coefficient field comes from torus averages of root elements
  (`W4AdjR.avg_conj`) instead of the trace computation of `family:binary-adjoint`.
* Hence `binary_adjoint_chainProps`, `binary_adjoint_jointChainAlgebra` and
  `family_binary_adjoint` are proved (modulo the cited axioms of `family_binary_adjoint`).
* `P6bC2BA.su_adjoint_h1_odd` (`Classical/C2BA/SUAdjOdd.lean`, `family:binary-acyclic`) is proved,
  without cited axioms (`hGL` is a hypothesis), with helpers in `Classical/W4AdjR/SUOdd*.lean`;
  hence `su_adjoint_h1` is proved, and `family_binary_acyclic` is proved modulo its cited axioms.
-/

namespace GroupIso.Verification

-- The targets, and what they complete.
#assert_proved GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_nonsplit
  GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_semisimple
  GroupIso.Classical.P6bC2Adj.binary_adjoint_singleChain_surj
  GroupIso.Classical.binary_adjoint_chainProps GroupIso.Classical.binary_adjoint_jointChainAlgebra
  GroupIso.Classical.family_binary_adjoint

-- `W4AdjR/Avg`: torus averages of a root element (`family:binary-adjoint`).
#assert_proved GroupIso.W4AdjR.geom_card_sub_one GroupIso.W4AdjR.cast_card_sub_one
  GroupIso.W4AdjR.single_mul_apply' GroupIso.W4AdjR.mul_single_apply'
  GroupIso.W4AdjR.root_conj_expand GroupIso.W4AdjR.avg_diag GroupIso.W4AdjR.avg_conj

-- `W4AdjR/Root`: root data of `SL` and the sandwich from a torus average.
#assert_proved GroupIso.W4AdjR.prodOne_tuple GroupIso.W4AdjR.conj_mul_conj
  GroupIso.W4AdjR.conjDiagHom GroupIso.W4AdjR.conjDiagHom_val GroupIso.W4AdjR.conjDiagHom_inv_val
  GroupIso.W4AdjR.det_conjDiagHom GroupIso.W4AdjR.aug_le_envFp GroupIso.W4AdjR.exists_sqrt_defField
  GroupIso.W4AdjR.sandwich_mem_aug GroupIso.W4AdjR.single01_sq GroupIso.W4AdjR.rootUnit_mem_slG
  GroupIso.W4AdjR.units_eq_one_of_sq GroupIso.W4AdjR.torus_tuple GroupIso.W4AdjR.sl_rootData2

-- `W4AdjR/RootSU`: root data of `SU` in a hyperbolic frame.
#assert_proved GroupIso.W4AdjR.diagonal_mul_single' GroupIso.W4AdjR.single_mul_diagonal'
  GroupIso.W4AdjR.single_map' GroupIso.W4AdjR.tailSel GroupIso.W4AdjR.tailSel_zero
  GroupIso.W4AdjR.tailSel_one GroupIso.W4AdjR.hypG GroupIso.W4AdjR.h01 GroupIso.W4AdjR.zero_ne_ss
  GroupIso.W4AdjR.one_ne_ss GroupIso.W4AdjR.ss_ne_zero GroupIso.W4AdjR.ss_ne_one
  GroupIso.W4AdjR.hypG_mul_self GroupIso.W4AdjR.hypG_herm GroupIso.W4AdjR.isUnit_hypG_det
  GroupIso.W4AdjR.map_mul_σ GroupIso.W4AdjR.conj_herm_conj GroupIso.W4AdjR.H_eq
  GroupIso.W4AdjR.unitary_transport GroupIso.W4AdjR.herm_transport GroupIso.W4AdjR.trace_conj
  GroupIso.W4AdjR.hyp_frame GroupIso.W4AdjR.hyp_root GroupIso.W4AdjR.hyp_diag GroupIso.W4AdjR.hyp_v
  GroupIso.W4AdjR.su_rootData2 GroupIso.W4AdjR.rootData2 GroupIso.W4AdjR.descent2_spec
  GroupIso.W4AdjR.descent2_fixed

-- `W4AdjR/Simple`: descent with `θ + σ θ = 1`, transitivity and simplicity of `H`
-- (`family:binary-adjoint`).
#assert_proved GroupIso.W4AdjR.adjM0_trans2 GroupIso.W4AdjR.conjRep_root
  GroupIso.W4AdjR.trace_mul_scalar' GroupIso.W4AdjR.adjM0_simple2
  GroupIso.W4AdjR.exists_trace_ne_zero2 GroupIso.W4AdjR.trace_root_move
  GroupIso.W4AdjR.exists_trace_pair2

-- `W4AdjR/Chain`: the semisimple split chain and the top extension (`family:binary-adjoint`).
#assert_proved GroupIso.W4AdjR.chain_semisimple2 GroupIso.W4AdjR.chain_top_nonsplit2
  GroupIso.W4AdjR.compl_smul_mem2 GroupIso.W4AdjR.exists_dual_herm2 GroupIso.W4AdjR.exists_dual_elt2
  GroupIso.W4AdjR.bottom_contra2

-- `W4AdjR/Bottom`: the bottom extension and the cardinality (`family:binary-adjoint`).
#assert_proved GroupIso.W4AdjR.chain_bottom_nonsplit2 GroupIso.W4AdjR.card_fixed_sq2
  GroupIso.W4AdjR.card_adjM_eq2 GroupIso.W4AdjR.card_adjM_pow2 GroupIso.W4AdjR.chain_card2
  GroupIso.W4AdjR.absIrr_coeffs2 GroupIso.W4AdjR.trace_mul_mem_defField2
  GroupIso.W4AdjR.dual_family_herm2 GroupIso.W4AdjR.dual_family2

-- `W4AdjR/Surj`: the single-chain algebra (`family:binary-adjoint`).
#assert_proved GroupIso.W4AdjR.surj_of_rankOne2 GroupIso.W4AdjR.trace_root_move'
  GroupIso.W4AdjR.rankOne_root2

-- `su_adjoint_h1_odd` (`family:binary-acyclic`) and what it completes.
#assert_proved GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd GroupIso.Classical.su_adjoint_h1
  GroupIso.Classical.family_binary_acyclic

-- `W4AdjR/SUOddHom`: Hom matching for vector targets and vector sources (`family:binary-acyclic`).
#assert_proved GroupIso.W4AdjR.dual_vec_hom_zero GroupIso.W4AdjR.herm_vec_zero₂
  GroupIso.W4AdjR.herm_triv_zero₂ GroupIso.W4AdjR.vec_add_zero GroupIso.W4AdjR.vec_triv_zero
  GroupIso.W4AdjR.vec_mat_zero GroupIso.W4AdjR.vec_matDual_zero

-- `W4AdjR/SUOddGroup`: `SU(σ, diag(hypH, 1))`, the parabolic and its odd index (
-- `family:binary-acyclic`).
#assert_proved GroupIso.W4AdjR.fromRows_add' GroupIso.W4AdjR.fromCols_add'
  GroupIso.W4AdjR.cT_fromBlocks' GroupIso.W4AdjR.B3 GroupIso.W4AdjR.B3_mul GroupIso.W4AdjR.B3_add
  GroupIso.W4AdjR.B3_neg GroupIso.W4AdjR.B3_sub GroupIso.W4AdjR.B3_inj GroupIso.W4AdjR.exists_B3
  GroupIso.W4AdjR.B3_one GroupIso.W4AdjR.B3_zero GroupIso.W4AdjR.cT_B3 GroupIso.W4AdjR.add_self₂
  GroupIso.W4AdjR.two_nsmul₂ GroupIso.W4AdjR.two_zsmul₂ GroupIso.W4AdjR.fromBlocks_sub'
  GroupIso.W4AdjR.neg_eq₂' GroupIso.W4AdjR.sub_eq_add₂ GroupIso.W4AdjR.hypO
  GroupIso.W4AdjR.hypO_eq GroupIso.W4AdjR.dO GroupIso.W4AdjR.dO_mul GroupIso.W4AdjR.dO_one
  GroupIso.W4AdjR.dO_B3 GroupIso.W4AdjR.dO_mem GroupIso.W4AdjR.dHom GroupIso.W4AdjR.dHom_coe
  GroupIso.W4AdjR.dHom_inv_coe GroupIso.W4AdjR.levO GroupIso.W4AdjR.levO_coe GroupIso.W4AdjR.cO
  GroupIso.W4AdjR.cO_coe GroupIso.W4AdjR.uOMat GroupIso.W4AdjR.RadOK GroupIso.W4AdjR.uOMat_mul
  GroupIso.W4AdjR.uOMat_zero GroupIso.W4AdjR.radOK_add GroupIso.W4AdjR.uOMat_mem
  GroupIso.W4AdjR.uOMat_inv GroupIso.W4AdjR.radOK_cT GroupIso.W4AdjR.uOG GroupIso.W4AdjR.uOG_coe
  GroupIso.W4AdjR.uOG_mul GroupIso.W4AdjR.radOK_herm GroupIso.W4AdjR.uOG_mul_cO
  GroupIso.W4AdjR.cO_eq_uOG GroupIso.W4AdjR.radOK_levi GroupIso.W4AdjR.levO_mul_uOG
  GroupIso.W4AdjR.hypO_mul_self GroupIso.W4AdjR.cT_hypO GroupIso.W4AdjR.suO_inv_coe
  GroupIso.W4AdjR.hyp_conj_B3 GroupIso.W4AdjR.blkC GroupIso.W4AdjR.blkF GroupIso.W4AdjR.blkG
  GroupIso.W4AdjR.blkK GroupIso.W4AdjR.blkC_B3 GroupIso.W4AdjR.blkF_B3 GroupIso.W4AdjR.blkG_B3
  GroupIso.W4AdjR.blkK_B3 GroupIso.W4AdjR.parO GroupIso.W4AdjR.mem_parO_iff
  GroupIso.W4AdjR.cO_mem_parO GroupIso.W4AdjR.eq_zero_of_herm_sandwich
  GroupIso.W4AdjR.eq_zero_of_cT_mul_self GroupIso.W4AdjR.mem_parO_of_conj
  GroupIso.W4AdjR.parO_index_odd GroupIso.W4AdjR.blkK_mul_of_mem GroupIso.W4AdjR.blkK_mul_parO
  GroupIso.W4AdjR.blkK_one GroupIso.W4AdjR.tEntry GroupIso.W4AdjR.parO0
  GroupIso.W4AdjR.parO0_index_isUnit GroupIso.W4AdjR.parO0_decomp

-- `W4AdjR/SUOddLevi`: the Levi normalization (`family:binary-acyclic`).
#assert_proved GroupIso.W4AdjR.adS_dHom GroupIso.W4AdjR.levU_inv_coe GroupIso.W4AdjR.adS_levO
  GroupIso.W4AdjR.levUMat_mul_fromRows GroupIso.W4AdjR.fromCols_mul_levUMat
  GroupIso.W4AdjR.fromRows_sub' GroupIso.W4AdjR.fromCols_sub' GroupIso.W4AdjR.toRows₁_add'
  GroupIso.W4AdjR.toRows₂_add' GroupIso.W4AdjR.toCols₁_add' GroupIso.W4AdjR.toCols₂_add'
  GroupIso.W4AdjR.toBlocks₁₁_add' GroupIso.W4AdjR.toBlocks₁₂_add'
  GroupIso.W4AdjR.toBlocks₂₁_add' GroupIso.W4AdjR.toBlocks₂₂_add' GroupIso.W4AdjR.vec_blk_h1
  GroupIso.W4AdjR.row_blk_h1 GroupIso.W4AdjR.triv_blk GroupIso.W4AdjR.levi_suO

-- `W4AdjR/SUOddRad`: the center and the non-central radical (`family:binary-acyclic`).
#assert_proved GroupIso.W4AdjR.hermS_vec_zero GroupIso.W4AdjR.hermS_triv_zero GroupIso.W4AdjR.col
  GroupIso.W4AdjR.col_vec GroupIso.W4AdjR.mul_col GroupIso.W4AdjR.mul_vec_apply
  GroupIso.W4AdjR.glTwistF_dual_eq GroupIso.W4AdjR.glTwistF_eq_map GroupIso.W4AdjR.uU_inv_coe
  GroupIso.W4AdjR.adS_cO GroupIso.W4AdjR.uMat_mul_fromRows GroupIso.W4AdjR.fromCols_mul_uMat
  GroupIso.W4AdjR.center_suO GroupIso.W4AdjR.blkA GroupIso.W4AdjR.blkB GroupIso.W4AdjR.blkD
  GroupIso.W4AdjR.blkE GroupIso.W4AdjR.blkH GroupIso.W4AdjR.B3_blk GroupIso.W4AdjR.blk_B3
  GroupIso.W4AdjR.uOG_congr GroupIso.W4AdjR.radOK_canon GroupIso.W4AdjR.herm_of_radOK
  GroupIso.W4AdjR.uOG_inv_coe GroupIso.W4AdjR.adS_uOG_B3 GroupIso.W4AdjR.levO_inv_coe
  GroupIso.W4AdjR.adS_levO_B3 GroupIso.W4AdjR.noncentral_suO

-- `W4AdjR/SUOddMain`: assembly and change of basis (`family:binary-acyclic`).
#assert_proved GroupIso.W4AdjR.suO_adj_h1 GroupIso.W4AdjR.su_adjoint_h1_odd'

end GroupIso.Verification
