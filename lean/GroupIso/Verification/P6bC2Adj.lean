import GroupIso.Classical.CharTwo.H1
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2 (second wave), key `C2Adj`: `family:binary-adjoint`
(`family:adjoint-modules`) and the torus-weight step of `family:unitary-h1-transfer`
(`family:first-cohomology-characteristic-two`).

* `chainInjectives_of_jointChainAlgebra` (`family:binary-adjoint`, with the field-trace pairings of
  `family:chain-injectives`) is proved, without cited axioms, in
  `Classical/P6bC2Adj/{Inj,Factor,Joint,ChainInj}.lean`.
* `unitary_h1_conj_invariant` (`family:unitary-h1-transfer`) is proved, without cited axioms, in
  `Classical/P6bC2Adj/{Weights,H1Unitary}.lean`; hence `family_unitary_h1_transfer` is proved.
* `binary_adjoint_chainProps` and `binary_adjoint_jointChainAlgebra`, and so
  `family_binary_adjoint`, are reduced to the elementary steps
  `P6bC2Adj.binary_adjoint_chain_nonsplit`, `P6bC2Adj.binary_adjoint_chain_semisimple` and
  `P6bC2Adj.binary_adjoint_singleChain_surj` (`Classical/P6bC2Adj/AdjSteps.lean`, proved in wave 4).
-/

namespace GroupIso.Verification

-- The targets that are proved, and what they complete.
#assert_proved GroupIso.Classical.chainInjectives_of_jointChainAlgebra
  GroupIso.Classical.unitary_h1_conj_invariant GroupIso.Classical.family_unitary_h1_transfer

-- `P6bC2Adj/AdjSteps`: the strict chain of `family:binary-adjoint`.
#assert_proved GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_strict

-- The targets that are reduced to the remaining elementary steps.
#assert_proved_modulo GroupIso.Classical.binary_adjoint_chainProps
  [GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_nonsplit,
    GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_semisimple]
#assert_proved_modulo GroupIso.Classical.binary_adjoint_jointChainAlgebra
  [GroupIso.Classical.P6bC2Adj.binary_adjoint_singleChain_surj]
#assert_proved_modulo GroupIso.Classical.family_binary_adjoint
  [GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_nonsplit,
    GroupIso.Classical.P6bC2Adj.binary_adjoint_chain_semisimple,
    GroupIso.Classical.P6bC2Adj.binary_adjoint_singleChain_surj]

-- `P6bC2Adj/Inj`: injectivity from a perfect pairing with a right ideal (`family:cogenerators`).
#assert_proved GroupIso.Classical.P6bC2Adj.exists_finsupp_of_mem_envFp
  GroupIso.Classical.P6bC2Adj.mul_mem_envFp GroupIso.Classical.P6bC2Adj.one_mem_envFp
  GroupIso.Classical.P6bC2Adj.envFp_mem_of_isInv
  GroupIso.Classical.P6bC2Adj.exists_section_of_pairing_aux
  GroupIso.Classical.P6bC2Adj.exists_section_of_pairing
  GroupIso.Classical.P6bC2Adj.exists_extend_aux GroupIso.Classical.P6bC2Adj.exists_extend_add
  GroupIso.Classical.P6bC2Adj.isAInjective_of_pairing

-- `P6bC2Adj/Factor`: linear algebra over the defining field of one chain.
#assert_proved GroupIso.Classical.P6bC2Adj.defSub GroupIso.Classical.P6bC2Adj.mem_defSub
  GroupIso.Classical.P6bC2Adj.smul_mem_adjM0 GroupIso.Classical.P6bC2Adj.adjMk
  GroupIso.Classical.P6bC2Adj.adjM0k GroupIso.Classical.P6bC2Adj.smul_one_eq_scalar
  GroupIso.Classical.P6bC2Adj.mem_scalM_iff GroupIso.Classical.P6bC2Adj.one_mem_adjM
  GroupIso.Classical.P6bC2Adj.exists_trZ_ne_zero GroupIso.Classical.P6bC2Adj.trZ_map
  GroupIso.Classical.P6bC2Adj.halfElt_spec GroupIso.Classical.P6bC2Adj.exists_trDef_ne_zero
  GroupIso.Classical.P6bC2Adj.trDef_nondeg GroupIso.Classical.P6bC2Adj.trDef_surj
  GroupIso.Classical.P6bC2Adj.exists_adjM_decomp
  GroupIso.Classical.P6bC2Adj.exists_functional_of_notMem
  GroupIso.Classical.P6bC2Adj.exists_functional_one GroupIso.Classical.P6bC2Adj.exists_proj_adjM0
  GroupIso.Classical.P6bC2Adj.smulRightBlock GroupIso.Classical.P6bC2Adj.smulRightBlock_apply
  GroupIso.Classical.P6bC2Adj.isChainBlock_smulRight GroupIso.Classical.P6bC2Adj.cornerBlock
  GroupIso.Classical.P6bC2Adj.cornerBlock_apply GroupIso.Classical.P6bC2Adj.isChainBlock_corner

-- `P6bC2Adj/Joint`: the joint module, block operators, the annihilator of `⊕_i M_i`.
#assert_proved GroupIso.Classical.P6bC2Adj.JW GroupIso.Classical.P6bC2Adj.jW_p
  GroupIso.Classical.P6bC2Adj.jN GroupIso.Classical.P6bC2Adj.jointConjRep_apply
  GroupIso.Classical.P6bC2Adj.isInv_jN GroupIso.Classical.P6bC2Adj.mem_atIdx
  GroupIso.Classical.P6bC2Adj.single_mem_atIdx GroupIso.Classical.P6bC2Adj.eq_single_of_mem_atIdx
  GroupIso.Classical.P6bC2Adj.atIdx_le_jN GroupIso.Classical.P6bC2Adj.single_mem_jN
  GroupIso.Classical.P6bC2Adj.isInv_atIdx GroupIso.Classical.P6bC2Adj.blockOp
  GroupIso.Classical.P6bC2Adj.exists_envFp_of_blocks GroupIso.Classical.P6bC2Adj.envFp_decomp
  GroupIso.Classical.P6bC2Adj.isChainBlock_zero GroupIso.Classical.P6bC2Adj.isChainBlock_single
  GroupIso.Classical.P6bC2Adj.single_blocks_apply GroupIso.Classical.P6bC2Adj.exists_envFp_single
  GroupIso.Classical.P6bC2Adj.envFp_update_smul GroupIso.Classical.P6bC2Adj.envFp_eq_zero_of_adjM

-- `P6bC2Adj/ChainInj`: the injectives and essential socles (`family:chain-injectives`).
#assert_proved GroupIso.Classical.P6bC2Adj.hn_pos GroupIso.Classical.P6bC2Adj.conjRep_mem_scalM
  GroupIso.Classical.P6bC2Adj.conjRep_mem_adjM0 GroupIso.Classical.P6bC2Adj.functional_scalM
  GroupIso.Classical.P6bC2Adj.functional_smul GroupIso.Classical.P6bC2Adj.mem_defFieldSub
  GroupIso.Classical.P6bC2Adj.smul_one_mem_traceDen
  GroupIso.Classical.P6bC2Adj.exists_of_mem_traceDen GroupIso.Classical.P6bC2Adj.traceDen_le_jN'
  GroupIso.Classical.P6bC2Adj.atIdx_socle GroupIso.Classical.P6bC2Adj.atIdx_injective
  GroupIso.Classical.P6bC2Adj.jN_socle GroupIso.Classical.P6bC2Adj.jN_injective

-- `P6bC2Adj/Weights`: simultaneous weight decomposition of commuting operators of finite order.
#assert_proved GroupIso.Classical.P6bC2Adj.lagr GroupIso.Classical.P6bC2Adj.sum_lagr
  GroupIso.Classical.P6bC2Adj.X_sub_mul_lagr GroupIso.Classical.P6bC2Adj.adjoin_mapsTo
  GroupIso.Classical.P6bC2Adj.exists_weight_proj GroupIso.Classical.P6bC2Adj.exists_weight_decomp

-- `P6bC2Adj/H1Unitary`: the torus-weight step (`family:unitary-h1-transfer`).
#assert_proved GroupIso.Classical.P6bC2Adj.conjOp GroupIso.Classical.P6bC2Adj.conjOp_apply
  GroupIso.Classical.P6bC2Adj.conjL_mem GroupIso.Classical.P6bC2Adj.conjOp_apply'
  GroupIso.Classical.P6bC2Adj.cocSub GroupIso.Classical.P6bC2Adj.cobSub
  GroupIso.Classical.P6bC2Adj.conjOp_mem_coc GroupIso.Classical.P6bC2Adj.conjOp_sub_mem_cob
  GroupIso.Classical.P6bC2Adj.coc_eq_zero_of_closure GroupIso.Classical.P6bC2Adj.diagElt
  GroupIso.Classical.P6bC2Adj.diagElt_val GroupIso.Classical.P6bC2Adj.diagElt_mul
  GroupIso.Classical.P6bC2Adj.diagElt_one GroupIso.Classical.P6bC2Adj.NormOne
  GroupIso.Classical.P6bC2Adj.nrm GroupIso.Classical.P6bC2Adj.nrm_val
  GroupIso.Classical.P6bC2Adj.update_norm GroupIso.Classical.P6bC2Adj.coordElt
  GroupIso.Classical.P6bC2Adj.coordElt_val GroupIso.Classical.P6bC2Adj.coordElt_commute
  GroupIso.Classical.P6bC2Adj.coordElt_pow GroupIso.Classical.P6bC2Adj.coordElt_pow_card
  GroupIso.Classical.P6bC2Adj.coordElt_mul_inv GroupIso.Classical.P6bC2Adj.det_coordElt
  GroupIso.Classical.P6bC2Adj.coordElt_commute_of_support GroupIso.Classical.P6bC2Adj.rep_diagElt
  GroupIso.Classical.P6bC2Adj.unitary_h1_conj_invariant_aux

end GroupIso.Verification
