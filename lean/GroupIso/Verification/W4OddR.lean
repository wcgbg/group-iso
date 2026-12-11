import GroupIso.Classical.OddChainInj
import GroupIso.Classical.OddImage
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4 of Phase 2, key `OddR`: the injectivity and embedding steps of
`family:chain-injectives` (proof of `family:chain-injectives`) in `Classical/OddChainInj.lean`, and the
same-factor step `odd_image_sameFactor` of `family:odd-image` (proof of `family:odd-image`) in
`Classical/OddImage.lean` (both moved, statements unchanged, from `Classical/OddCharBase.lean`),
with helpers in `Classical/W4OddR/` and `Classical/W4OddR/Emb/`. The embedding step is proved
modulo `W4OddR.crossFactor_semisimple`.
-/

namespace GroupIso.Verification

-- `W4OddR/Separate`: separating an absolutely irreducible summand from a simple subquotient of
-- another dimension (the two-sided Chinese remainder step, `family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.envAlg_mul_mem GroupIso.Classical.W4OddR.one_mem_envAlg
  GroupIso.Classical.W4OddR.envAlg_apply_mem GroupIso.Classical.W4OddR.sum_mul_mem
  GroupIso.Classical.W4OddR.exists_spread GroupIso.Classical.W4OddR.exists_sep

-- `W4OddR/SepFactor`: the matrix modules `M_i` separate inside `⊕_i Mat(n_i, K_i)`
-- (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.aug_mem_adjM0 GroupIso.Classical.W4OddR.aug_scalM
  GroupIso.Classical.W4OddR.aug_le_envFp GroupIso.Classical.W4OddR.envFp_smul
  GroupIso.Classical.W4OddR.mem_formAdjKer_add GroupIso.Classical.W4OddR.formAdj_formAdj
  GroupIso.Classical.W4OddR.formAdj_decomp GroupIso.Classical.W4OddR.formSep
  GroupIso.Classical.W4OddR.formDim GroupIso.Classical.W4OddR.sp_root_sk
  GroupIso.Classical.W4OddR.omega_root_sk GroupIso.Classical.W4OddR.four_of_root
  GroupIso.Classical.W4OddR.ne_zero_of_trace GroupIso.Classical.W4OddR.factorSep
  GroupIso.Classical.W4OddR.exists_joint_sep

-- `W4OddR/ChainInjSep`: the dual right ideals, for factors of every type (`family:chain-injectives`).
#assert_proved GroupIso.Classical.W4OddR.exists_trDef_ne_zero'
  GroupIso.Classical.W4OddR.trDef_nondeg' GroupIso.Classical.W4OddR.adjust_sep
  GroupIso.Classical.W4OddR.atIdx_injective_sep GroupIso.Classical.W4OddR.jN_injective_sep

-- `family:chain-injectives`: the injectivity step and part (1) are proved.
#assert_proved GroupIso.Classical.chain_injectives_injective
  GroupIso.Classical.chain_injectives_models

-- `W4OddR/SumSimple`: sums of simple invariant subgroups; restriction of scalars keeps
-- semisimplicity (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.IsSimpleInv GroupIso.Classical.W4OddR.SumSimple
  GroupIso.Classical.W4OddR.isInv_sSup GroupIso.Classical.W4OddR.isInv_bot
  GroupIso.Classical.W4OddR.isInv_top GroupIso.Classical.W4OddR.sumSimple_isInv
  GroupIso.Classical.W4OddR.exists_simple_le GroupIso.Classical.W4OddR.ss_of_sumSimple
  GroupIso.Classical.W4OddR.sumSimple_of_ss GroupIso.Classical.W4OddR.sumSimple_bot
  GroupIso.Classical.W4OddR.sumSimple_sup GroupIso.Classical.W4OddR.sumSimple_iSup
  GroupIso.Classical.W4OddR.eq_of_map_eq GroupIso.Classical.W4OddR.sumSimple_comap
  GroupIso.Classical.W4OddR.isSimpleInv_comap_equiv GroupIso.Classical.W4OddR.sumSimple_of_irred
  GroupIso.Classical.W4OddR.sumSimple_of_trivial

-- `W4OddR/Decomp`: decompositions `S ⊕ ⊕_j R_j` and their transport (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.HasDecomp GroupIso.Classical.W4OddR.HasDecomp.toFin
  GroupIso.Classical.W4OddR.hasDecomp_of_sumSimple GroupIso.Classical.W4OddR.hasDecomp_mk
  GroupIso.Classical.W4OddR.HasDecomp.comap GroupIso.Classical.W4OddR.HasDecomp.target
  GroupIso.Classical.W4OddR.piRep GroupIso.Classical.W4OddR.piRep_apply
  GroupIso.Classical.W4OddR.mem_map_single GroupIso.Classical.W4OddR.map_eval_map_single
  GroupIso.Classical.W4OddR.hasDecomp_pi

-- `W4OddR/Restrict`: restriction of scalars `K ⊗_L K ≅ ∏_ψ K` and Frobenius twists
-- (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.ded_zero GroupIso.Classical.W4OddR.surj_of_inj_card
  GroupIso.Classical.W4OddR.ded_rows GroupIso.Classical.W4OddR.exists_restrict
  GroupIso.Classical.W4OddR.exists_frob_eq GroupIso.Classical.W4OddR.iterateFrobenius_apply'
  GroupIso.Classical.W4OddR.iterateFrobenius_period GroupIso.Classical.W4OddR.twistHom_val
  GroupIso.Classical.W4OddR.iterateFrobenius_comp GroupIso.Classical.W4OddR.twistDual_map_frob
  GroupIso.Classical.W4OddR.twistDualHom_add_period

-- `W4OddR/Pair`: tensor products `X ↦ A X Bᵀ` over `F_p` (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.pairZ GroupIso.Classical.W4OddR.pairZ_apply
  GroupIso.Classical.W4OddR.HasDecomp.pair_mul GroupIso.Classical.W4OddR.HasDecomp.pair_transpose
  GroupIso.Classical.W4OddR.HasDecomp.pair_map GroupIso.Classical.W4OddR.irred_of_absIrred
  GroupIso.Classical.W4OddR.irred_of_envAlg_top GroupIso.Classical.W4OddR.sumSimple_pair_of_irred

-- `W4OddR/PairComp`: one same-factor component `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}`
-- (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.compRep GroupIso.Classical.W4OddR.clBasic_zero_false
  GroupIso.Classical.W4OddR.clBasic_zero_true GroupIso.Classical.W4OddR.compRep_conj
  GroupIso.Classical.W4OddR.adj_split GroupIso.Classical.W4OddR.twist_decomp
  GroupIso.Classical.W4OddR.square_decomp GroupIso.Classical.W4OddR.formAdjEnd_eq
  GroupIso.Classical.W4OddR.conj_decomp_form GroupIso.Classical.W4OddR.conj_decomp
  GroupIso.Classical.W4OddR.isom_flip GroupIso.Classical.W4OddR.su_flip
  GroupIso.Classical.W4OddR.zero_decomp GroupIso.Classical.W4OddR.sigma_frob
  GroupIso.Classical.W4OddR.comp_decomp

-- `W4OddR/NatIrred`: irreducibility of the basic modules (copied from `P6bPrSteps/Irred`).
#assert_proved GroupIso.Classical.W4OddR.CentFam GroupIso.Classical.W4OddR.irredFam_dual
  GroupIso.Classical.W4OddR.centFam_dual GroupIso.Classical.W4OddR.clForm_irr_cent
  GroupIso.Classical.W4OddR.clForm_twistDual_irr_cent

-- `W4OddR/Assemble`: same-factor products of two basic modules (`family:odd-image`).
#assert_proved GroupIso.Classical.W4OddR.rectZ GroupIso.Classical.W4OddR.rectZ_apply
  GroupIso.Classical.W4OddR.natZ GroupIso.Classical.W4OddR.natZ_apply
  GroupIso.Classical.W4OddR.HasDecomp.rect_transpose GroupIso.Classical.W4OddR.basic_mat
  GroupIso.Classical.W4OddR.basic_eq_of_eval GroupIso.Classical.W4OddR.trivial_of_basic_ne
  GroupIso.Classical.W4OddR.projI GroupIso.Classical.W4OddR.projI_surj
  GroupIso.Classical.W4OddR.decomp_triv_triv GroupIso.Classical.W4OddR.colE
  GroupIso.Classical.W4OddR.colE_apply GroupIso.Classical.W4OddR.mul_colE
  GroupIso.Classical.W4OddR.decomp_basic_triv GroupIso.Classical.W4OddR.decomp_basic_basic
  GroupIso.Classical.W4OddR.sameFactorDecomp_of

-- `family:odd-image`: the same-factor step, hence the whole proposition, is proved (modulo the
-- cited inputs of `oddFactorFacts`).
#assert_proved GroupIso.Classical.odd_image_sameFactor GroupIso.Classical.family_odd_image

-- `family:chain-injectives` rests only on the embedding step (weaker than the assertion modulo
-- `crossFactor_semisimple` below).
#assert_proved_modulo GroupIso.Classical.family_chain_injectives
  [GroupIso.Classical.chain_injectives_embedding]

-- `W4OddR/Emb/Linear`: `F_p`-linear algebra for subquotient embeddings (`family:chain-injectives`).
#assert_proved GroupIso.Classical.W4OddR.exists_extend_hom_aux
  GroupIso.Classical.W4OddR.exists_proj_aux GroupIso.Classical.W4OddR.exists_section_aux
  GroupIso.Classical.W4OddR.exists_functional_aux GroupIso.Classical.W4OddR.exists_extend_hom
  GroupIso.Classical.W4OddR.exists_proj GroupIso.Classical.W4OddR.exists_section
  GroupIso.Classical.W4OddR.exists_functional GroupIso.Classical.W4OddR.EmbedsAdd.restrict
  GroupIso.Classical.W4OddR.EmbedsAdd.sup

-- `W4OddR/Emb/Good`: linked and good subquotients; the splitting lemma (`family:odd-image`,
-- `family:odd-image`, `family:chain-injectives`).
#assert_proved GroupIso.Classical.W4OddR.Linked GroupIso.Classical.W4OddR.Good
  GroupIso.Classical.W4OddR.good_bot GroupIso.Classical.W4OddR.good_of_simple
  GroupIso.Classical.W4OddR.isInv_finset_sup GroupIso.Classical.W4OddR.good_sup
  GroupIso.Classical.W4OddR.good_finset_sup GroupIso.Classical.W4OddR.good_iSup
  GroupIso.Classical.W4OddR.proj_props GroupIso.Classical.W4OddR.goursat

-- `W4OddR/Emb/Local`: one target model for all vectors; maximal subgroups avoiding a vector
-- (`family:chain-injectives`).
#assert_proved GroupIso.Classical.W4OddR.exists_monolithic GroupIso.Classical.W4OddR.LocalEmb
  GroupIso.Classical.W4OddR.embeds_of_local

-- `W4OddR/Emb/Chain`: the chain injectives of a subfamily as target models (`family:matrix-enveloping-algebras-injective-quotients`).
#assert_proved GroupIso.Classical.W4OddR.isAInjective_comp GroupIso.Classical.W4OddR.subFam
  GroupIso.Classical.W4OddR.subProj GroupIso.Classical.W4OddR.subProj_apply
  GroupIso.Classical.W4OddR.subProj_surjective GroupIso.Classical.W4OddR.chainRep
  GroupIso.Classical.W4OddR.chainRep_apply GroupIso.Classical.W4OddR.chainN
  GroupIso.Classical.W4OddR.chainP GroupIso.Classical.W4OddR.chainP_le_fixed
  GroupIso.Classical.W4OddR.isInv_chainP GroupIso.Classical.W4OddR.chainP_le
  GroupIso.Classical.W4OddR.chainW_p GroupIso.Classical.W4OddR.isAInjective_chain
  GroupIso.Classical.W4OddR.twistDualHom_zero_false GroupIso.Classical.W4OddR.isBasicRep_nat
  GroupIso.Classical.W4OddR.natHomSum GroupIso.Classical.W4OddR.natHomSum_rep
  GroupIso.Classical.W4OddR.chainP_le_sigma GroupIso.Classical.W4OddR.chainModel

-- `W4OddR/Emb/ChainGood`: copies of `M_i` are good; algebra relations (`family:odd-image`,
-- `family:matrix-enveloping-algebras-injective-quotients`).
#assert_proved GroupIso.Classical.W4OddR.finsupp_sum_apply GroupIso.Classical.W4OddR.RelOn
  GroupIso.Classical.W4OddR.relOn_sup GroupIso.Classical.W4OddR.relOn_iSup
  GroupIso.Classical.W4OddR.relOn_linked GroupIso.Classical.W4OddR.subRep
  GroupIso.Classical.W4OddR.subRep_apply GroupIso.Classical.W4OddR.subRep_rel
  GroupIso.Classical.W4OddR.chainRep_single GroupIso.Classical.W4OddR.relOn_chain
  GroupIso.Classical.W4OddR.trivial_linked GroupIso.Classical.W4OddR.socle_one
  GroupIso.Classical.W4OddR.good_chain

-- `W4OddR/Emb/Core`: subquotients of a decomposed `HomSum` embed in target models
-- (`family:chain-injectives`).
#assert_proved GroupIso.Classical.W4OddR.homSum_p GroupIso.Classical.W4OddR.homSum_finite
  GroupIso.Classical.W4OddR.ss_of_le GroupIso.Classical.W4OddR.good_chain'
  GroupIso.Classical.W4OddR.relOn_chain' GroupIso.Classical.W4OddR.embeds_of_decomp

-- `W4OddR/Emb/HomDecomp`: the decomposition of a `HomSum` (`family:odd-image`, `family:chain-injectives`); the
-- glue is proved; the cross-factor step `crossFactor_semisimple` was `sorry` here and is proved in
-- wave 5 (see `Verification/W5HomRange.lean`).
#assert_proved GroupIso.Classical.W4OddR.ChainDecomp GroupIso.Classical.W4OddR.chainDecomp_triv
  GroupIso.Classical.W4OddR.chainDecomp_of_ss GroupIso.Classical.W4OddR.loc_of_basicOf
  GroupIso.Classical.W4OddR.sumRep GroupIso.Classical.W4OddR.sumInc
  GroupIso.Classical.W4OddR.sumProj GroupIso.Classical.W4OddR.sumProj_sumInc
  GroupIso.Classical.W4OddR.sumProj_sumInc_ne GroupIso.Classical.W4OddR.sumProj_rep
  GroupIso.Classical.W4OddR.rep_sumInc GroupIso.Classical.W4OddR.eq_sum_sumInc
#assert_proved_modulo GroupIso.Classical.W4OddR.summand_decomp
  [GroupIso.Classical.W4OddR.crossFactor_semisimple]
#assert_proved_modulo GroupIso.Classical.W4OddR.homSum_decomp
  [GroupIso.Classical.W4OddR.crossFactor_semisimple]
#assert_proved_modulo GroupIso.Classical.W4OddR.embeds_of_odd_image
  [GroupIso.Classical.W4OddR.crossFactor_semisimple]

-- `family:chain-injectives`: the embedding step, hence the whole lemma, rests only on
-- `crossFactor_semisimple` (and the cited inputs of `family:odd-image`).
#assert_proved_modulo GroupIso.Classical.chain_injectives_embedding
  [GroupIso.Classical.W4OddR.crossFactor_semisimple]
#assert_proved_modulo GroupIso.Classical.family_chain_injectives
  [GroupIso.Classical.W4OddR.crossFactor_semisimple]

end GroupIso.Verification
