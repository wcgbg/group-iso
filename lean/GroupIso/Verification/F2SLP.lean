import GroupIso.Deg2.Ctrl.MainWeak
import GroupIso.F2SLP.Outputs
import GroupIso.F2SLP.LocalSizeWords
import GroupIso.Verification.Audit

/-! Axiom audit for faithfulness wave 2, key `SLP`.

* `evaluation:weaker-exclusion`, the variant theorems:
  `GroupIso.Deg2.transport_degree_two_evaluation_weak` (`transport:degree-two-evaluation` under the
  weaker separation hypothesis, `Deg2/Ctrl/MainWeak.lean`),
  `GroupIso.Deg2.transport_tree_general_weak`
  (`transport:tree-general` under that hypothesis) and `GroupIso.Deg2.tree_general_eval_weak`
  (`Deg2/Ctrl/TreeWeak.lean`). The recursion carries the condition on simple sections parametrized
  by the kind of run (`Alg.RootPar.weak`, `Alg.Pre.hered`, `HeredGood` in `Deg2/WeakSep.lean`); the
  local step uses it only through `R4.quasisimple_sep_good`.
* The output convention of `prelim:group-encoding` (straight-line programs in `𝒮` for all returned
  elements): `GroupIso.F2SLP.with_slp`, `GroupIso.F2SLP.qtmt_with_slp` (`F2SLP/TransSLP.lean`,
  `F2SLP/Outputs.lean`) and the instances `GroupIso.MTC.thm_deg1_slp`,
  `GroupIso.Deg2.thm_deg2_slp`, `GroupIso.ThreeTensor.thm_deg3_slp`,
  `GroupIso.Deg2.transport_degree_two_evaluation_slp`,
  `GroupIso.Deg2.transport_degree_two_evaluation_weak_slp`.
* `transport:local-size` (i) (`transport:local-size`, "a basis of `S ∩ M` with words in the
  generators of `S`"): `GroupIso.Deg2.transport_local_size_words` and
  `GroupIso.F2SLP.affine_kernel_slp` (`F2SLP/LocalSizeWords.lean`): every translation of `S`, in
  particular every basis vector computed by `transport_local_size`, is computed by a well-formed
  straight-line program in the generators of `S` of polynomial length (built in
  `F2SLP/KerWords.lean` from the presentation program, the relator words, the membership programs,
  conjugation steps and products, `F2SLP/SLPCompose.lean`, `F2SLP/SLPRep.lean`,
  `F2SLP/Closure.lean`).

No new cited axioms (the programs come from `Cited.sims71_membership` and
`Cited.kl90_presentation`). -/

namespace GroupIso.Verification

-- `evaluation:weaker-exclusion`: the variant theorems.
#assert_proved GroupIso.Deg2.transport_degree_two_evaluation_weak
  GroupIso.Deg2.transport_tree_general_weak GroupIso.Deg2.tree_general_eval_weak

-- The hereditary condition and the weaker separation hypothesis.
#assert_proved GroupIso.Deg2.secGood_ssbClause_iff GroupIso.Deg2.heredGood_false_iff
  GroupIso.Deg2.heredGood_true_iff GroupIso.Deg2.SecGood.of_section GroupIso.Deg2.SecGood.subgroup
  GroupIso.Deg2.SecGood.of_surjective GroupIso.Deg2.SecGood.mono
  GroupIso.Deg2.SecGood.of_subsingleton GroupIso.Deg2.SecGood.of_le GroupIso.Deg2.SecGood.of_ker_le
  GroupIso.Deg2.SecGood.extension GroupIso.Deg2.SecGood.prod
  GroupIso.Deg2.SimpleSectionBound.heredGood GroupIso.Deg2.SecGood.heredGood_true
  GroupIso.Deg2.SecGood.heredGood_mono
  GroupIso.Deg2.R4.quasisimple_sep_of_not_section GroupIso.Deg2.R4.quasisimple_sep_good

-- The evaluation problem under the weaker hypothesis, and its root call.
#assert_proved GroupIso.Deg2.simpleSectionBound_of_card_le GroupIso.Deg2.catalogueOK_of_W
  GroupIso.Deg2.EvalQTMTInst.ValidW.toAnyW GroupIso.Deg2.EvalQTMTInst.ValidAnyW.toAny
  GroupIso.Deg2.EvalQTMTInst.ValidW.toValid GroupIso.Deg2.EvalQTMTInst.ValidAny.toAnyW
  GroupIso.Deg2.EvalQTMTInst.Valid.toW GroupIso.Deg2.EvalQTMTInst.ValidW.mono
  GroupIso.Deg2.F2SLP.hered_rootW GroupIso.Deg2.F2SLP.sizeOK_rootW GroupIso.Deg2.F2SLP.pre_rootW
  GroupIso.Deg2.F2SLP.spec_of_post_rootW GroupIso.Deg2.F2SLP.bounds_evalPar_weak
  GroupIso.Deg2.F2SLP.activeLe2_rootW
  GroupIso.Deg2.W3Eval.local_evalW

-- Straight-line programs for the returned elements (`prelim:group-encoding`).
#assert_proved GroupIso.F2SLP.elemsOf_polyTime GroupIso.F2SLP.slp_of_mem GroupIso.F2SLP.with_slp
  GroupIso.F2SLP.mem_of_transOutSpec GroupIso.F2SLP.mem_of_specOver
  GroupIso.F2SLP.qtmt_with_slp GroupIso.MTC.thm_deg1_slp GroupIso.Deg2.thm_deg2_slp
  GroupIso.ThreeTensor.thm_deg3_slp GroupIso.Deg2.eval_with_slp
  GroupIso.Deg2.transport_degree_two_evaluation_slp
  GroupIso.Deg2.transport_degree_two_evaluation_weak_slp

-- `transport:local-size` (i) with words.
#assert_proved GroupIso.Deg2.transport_local_size_words GroupIso.F2SLP.affine_kernel_slp
  GroupIso.F2SLP.wordBound_poly GroupIso.F2SLP.corrSLPs_polyTime GroupIso.F2SLP.kerVec_slp
  GroupIso.F2SLP.start_rep GroupIso.F2SLP.corr_step GroupIso.F2SLP.rel_step
  GroupIso.F2SLP.corrVec_spec' GroupIso.F2SLP.vals_liftPos GroupIso.F2SLP.ext_list
  GroupIso.F2SLP.closure_rep GroupIso.F2SLP.span_rep GroupIso.F2SLP.subst_rep
  GroupIso.F2SLP.conj_rep GroupIso.F2SLP.conjInv_rep GroupIso.F2SLP.mulInv_rep
  GroupIso.F2SLP.prod_rep GroupIso.F2SLP.slp_of_rep GroupIso.F2SLP.run_subst
  GroupIso.F2SLP.run_shift GroupIso.F2SLP.run_wordAux GroupIso.F2SLP.run_mulChain

end GroupIso.Verification
