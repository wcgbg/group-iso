import GroupIso.Deg2.Ctrl.TreeFull
import GroupIso.Deg2.WeakerExclusion
import GroupIso.Deg2.Enc.Main
import GroupIso.MTC.Deg1Enc
import GroupIso.Deg2.Enc.InterCore
import GroupIso.Verification.Audit

/-! Axiom audit for faithfulness wave 1, key `Deg2`.

* `GroupIso.Deg2.F1Deg2.transport_tree_general_full` (**`transport:tree-general`**, `transport:tree-general`) and `GroupIso.Deg2.F1Deg2.transport_tree_full` (**`transport:tree`**, `transport:conditional-interface-later-sections`): the recursion on the data of `quadratic:evaluation-problem` with any number of
  active factors per summand (`EvalQTMTInst.ValidAny`) and a local step meeting `Alg.LocalOK`
  (`GroupIso/Deg2/Ctrl/TreeFull.lean`; the root lemmas of `Deg2/Ctrl/EvalRoot.lean` now take
  `ValidAny`).
* `GroupIso.Deg2.evaluation_weaker_exclusion` and
  `GroupIso.Deg2.weakerExclusion_of_simpleSectionBound` (**`evaluation:weaker-exclusion`**,
  `evaluation:weaker-exclusion`): the separation and automatic-condition claims of the remark
  (`GroupIso/Deg2/WeakerExclusion.lean`).
* `GroupIso.Deg2.thm_deg2_enc` (**`thm:deg2`**, `thm:deg2`) and `GroupIso.MTC.thm_deg1_enc`
  (**`thm:deg1`**, `thm:deg1`) for groups in the original encoding with matrix and
  permutation coordinates (`prelim:group-encoding`, `a = 0`), from the generic reduction
  `F1Deg2.enc_of_perm_Fp` / `enc_of_perm_Fq` (`GroupIso/Deg2/Enc/*.lean`).
* `GroupIso.Deg2.transport_intersection_lifts` (**`transport:intersection`**, `transport:intersection`): the group-level content of the clause on full kernels and lifts for images of
  originally encoded groups (`GroupIso/Deg2/Enc/InterCore.lean`).

No new cited axioms. -/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Deg2.F1Deg2.transport_tree_general_full
  GroupIso.Deg2.F1Deg2.transport_tree_full
  GroupIso.Deg2.evaluation_weaker_exclusion GroupIso.Deg2.weakerExclusion_of_simpleSectionBound
  GroupIso.Deg2.thm_deg2_enc GroupIso.MTC.thm_deg1_enc
  GroupIso.Deg2.transport_intersection_lifts

-- `transport:tree-general` with any `b_σ`: validity and the root bounds.
#assert_proved GroupIso.Deg2.EvalQTMTInst.Valid.toAny GroupIso.Deg2.F1Deg2.bounds_evalPar_any
  GroupIso.Deg2.W4Eval.pre_rootE GroupIso.Deg2.W4Eval.spec_of_post_rootE
  GroupIso.Deg2.W4Eval.invOK_adE

-- `evaluation:weaker-exclusion`.
#assert_proved GroupIso.Deg2.not_comm_center_quot

-- The original encoding: the reduction to permutation groups.
#assert_proved GroupIso.F1Deg2.phiE_injective GroupIso.F1Deg2.gensE_rep
  GroupIso.F1Deg2.exists_gen GroupIso.F1Deg2.redH GroupIso.F1Deg2.eqvE_gen
  GroupIso.F1Deg2.colsE_spec GroupIso.F1Deg2.readE_spec GroupIso.F1Deg2.eltE_rep
  GroupIso.F1Deg2.pull_push GroupIso.F1Deg2.pullCh_pushCh GroupIso.F1Deg2.repOK_iff
  GroupIso.F1Deg2.cocycleOK_iff GroupIso.F1Deg2.mem_trans_iff
  GroupIso.F1Deg2.redInst_validOver GroupIso.F1Deg2.specOver_of_red
  GroupIso.F1Deg2.gensE_polyTime GroupIso.F1Deg2.redInst_polyTime
  GroupIso.F1Deg2.colsE_polyTime GroupIso.F1Deg2.readE_polyTime GroupIso.F1Deg2.eltE_polyTime
  GroupIso.F1Deg2.outE_polyTime GroupIso.F1Deg2.enc_alg_polyTime
  GroupIso.F1Deg2.enc_of_perm_Fp GroupIso.F1Deg2.enc_of_perm_Fq

end GroupIso.Verification
