import GroupIso.Deg2.Ctrl.Main
import GroupIso.Verification.Audit

/-!
# Audit of wave 3 of step P5, key `Eval`: `transport:degree-two-evaluation`

`GroupIso.Deg2.transport_degree_two_evaluation` (`transport:degree-two-evaluation`, proof of `transport:alternating-dominance-inherited-control`; moved, unchanged,
to `Deg2/Ctrl/Main.lean`) is proved from two steps, following the proof:

* `GroupIso.Deg2.W3Eval.tree_general_eval` (`Deg2/Ctrl/Tree.lean`; an algorithmic sub-step in
  wave 3, proved in wave 4, see `Verification/W4Eval.lean`): `transport:tree-general` applied to
  the evaluation problem, with the argument modules auxiliary, given a local step for calls with
  at most two active factors per summand (`LocalOK2`);
* `GroupIso.Deg2.W3Eval.local_eval` (`Deg2/Ctrl/Local.lean`): that local step, proved from the
  sub-steps `R4.joint_gens` and `R4.classical_reduce` of `transport:quadratic-terminal` and from
  `prop:deg2-classical`, which are already leaves of `GroupIso.headline` through `thm:deg2`, and
  the evaluation of the argument factors on their bases (`Deg2/Ctrl/Expand*.lean`, proved, no
  cited axiom).

Since wave 5 the target uses `GroupIso.W4R4.local_eval_large` (the local step for a large
threshold constant, `Deg2/Ctrl/LocalLarge.lean`) in place of `local_eval`; the first check below
names it accordingly.

So after wave 3 `headline` had the new leaf `tree_general_eval` in place of
`transport_degree_two_evaluation`, and no new cited axiom. Since wave 4, `tree_general_eval` rests
on the sub-steps of step R2 (`Verification/W4Eval.lean`), which were already leaves
of `headline`.
-/

namespace GroupIso.Verification

-- The target and the local step.
#assert_proved_modulo GroupIso.Deg2.transport_degree_two_evaluation
  [GroupIso.Deg2.W3Eval.tree_general_eval, GroupIso.W4R4.local_eval_large]
#assert_proved_modulo GroupIso.Deg2.W3Eval.local_eval
  [GroupIso.Deg2.R4.joint_gens, GroupIso.Deg2.R4.classical_reduce,
    GroupIso.Deg2.prop_deg2_classical]
-- Dependencies of the target.
#assert_proved_modulo GroupIso.Deg2.transport_degree_two_evaluation
  [GroupIso.Deg2.W3Eval.tree_general_eval, GroupIso.Deg2.R4.joint_gens,
    GroupIso.Deg2.R4.classical_reduce, GroupIso.Deg2.Cl2.merge_rewrite,
    GroupIso.Deg2.Cl.cl_projected, GroupIso.Classical.Alg.reprRed_cogenerator_odd,
    GroupIso.Classical.Alg.reprRed_cogenerator_two]

-- `Deg2/Ctrl/Expand.lean`: the coordinates of the expanded module, its entries at the source
-- coordinates, the source permutation and the coordinate change `phi`.
#assert_proved GroupIso.Deg2.W3Eval.auxF GroupIso.Deg2.W3Eval.actF GroupIso.Deg2.W3Eval.nA
  GroupIso.Deg2.W3Eval.dA GroupIso.Deg2.W3Eval.srcC GroupIso.Deg2.W3Eval.srcS
  GroupIso.Deg2.W3Eval.expZ GroupIso.Deg2.W3Eval.auxF_cons_aux GroupIso.Deg2.W3Eval.auxF_cons_act
  GroupIso.Deg2.W3Eval.actF_cons_aux GroupIso.Deg2.W3Eval.actF_cons_act GroupIso.Deg2.W3Eval.nA_nil
  GroupIso.Deg2.W3Eval.dA_nil GroupIso.Deg2.W3Eval.nA_cons_aux GroupIso.Deg2.W3Eval.nA_cons_act
  GroupIso.Deg2.W3Eval.dA_cons_aux GroupIso.Deg2.W3Eval.dA_cons_act
  GroupIso.Deg2.W3Eval.compDim_eq_nA_mul GroupIso.Deg2.W3Eval.srcC_lt
  GroupIso.Deg2.W3Eval.shapeDim_cons GroupIso.Deg2.W3Eval.shapeDim_append
  GroupIso.Deg2.W3Eval.shapeDim_replicate GroupIso.Deg2.W3Eval.shapeDim_expZ
  GroupIso.Deg2.W3Eval.srcS_lt GroupIso.Deg2.W3Eval.mv_one' GroupIso.Deg2.W3Eval.mv_kron_digits
  GroupIso.Deg2.W3Eval.mv_compMat_srcC GroupIso.Deg2.W3Eval.mv_shapeMat_append
  GroupIso.Deg2.W3Eval.mv_shapeMat_append' GroupIso.Deg2.W3Eval.mv_shapeMat_replicate
  GroupIso.Deg2.W3Eval.mv_shapeMat_expZ GroupIso.Deg2.W3Eval.compMat_eq_one
  GroupIso.Deg2.W3Eval.shapeMat_eq_one GroupIso.Deg2.W3Eval.factorMat_one_one
  GroupIso.Deg2.W3Eval.srcS_inj GroupIso.Deg2.W3Eval.phi GroupIso.Deg2.W3Eval.phiL
  GroupIso.Deg2.W3Eval.phiL_apply GroupIso.Deg2.W3Eval.srcEquiv GroupIso.Deg2.W3Eval.phi_injective
  GroupIso.Deg2.W3Eval.mulVec_phi

-- `Deg2/Ctrl/ExpandList.lean`: the capped list-level computation of the source coordinates.
#assert_proved GroupIso.Deg2.W3Eval.capMul_min GroupIso.Deg2.W3Eval.foldl_capMul
  GroupIso.Deg2.W3Eval.cprod_eq GroupIso.Deg2.W3Eval.cprod_le GroupIso.Deg2.W3Eval.facs_cons
  GroupIso.Deg2.W3Eval.pos_of_compDim GroupIso.Deg2.W3Eval.foldl_srcStep
  GroupIso.Deg2.W3Eval.srcCF_eq GroupIso.Deg2.W3Eval.cdC_eq GroupIso.Deg2.W3Eval.dAc_eq
  GroupIso.Deg2.W3Eval.nAc_eq GroupIso.Deg2.W3Eval.nAc_mul GroupIso.Deg2.W3Eval.foldl_walkStep
  GroupIso.Deg2.W3Eval.srcSF_eq

-- `Deg2/Ctrl/ExpandInst.lean`: the expanded instance; validity and the same transporter.
#assert_proved GroupIso.Deg2.W3Eval.evInst GroupIso.Deg2.W3Eval.shapeL_eq
  GroupIso.Deg2.W3Eval.compDim_le_D GroupIso.Deg2.W3Eval.hcnt_Q
  GroupIso.Deg2.W3Eval.shapeDim_extrasL GroupIso.Deg2.W3Eval.D_evInst GroupIso.Deg2.W3Eval.srcF_lt
  GroupIso.Deg2.W3Eval.srcF_inj GroupIso.Deg2.W3Eval.srcQ_eq GroupIso.Deg2.W3Eval.decFp_getD_zero
  GroupIso.Deg2.W3Eval.decVec_vmQ GroupIso.Deg2.W3Eval.mem_map_iff_of_injective
  GroupIso.Deg2.W3Eval.spanVecs_vmQ GroupIso.Deg2.W3Eval.factorMat_of_one
  GroupIso.Deg2.W3Eval.L_evInst_phi GroupIso.Deg2.W3Eval.toLin_comp_phiL
  GroupIso.Deg2.W3Eval.map_phiL_invariant GroupIso.Deg2.W3Eval.phi_injective_Q
  GroupIso.Deg2.W3Eval.cocycle_trans_evInst GroupIso.Deg2.W3Eval.degree_le
  GroupIso.Deg2.W3Eval.mem_shapeQ GroupIso.Deg2.W3Eval.wf_vmQ GroupIso.Deg2.W3Eval.valid_evInst

-- `Deg2/Ctrl/ExpandCall.lean`: the call with two positions; invariants, classical core,
-- same group and transporter.
#assert_proved GroupIso.Deg2.W3Eval.evBook GroupIso.Deg2.W3Eval.evCall GroupIso.Deg2.W3Eval.rootE
  GroupIso.Deg2.W3Eval.axL_iff GroupIso.Deg2.W3Eval.aux_trivial GroupIso.Deg2.W3Eval.active_le
  GroupIso.Deg2.W3Eval.x_len GroupIso.Deg2.W3Eval.getD_map_range GroupIso.Deg2.W3Eval.posOf_evCall
  GroupIso.Deg2.W3Eval.facOf_mem GroupIso.Deg2.W3Eval.compLen_evCall
  GroupIso.Deg2.W3Eval.parentOf_evCall GroupIso.Deg2.W3Eval.length_le_two
  GroupIso.Deg2.W3Eval.usedAt_zero GroupIso.Deg2.W3Eval.not_usedAt_one
  GroupIso.Deg2.W3Eval.botAt_evCall GroupIso.Deg2.W3Eval.book_evCall
  GroupIso.Deg2.W3Eval.sumL_filter_range GroupIso.Deg2.W3Eval.bnum_evCall
  GroupIso.Deg2.W3Eval.d_rootE GroupIso.Deg2.W3Eval.L_le_rootE GroupIso.Deg2.W3Eval.pd_le_budget
  GroupIso.Deg2.W3Eval.pS_le_budget GroupIso.Deg2.W3Eval.bounds_rootE
  GroupIso.Deg2.W3Eval.aux_evCall GroupIso.Deg2.W3Eval.dimBudget_evCall
  GroupIso.Deg2.W3Eval.hered_evCall GroupIso.Deg2.W3Eval.size_evCall GroupIso.Deg2.W3Eval.pre_evCall
  GroupIso.Deg2.W3Eval.coreGrp_evCall GroupIso.Deg2.W3Eval.tr_evCall
  GroupIso.Deg2.W3Eval.evCall_spec

-- `Deg2/Ctrl/ExpandPT.lean`: polynomial time of the call with two positions.
#assert_proved GroupIso.Deg2.W3Eval.facs_eq_T GroupIso.Deg2.W3Eval.cdC_eq_T
  GroupIso.Deg2.W3Eval.dAc_eq_T GroupIso.Deg2.W3Eval.nAc_eq_T GroupIso.Deg2.W3Eval.srcSF_eq_T
  GroupIso.Deg2.W3Eval.srcList_eq_T GroupIso.Deg2.W3Eval.shapeL_eq_T GroupIso.Deg2.W3Eval.capMul_pt
  GroupIso.Deg2.W3Eval.cprod_pt GroupIso.Deg2.W3Eval.cprod_pt' GroupIso.Deg2.W3Eval.srcStep_pt
  GroupIso.Deg2.W3Eval.srcFold_pt GroupIso.Deg2.W3Eval.srcCF_pt GroupIso.Deg2.W3Eval.srcCF_pt'
  GroupIso.Deg2.W3Eval.srcFold_le GroupIso.Deg2.W3Eval.srcCF_le GroupIso.Deg2.W3Eval.dL_pt'
  GroupIso.Deg2.W3Eval.axL_pt' GroupIso.Deg2.W3Eval.facsT_pt GroupIso.Deg2.W3Eval.facsT_pt'
  GroupIso.Deg2.W3Eval.cdT_pt GroupIso.Deg2.W3Eval.cdT_pt' GroupIso.Deg2.W3Eval.dAT_pt
  GroupIso.Deg2.W3Eval.dAT_pt' GroupIso.Deg2.W3Eval.nAT_pt GroupIso.Deg2.W3Eval.nAT_pt'
  GroupIso.Deg2.W3Eval.walkT_pt GroupIso.Deg2.W3Eval.srcSFT_pt GroupIso.Deg2.W3Eval.srcSFT_pt'
  GroupIso.Deg2.W3Eval.srcListT_pt GroupIso.Deg2.W3Eval.shapeLT_pt GroupIso.Deg2.W3Eval.vmapL_pt
  GroupIso.Deg2.W3Eval.extraDim_eq GroupIso.Deg2.W3Eval.extraDim_pt GroupIso.Deg2.W3Eval.shape_tuple
  GroupIso.Deg2.W3Eval.evTup_eq GroupIso.Deg2.W3Eval.evBook_eq GroupIso.Deg2.W3Eval.ofTuple_pt
  GroupIso.Deg2.W3Eval.srcT_pt GroupIso.Deg2.W3Eval.evTup_pt GroupIso.Deg2.W3Eval.evCall_polyTime

-- `Deg2/Ctrl/Local.lean`: step R4 for calls with at most two active factors per summand.
#assert_proved GroupIso.Deg2.W3Eval.activeLe2_resCall GroupIso.Deg2.W3Eval.termAlg_post_act
  GroupIso.Deg2.W3Eval.coreE GroupIso.Deg2.W3Eval.coreE_spec

-- `Deg2/Ctrl/Defs.lean`: monotonicity of validity in the number of positions.
#assert_proved GroupIso.Deg2.W3Eval.valid_mono
end GroupIso.Verification
