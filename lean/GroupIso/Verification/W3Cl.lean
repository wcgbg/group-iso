import GroupIso.Deg2.Cl.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 3 of step P5, key `Cl`:

* the merge of the classical solver, `GroupIso.Deg2.Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`), proved in `Deg2/Cl2/Merge*.lean` (namespace `GroupIso.Deg2.W3Cl`); with it, the
  setup step `Cl.cl_merge` is proved;
* Steps C3–C4, `Cl.cl_projected` (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`), reduced in
  `Deg2/Cl2/ProjMat.lean` to its matrix part `W3Cl.cl_projected_mat` (the transporter inside
  `D`; see `Deg2/W5Cl/Glue.lean`) and the lift to `H`, `W3Cl.cl_lift`, proved in
  `Deg2/Cl2/Lift*.lean` from `Cited.sims71_membership` and `Cited.sims71_pointwiseStabilizer`.
-/

namespace GroupIso.Verification

-- `Cl2/MergeAlg`: the algorithm `mgAlg` on lists and the fields of its result.
#assert_proved GroupIso.Deg2.W3Cl.ksOf GroupIso.Deg2.W3Cl.remB GroupIso.Deg2.W3Cl.keepOf
  GroupIso.Deg2.W3Cl.posOf GroupIso.Deg2.W3Cl.entOf GroupIso.Deg2.W3Cl.relabT
  GroupIso.Deg2.W3Cl.asOf GroupIso.Deg2.W3Cl.aisOf GroupIso.Deg2.W3Cl.chgMat
  GroupIso.Deg2.W3Cl.keepL GroupIso.Deg2.W3Cl.mergeQT GroupIso.Deg2.W3Cl.relabF
  GroupIso.Deg2.W3Cl.chg GroupIso.Deg2.W3Cl.tv GroupIso.Deg2.W3Cl.mgQ GroupIso.Deg2.W3Cl.mgAlg
  GroupIso.Deg2.W3Cl.mgQ_tuple GroupIso.Deg2.W3Cl.mgQ_eq GroupIso.Deg2.W3Cl.mg_shape
  GroupIso.Deg2.W3Cl.mg_reps GroupIso.Deg2.W3Cl.mg_P GroupIso.Deg2.W3Cl.mg_N GroupIso.Deg2.W3Cl.mg_c
  GroupIso.Deg2.W3Cl.mg_x GroupIso.Deg2.W3Cl.mg_y

-- `Cl2/MergePolyTime`: the polynomial-time certificate.
#assert_proved GroupIso.Deg2.W3Cl.ksOf_polyTime' GroupIso.Deg2.W3Cl.remB_polyTime'
  GroupIso.Deg2.W3Cl.keepOf_polyTime' GroupIso.Deg2.W3Cl.posOf_polyTime'
  GroupIso.Deg2.W3Cl.entOf_polyTime' GroupIso.Deg2.W3Cl.relabT_polyTime
  GroupIso.Deg2.W3Cl.asOf_polyTime GroupIso.Deg2.W3Cl.aisOf_polyTime
  GroupIso.Deg2.W3Cl.relabT_polyTime' GroupIso.Deg2.W3Cl.chgMat_polyTime'
  GroupIso.Deg2.W3Cl.keepL_polyTime' GroupIso.Deg2.W3Cl.mergeQT_polyTime
  GroupIso.Deg2.W3Cl.qtmt_symm_polyTime GroupIso.Deg2.W3Cl.mgAlg_polyTime

-- `Cl2/MergeTensor`: relabelling the factors of a tensor module; twists over `F_p`.
#assert_proved GroupIso.Deg2.W3Cl.kron_heq GroupIso.Deg2.W3Cl.blockSum_heq
  GroupIso.Deg2.W3Cl.comp_relabel GroupIso.Deg2.W3Cl.shape_relabel GroupIso.Deg2.W3Cl.facOf
  GroupIso.Deg2.W3Cl.factorMat_eq_facOf GroupIso.Deg2.W3Cl.facOf_heq GroupIso.Deg2.W3Cl.facOf_zmod
  GroupIso.Deg2.W3Cl.zt GroupIso.Deg2.W3Cl.shape_zt GroupIso.Deg2.W3Cl.ztT
  GroupIso.Deg2.W3Cl.map_zt_toT GroupIso.Deg2.W3Cl.compEntry_zt GroupIso.Deg2.W3Cl.capDim_zt
  GroupIso.Deg2.W3Cl.tensorMatP_zt GroupIso.Deg2.W3Cl.decMat_heq
  GroupIso.Deg2.W3Cl.decMat_tensorMatP'

-- `Cl2/MergeIdx`: index bookkeeping and the facts about correct merge data.
#assert_proved GroupIso.Deg2.W3Cl.mem_keepOf GroupIso.Deg2.W3Cl.keepOf_nodup
  GroupIso.Deg2.W3Cl.keepOf_split GroupIso.Deg2.W3Cl.posOf_lt GroupIso.Deg2.W3Cl.getElem_posOf
  GroupIso.Deg2.W3Cl.keepOf_getElem_mem GroupIso.Deg2.W3Cl.posOf_getElem
  GroupIso.Deg2.W3Cl.keepL_getD GroupIso.Deg2.W3Cl.keepL_getD_of_le GroupIso.Deg2.W3Cl.length_keepL
  GroupIso.Deg2.W3Cl.remB_iff GroupIso.Deg2.W3Cl.entOf_spec GroupIso.Deg2.W3Cl.dualPair_of_mem
  GroupIso.Deg2.W3Cl.remB_partner GroupIso.Deg2.W3Cl.lt_of_remB GroupIso.Deg2.W3Cl.partner_lt
  GroupIso.Deg2.W3Cl.dim_partner

-- `Cl2/MergeRep`: representations: uniqueness, the intertwining on all of `H`, `newRep`.
#assert_proved GroupIso.Deg2.W3Cl.hom_eq_of_gens GroupIso.Deg2.W3Cl.repOK_unique
  GroupIso.Deg2.W3Cl.getD_map_lt GroupIso.Deg2.W3Cl.hom_eq_of_gensJ GroupIso.Deg2.W3Cl.heq_of_idx
  GroupIso.Deg2.W3Cl.reindex_heq GroupIso.Deg2.W3Cl.reindex_decMat GroupIso.Deg2.W3Cl.invT_heq
  GroupIso.Deg2.W3Cl.ite_invT_heq GroupIso.Deg2.W3Cl.conj_heq GroupIso.Deg2.W3Cl.heq_mulVec
  GroupIso.Deg2.W3Cl.repOK_apply GroupIso.Deg2.W3Cl.rel_all GroupIso.Deg2.W3Cl.dimNew
  GroupIso.Deg2.W3Cl.dimNew_of_le GroupIso.Deg2.W3Cl.dimsNew_length GroupIso.Deg2.W3Cl.newRep
  GroupIso.Deg2.W3Cl.newRep_heq GroupIso.Deg2.W3Cl.newRep_repOK

-- `Cl2/MergeMat`: the change of coordinates of `Z` and its intertwining.
#assert_proved GroupIso.Deg2.W3Cl.A0 GroupIso.Deg2.W3Cl.A1 GroupIso.Deg2.W3Cl.MM
  GroupIso.Deg2.W3Cl.asOf_getD_lt GroupIso.Deg2.W3Cl.aisOf_getD_lt GroupIso.Deg2.W3Cl.decMat_nil
  GroupIso.Deg2.W3Cl.entOf_eq GroupIso.Deg2.W3Cl.sq_inv GroupIso.Deg2.W3Cl.rem_inv
  GroupIso.Deg2.W3Cl.A0_kept GroupIso.Deg2.W3Cl.A0_rem GroupIso.Deg2.W3Cl.facOK
  GroupIso.Deg2.W3Cl.A1_isUnit GroupIso.Deg2.W3Cl.shapeMat_congr GroupIso.Deg2.W3Cl.decMat_chg
  GroupIso.Deg2.W3Cl.MMinv GroupIso.Deg2.W3Cl.MM_mul_inv GroupIso.Deg2.W3Cl.inv_mul_MM
  GroupIso.Deg2.W3Cl.BB GroupIso.Deg2.W3Cl.LB GroupIso.Deg2.W3Cl.intertw

-- `Cl2/MergeAct`: the action of the merged instance.
#assert_proved GroupIso.Deg2.W3Cl.relabF_kept GroupIso.Deg2.W3Cl.relabF_rem
  GroupIso.Deg2.W3Cl.decMat_heq_left GroupIso.Deg2.W3Cl.isUnit_rep GroupIso.Deg2.W3Cl.invT_invT
  GroupIso.Deg2.W3Cl.fac_kept GroupIso.Deg2.W3Cl.fac_rem GroupIso.Deg2.W3Cl.newL

-- `Cl2/MergeSpec`: spans, cocycle and transporter of the merged instance.
#assert_proved GroupIso.Deg2.W3Cl.dotP_lt' GroupIso.Deg2.W3Cl.decVec_nil GroupIso.Deg2.W3Cl.D_new
  GroupIso.Deg2.W3Cl.Psi GroupIso.Deg2.W3Cl.Psi_apply GroupIso.Deg2.W3Cl.Psi_injective
  GroupIso.Deg2.W3Cl.decVec_tv GroupIso.Deg2.W3Cl.decVec_getD_map GroupIso.Deg2.W3Cl.span_new
  GroupIso.Deg2.W3Cl.Psp_new GroupIso.Deg2.W3Cl.Nsp_new GroupIso.Deg2.W3Cl.act_new
  GroupIso.Deg2.W3Cl.mem_map_Psi GroupIso.Deg2.W3Cl.chNew GroupIso.Deg2.W3Cl.cocycle_new
  GroupIso.Deg2.W3Cl.trans_new

-- `Cl2/MergeValid`: validity of the merged degree-2 instance.
#assert_proved GroupIso.Deg2.W3Cl.mem_keepL GroupIso.Deg2.W3Cl.dims_sum_le
  GroupIso.Deg2.W3Cl.relabF_lt GroupIso.Deg2.W3Cl.rep_new GroupIso.Deg2.W3Cl.wf_tv
  GroupIso.Deg2.W3Cl.validOver_new

-- `Cl2/MergeCorrect`: validity of the merged classical instance, distinct factors, answers.
#assert_proved GroupIso.Deg2.W3Cl.coordMap_bij_transport GroupIso.Deg2.W3Cl.coordMap_rel_transport
  GroupIso.Deg2.W3Cl.keep_factorOf_getD GroupIso.Deg2.W3Cl.mgAlg_factorOf_nodup
  GroupIso.Deg2.W3Cl.mgAlg_nodup GroupIso.Deg2.W3Cl.mgAlg_valid GroupIso.Deg2.W3Cl.mgAlg_spec
  GroupIso.Deg2.W3Cl.mgAlg_correct

-- The target and its consumer: the setup step of the classical solver.
#assert_proved GroupIso.Deg2.Cl2.merge_rewrite GroupIso.Deg2.Cl2.cl_merge_of_steps
  GroupIso.Deg2.Cl.cl_merge

-- `Cl2/LiftSLP`: concatenation of straight-line programs, in polynomial time.
#assert_proved GroupIso.Deg2.W3Cl.shiftI GroupIso.Deg2.W3Cl.shiftI_zero
  GroupIso.Deg2.W3Cl.shiftI_add GroupIso.Deg2.W3Cl.cat2 GroupIso.Deg2.W3Cl.length_run
  GroupIso.Deg2.W3Cl.run_append GroupIso.Deg2.W3Cl.step_shift GroupIso.Deg2.W3Cl.run_shift
  GroupIso.Deg2.W3Cl.values_cat2 GroupIso.Deg2.W3Cl.eval_cat2 GroupIso.Deg2.W3Cl.wf_shiftI
  GroupIso.Deg2.W3Cl.wf_cat2 GroupIso.Deg2.W3Cl.permSLP_cat2 GroupIso.Deg2.W3Cl.catL
  GroupIso.Deg2.W3Cl.permSLP_catL GroupIso.Deg2.W3Cl.offs GroupIso.Deg2.W3Cl.catN
  GroupIso.Deg2.W3Cl.offs_cons_succ GroupIso.Deg2.W3Cl.catN_cons GroupIso.Deg2.W3Cl.catN_eq
  GroupIso.Deg2.W3Cl.shiftZ GroupIso.Deg2.W3Cl.shiftY GroupIso.Deg2.W3Cl.shiftS
  GroupIso.Deg2.W3Cl.equivSum_shiftI GroupIso.Deg2.W3Cl.encZ GroupIso.Deg2.W3Cl.encY
  GroupIso.Deg2.W3Cl.sumInl' GroupIso.Deg2.W3Cl.sumInr' GroupIso.Deg2.W3Cl.getLeft?'
  GroupIso.Deg2.W3Cl.getRight?' GroupIso.Deg2.W3Cl.shiftZ_polyTime
  GroupIso.Deg2.W3Cl.shiftZ_polyTime' GroupIso.Deg2.W3Cl.shiftY_polyTime
  GroupIso.Deg2.W3Cl.shiftY_polyTime' GroupIso.Deg2.W3Cl.shiftI_polyTime
  GroupIso.Deg2.W3Cl.shiftI_polyTime' GroupIso.Deg2.W3Cl.instrs_polyTime'
  GroupIso.Deg2.W3Cl.outs_polyTime' GroupIso.Deg2.W3Cl.offs_polyTime
  GroupIso.Deg2.W3Cl.offs_polyTime' GroupIso.Deg2.W3Cl.catN_polyTime

-- `Cl2/ProjDefs`: the answer of Steps C3–C4 in the group `D`.
#assert_proved GroupIso.Deg2.W3Cl.MatOut GroupIso.Deg2.W3Cl.encMatOut GroupIso.Deg2.W3Cl.TupRep
  GroupIso.Deg2.W3Cl.MatOutSpec GroupIso.Deg2.W3Cl.transD GroupIso.Deg2.W3Cl.ProjMatSpec
  GroupIso.Deg2.W3Cl.transE_eq

-- `Cl2/LiftVecs`: block-diagonal matrices of tuples and `D` acting on vectors.
#assert_proved GroupIso.Deg2.W3Cl.mat_subsingleton GroupIso.Deg2.W3Cl.ambMat GroupIso.Deg2.W3Cl.bdA
  GroupIso.Deg2.W3Cl.bdA_eq_one_iff GroupIso.Deg2.W3Cl.bdA_injective GroupIso.Deg2.W3Cl.bdHom_eq_bdA
  GroupIso.Deg2.W3Cl.invsOfL GroupIso.Deg2.W3Cl.invsOf GroupIso.Deg2.W3Cl.bdT
  GroupIso.Deg2.W3Cl.decMat_bdT GroupIso.Deg2.W3Cl.vecHomV GroupIso.Deg2.W3Cl.vecHomV_injective
  GroupIso.Deg2.W3Cl.vecHomV_apply GroupIso.Deg2.W3Cl.vecPermK_rep GroupIso.Deg2.W3Cl.vA
  GroupIso.Deg2.W3Cl.vA_injective GroupIso.Deg2.W3Cl.vecPermK_bdT

-- `Cl2/LiftGrp`: the vector group and `κ` onto `D`.
#assert_proved GroupIso.Deg2.W3Cl.gensV GroupIso.Deg2.W3Cl.grpV GroupIso.Deg2.W3Cl.permRep_decPerm''
  GroupIso.Deg2.W3Cl.gensHJ GroupIso.Deg2.W3Cl.gensHJ_map GroupIso.Deg2.W3Cl.eval_gensHJ
  GroupIso.Deg2.W3Cl.psiV GroupIso.Deg2.W3Cl.gensV_rep GroupIso.Deg2.W3Cl.grpV_valid
  GroupIso.Deg2.W3Cl.gensHJ_map_psiV GroupIso.Deg2.W3Cl.kap_surj GroupIso.Deg2.W3Cl.psiV_range_le
  GroupIso.Deg2.W3Cl.vA_mem_grpV

-- `Cl2/LiftAlg`: the lift algorithm and the lift of one tuple.
#assert_proved GroupIso.Deg2.W3Cl.liftE GroupIso.Deg2.W3Cl.slpH GroupIso.Deg2.W3Cl.liftOut
  GroupIso.Deg2.W3Cl.liftAlg GroupIso.Deg2.W3Cl.MembOK GroupIso.Deg2.W3Cl.liftE_spec

-- `Cl2/LiftSpec`: correctness of the lift.
#assert_proved GroupIso.Deg2.W3Cl.comap_closure_image GroupIso.Deg2.W3Cl.closure_subtype_image
  GroupIso.Deg2.W3Cl.forall₂_lift GroupIso.Deg2.W3Cl.forall₂_and_mem GroupIso.Deg2.W3Cl.bdHom_ker_eq
  GroupIso.Deg2.W3Cl.slpH_spec GroupIso.Deg2.W3Cl.slpH_catL GroupIso.Deg2.W3Cl.liftAlg_spec

-- `Cl2/LiftPolyTime`: the lift in polynomial time.
#assert_proved GroupIso.Deg2.W3Cl.sumShapeT_polyTime GroupIso.Deg2.W3Cl.invsOfL_polyTime
  GroupIso.Deg2.W3Cl.invsOf_polyTime GroupIso.Deg2.W3Cl.bdT_polyTime
  GroupIso.Deg2.W3Cl.gensV_polyTime GroupIso.Deg2.W3Cl.grpV_polyTime
  GroupIso.Deg2.W3Cl.liftP_polyTime GroupIso.Deg2.W3Cl.liftE_polyTime
  GroupIso.Deg2.W3Cl.slpH_polyTime GroupIso.Deg2.W3Cl.liftAlg_polyTime

-- `Cl2/ProjMat`: the lift from `D` to `H` (`family:derived-filter-construction`).
#assert_proved GroupIso.Deg2.W3Cl.cl_lift
-- The second target: Steps C3–C4 from their matrix part, and the classical solver.
#assert_proved_modulo GroupIso.Deg2.Cl.cl_projected [GroupIso.Deg2.W3Cl.cl_projected_mat]
#assert_proved_modulo GroupIso.Deg2.prop_deg2_classical
  [GroupIso.Classical.family_representation_reduction, GroupIso.Deg2.W3Cl.cl_projected_mat]

end GroupIso.Verification
