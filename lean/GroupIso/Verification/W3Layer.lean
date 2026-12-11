import GroupIso.MatrixGroup.Alg.LayerMain
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, `app:matrix-layer` (`app:matrix-components`): the components
of a matrix group (`app_matrix_layer_components`, `app:matrix-layer`) and the centre and simple
central quotient of a quasisimple component (`app_matrix_layer_quotient`, `app:matrix-layer`),
in `MatrixGroup/Alg/Layer*.lean`. Both are proved, from the cited `Cited.kl90_compositionSeries`,
`Cited.kl90_centralizer` (both depend on the classification of finite simple groups),
`Cited.sims71_normalClosure` and `Cited.sims71_transporter`; hence so is `app_matrix_layer`. -/

namespace GroupIso.Verification

-- `Alg/LayerGroup`: the group theory of the components (subnormality, the component lemma,
-- one composition step, the series).
#assert_proved GroupIso.MatrixGroup.W3Layer.normalIn_iff_le_normalizer
  GroupIso.MatrixGroup.W3Layer.normalIn_sup_left GroupIso.MatrixGroup.W3Layer.normalIn_sup_right
  GroupIso.MatrixGroup.W3Layer.normalIn_self GroupIso.MatrixGroup.W3Layer.normalIn_inf
  GroupIso.MatrixGroup.W3Layer.normalIn_mono GroupIso.MatrixGroup.W3Layer.normalIn_comm
  GroupIso.MatrixGroup.W3Layer.comm_le_self GroupIso.MatrixGroup.W3Layer.commutator_eq_bot_of_comm
  GroupIso.MatrixGroup.W3Layer.comm_closure_le GroupIso.MatrixGroup.W3Layer.commutator_sup_central
  GroupIso.MatrixGroup.W3Layer.closure_singleton_comm GroupIso.MatrixGroup.W3Layer.SubnIn
  GroupIso.MatrixGroup.W3Layer.SubnIn.refl GroupIso.MatrixGroup.W3Layer.SubnIn.tail
  GroupIso.MatrixGroup.W3Layer.SubnIn.head GroupIso.MatrixGroup.W3Layer.SubnIn.trans
  GroupIso.MatrixGroup.W3Layer.SubnIn.le GroupIso.MatrixGroup.W3Layer.SubnIn.inf_right
  GroupIso.MatrixGroup.W3Layer.SubnIn.of_le GroupIso.MatrixGroup.W3Layer.SubnIn.sup_central
  GroupIso.MatrixGroup.W3Layer.SubnIn.isSubnormal GroupIso.MatrixGroup.W3Layer.subnIn_of_isSubnormal
  GroupIso.MatrixGroup.W3Layer.subnIn_iff_isSubnormal
  GroupIso.MatrixGroup.W3Layer.isQuasisimple_of_ambient
  GroupIso.MatrixGroup.W3Layer.quasisimple_eq_or_commutator_eq_bot
  GroupIso.MatrixGroup.W3Layer.le_or_commutator_eq_bot GroupIso.MatrixGroup.W3Layer.MaxNormal
  GroupIso.MatrixGroup.W3Layer.cent GroupIso.MatrixGroup.W3Layer.mem_cent
  GroupIso.MatrixGroup.W3Layer.cent_le GroupIso.MatrixGroup.W3Layer.normalIn_cent
  GroupIso.MatrixGroup.W3Layer.cent_inf_comm GroupIso.MatrixGroup.W3Layer.normalIn_cent_inf
  GroupIso.MatrixGroup.W3Layer.step_eq_or_eq GroupIso.MatrixGroup.W3Layer.step_subn_eq_or_eq
  GroupIso.MatrixGroup.W3Layer.step_quasisimple GroupIso.MatrixGroup.W3Layer.step_eq_bot_of_le
  GroupIso.MatrixGroup.W3Layer.step_eq_of_comp GroupIso.MatrixGroup.W3Layer.IsCompSeries
  GroupIso.MatrixGroup.W3Layer.compD GroupIso.MatrixGroup.W3Layer.IsCompSeries.subn
  GroupIso.MatrixGroup.W3Layer.IsCompSeries.anti GroupIso.MatrixGroup.W3Layer.series_comp
  GroupIso.MatrixGroup.W3Layer.series_complete GroupIso.MatrixGroup.W3Layer.series_ne

-- `Alg/LayerOps`: composition series, centralisers of normal subgroups and derived subgroups
-- on listed matrices, with the transfer of the cited specifications to `GL(F_p^d)`.
#assert_proved GroupIso.MatrixGroup.W3Layer.Ctx GroupIso.MatrixGroup.W3Layer.deg
  GroupIso.MatrixGroup.W3Layer.toP GroupIso.MatrixGroup.W3Layer.ev GroupIso.MatrixGroup.W3Layer.qg
  GroupIso.MatrixGroup.W3Layer.pg GroupIso.MatrixGroup.W3Layer.serM
  GroupIso.MatrixGroup.W3Layer.cenM GroupIso.MatrixGroup.W3Layer.commRels
  GroupIso.MatrixGroup.W3Layer.derM GroupIso.MatrixGroup.W3Layer.CompSpecA
  GroupIso.MatrixGroup.W3Layer.CenSpecA GroupIso.MatrixGroup.W3Layer.NCSpecA
  GroupIso.MatrixGroup.W3Layer.normalIn_map_iff GroupIso.MatrixGroup.W3Layer.maxNormal_of_map
  GroupIso.MatrixGroup.W3Layer.ev_spec GroupIso.MatrixGroup.W3Layer.ev_liftsOK
  GroupIso.MatrixGroup.W3Layer.matGroup_ev GroupIso.MatrixGroup.W3Layer.decPerm_map_of_forall₂
  GroupIso.MatrixGroup.W3Layer.toP_rep GroupIso.MatrixGroup.W3Layer.toP_permsOK
  GroupIso.MatrixGroup.W3Layer.toP_dec GroupIso.MatrixGroup.W3Layer.genGroup_toP
  GroupIso.MatrixGroup.W3Layer.genGroup_nil GroupIso.MatrixGroup.W3Layer.qg_G
  GroupIso.MatrixGroup.W3Layer.qg_K GroupIso.MatrixGroup.W3Layer.qg_valid
  GroupIso.MatrixGroup.W3Layer.qg_pre_evalS GroupIso.MatrixGroup.W3Layer.qg_preL
  GroupIso.MatrixGroup.W3Layer.serM_spec GroupIso.MatrixGroup.W3Layer.cenM_spec
  GroupIso.MatrixGroup.W3Layer.derM_spec

-- `Alg/LayerComp`: the components algorithm and its correctness.
#assert_proved GroupIso.MatrixGroup.W3Layer.nontriv GroupIso.MatrixGroup.W3Layer.stepD
  GroupIso.MatrixGroup.W3Layer.compAlg GroupIso.MatrixGroup.W3Layer.permRep_range
  GroupIso.MatrixGroup.W3Layer.permRep_list_unique GroupIso.MatrixGroup.W3Layer.nontriv_iff
  GroupIso.MatrixGroup.W3Layer.liftsOK_gens GroupIso.MatrixGroup.W3Layer.liftsOK_getD
  GroupIso.MatrixGroup.W3Layer.stepD_spec GroupIso.MatrixGroup.W3Layer.compAlg_spec

-- `Alg/LayerQuot`: the centre and the action on the orbits of the centre, and its correctness.
#assert_proved GroupIso.MatrixGroup.W3Layer.orbRep GroupIso.MatrixGroup.W3Layer.repTable
  GroupIso.MatrixGroup.W3Layer.actRep GroupIso.MatrixGroup.W3Layer.quotAlg
  GroupIso.MatrixGroup.W3Layer.TransSpecA GroupIso.MatrixGroup.W3Layer.SameOrb
  GroupIso.MatrixGroup.W3Layer.mem_filt_iff GroupIso.MatrixGroup.W3Layer.sameOrb_refl
  GroupIso.MatrixGroup.W3Layer.sameOrb_symm GroupIso.MatrixGroup.W3Layer.sameOrb_trans
  GroupIso.MatrixGroup.W3Layer.orbRep_spec GroupIso.MatrixGroup.W3Layer.orbRep_eq
  GroupIso.MatrixGroup.W3Layer.repF GroupIso.MatrixGroup.W3Layer.repF_val
  GroupIso.MatrixGroup.W3Layer.repF_same GroupIso.MatrixGroup.W3Layer.repF_eq
  GroupIso.MatrixGroup.W3Layer.repF_idem GroupIso.MatrixGroup.W3Layer.repTable_getD
  GroupIso.MatrixGroup.W3Layer.actF GroupIso.MatrixGroup.W3Layer.R_idem
  GroupIso.MatrixGroup.W3Layer.R_act GroupIso.MatrixGroup.W3Layer.actF_mul
  GroupIso.MatrixGroup.W3Layer.actF_one GroupIso.MatrixGroup.W3Layer.actHom
  GroupIso.MatrixGroup.W3Layer.actHom_apply GroupIso.MatrixGroup.W3Layer.actHom_center
  GroupIso.MatrixGroup.W3Layer.actHom_ker_orb GroupIso.MatrixGroup.W3Layer.cen_perms
  GroupIso.MatrixGroup.W3Layer.cent_self_eq GroupIso.MatrixGroup.W3Layer.quotAlg_spec

-- `Alg/LayerPoly`: polynomial time.
#assert_proved GroupIso.MatrixGroup.W3Layer.encCtx GroupIso.MatrixGroup.W3Layer.encMs
  GroupIso.MatrixGroup.W3Layer.ctxP_polyTime' GroupIso.MatrixGroup.W3Layer.ctxD_polyTime'
  GroupIso.MatrixGroup.W3Layer.ctxB_polyTime' GroupIso.MatrixGroup.W3Layer.deg_polyTime'
  GroupIso.MatrixGroup.W3Layer.toP_polyTime' GroupIso.MatrixGroup.W3Layer.ev_polyTime'
  GroupIso.MatrixGroup.W3Layer.qg_polyTime' GroupIso.MatrixGroup.W3Layer.pg_polyTime'
  GroupIso.MatrixGroup.W3Layer.serM_polyTime' GroupIso.MatrixGroup.W3Layer.cenM_polyTime'
  GroupIso.MatrixGroup.W3Layer.commRels_polyTime' GroupIso.MatrixGroup.W3Layer.derM_polyTime'
  GroupIso.MatrixGroup.W3Layer.nontriv_polyTime' GroupIso.MatrixGroup.W3Layer.encStep
  GroupIso.MatrixGroup.W3Layer.stepD_polyTime GroupIso.MatrixGroup.W3Layer.ctxOf_polyTime
  GroupIso.MatrixGroup.W3Layer.gens_polyTime GroupIso.MatrixGroup.W3Layer.compAlg_polyTime
  GroupIso.MatrixGroup.W3Layer.actRep_polyTime GroupIso.MatrixGroup.W3Layer.repTable_polyTime
  GroupIso.MatrixGroup.W3Layer.zGrp GroupIso.MatrixGroup.W3Layer.quotAlg_eq
  GroupIso.MatrixGroup.W3Layer.zGrp_polyTime GroupIso.MatrixGroup.W3Layer.quotAlg_polyTime

-- `Alg/LayerMain`: the two steps and `app:matrix-layer`.
#assert_proved GroupIso.MatrixGroup.app_matrix_layer_components
  GroupIso.MatrixGroup.app_matrix_layer_quotient GroupIso.MatrixGroup.app_matrix_layer
#assert_axioms GroupIso.MatrixGroup.app_matrix_layer
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.kl90_centralizer,
    GroupIso.Cited.kl90_compositionSeries, GroupIso.Cited.sims71_normalClosure,
    GroupIso.Cited.sims71_transporter]

end GroupIso.Verification
