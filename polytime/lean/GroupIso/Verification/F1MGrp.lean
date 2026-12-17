import GroupIso.MatrixGroup.Separation
import GroupIso.Verification.Audit

/-! Axiom audit for `lem:joint-separation`.

* `lem_joint_separation_alg` (proved; cited axioms `sims71_membership` and
  `sims71_pointwiseStabilizer`, no CFSG): the constructive clause of `lem:joint-separation` for
  matrix groups with a unary budget (`MatrixGroup/F1MGrp/JointSep*.lean`,
  `MatrixGroup/Separation.lean`). -/

namespace GroupIso.Verification

-- The instance and specification of the construction (`MatrixGroup/F1MGrp/JointSepDefs.lean`).
#assert_proved GroupIso.MatrixGroup.JointSepInst.equivTuple GroupIso.MatrixGroup.JointSepInst.enc
  GroupIso.MatrixGroup.JointSepInst.G GroupIso.MatrixGroup.JointSepInst.A
  GroupIso.MatrixGroup.JointSepInst.B GroupIso.MatrixGroup.JointSepInst.E
  GroupIso.MatrixGroup.JointSepInst.Valid GroupIso.MatrixGroup.JointSepSpec

-- Group theory and the generic operations (`MatrixGroup/F1MGrp/JointSepMath.lean`).
#assert_proved GroupIso.F1MGrp.joint_sep_le_range GroupIso.F1MGrp.exists_gens
  GroupIso.F1MGrp.range_eq_matGroup GroupIso.F1MGrp.MembSpecOK GroupIso.F1MGrp.liftOf
  GroupIso.F1MGrp.permGrp_valid_of_forall₂ GroupIso.F1MGrp.permGrp_G_eq
  GroupIso.F1MGrp.liftOf_spec GroupIso.F1MGrp.sumPermHom_fixes_iff GroupIso.F1MGrp.kerGensOf
  GroupIso.F1MGrp.kerPtsOf GroupIso.F1MGrp.kerOf GroupIso.F1MGrp.kerOf_spec

-- The construction (`MatrixGroup/F1MGrp/JointSepAlg.lean`).
#assert_proved GroupIso.F1MGrp.abGens GroupIso.F1MGrp.eTarget GroupIso.F1MGrp.liftE
  GroupIso.F1MGrp.kerAB GroupIso.F1MGrp.jsAlg GroupIso.F1MGrp.jsTuple_polyTime
  GroupIso.F1MGrp.jsP_polyTime GroupIso.F1MGrp.jsD_polyTime GroupIso.F1MGrp.jsNA_polyTime
  GroupIso.F1MGrp.jsNB_polyTime GroupIso.F1MGrp.jsG_polyTime GroupIso.F1MGrp.jsA_polyTime
  GroupIso.F1MGrp.jsB_polyTime GroupIso.F1MGrp.jsE_polyTime GroupIso.F1MGrp.jsBudget_polyTime
  GroupIso.F1MGrp.nAv_polyTime GroupIso.F1MGrp.nBv_polyTime GroupIso.F1MGrp.nGv_polyTime
  GroupIso.F1MGrp.abGens_polyTime GroupIso.F1MGrp.eTarget_polyTime
  GroupIso.F1MGrp.liftE_polyTime GroupIso.F1MGrp.kerAB_polyTime GroupIso.F1MGrp.jsAlg_polyTime
  GroupIso.F1MGrp.exists_forall₂_of_forall GroupIso.F1MGrp.matOK_idMatL'
  GroupIso.F1MGrp.isLift_idMatL' GroupIso.F1MGrp.thetaAB GroupIso.F1MGrp.abGens_rep
  GroupIso.F1MGrp.js_lift GroupIso.F1MGrp.js_ker

-- The targets of `lem:joint-separation` (`MatrixGroup/Separation.lean`).
#assert_proved GroupIso.MatrixGroup.jsAlg_spec GroupIso.MatrixGroup.lem_joint_separation_alg
#assert_axioms GroupIso.MatrixGroup.lem_joint_separation_alg
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.sims71_membership,
    GroupIso.Cited.sims71_pointwiseStabilizer]

end GroupIso.Verification
