import GroupIso.Deg2.R4b.Reduce
import GroupIso.Deg2.Alg.Main
import GroupIso.Deg2.Ctrl.LocalLarge
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4 of step P5, key R4: Step L2 of `quadratic:completion` (with the proof of `transport:quadratic-terminal`) and the
threshold constant of `thm:deg2`.

* `Alg.thm_deg2_alg` (`thm:deg2`, proof of `thm:deg2`) now uses the threshold constant
  `C_* = max(C₁, C₂)` and `W3R4.quadratic_terminal_large`, so it no longer uses
  `W3R4.classical_gens_gap` (the case `C_* < c` with `C_*` small, outside the regime of the paper,
  `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`).
* `W3R4.classical_instance` (Step L2) is proved from the algorithmic sub-step
  `W3R4.classical_instance_mats` (the instance, the block-diagonal matrices of the images of its
  generators and the coordinate change `T : Z → Z_I`): the lifts of the generators and their
  translations (`instOf`), the promises of `def:QTMT` for the instance and the correspondence of
  the transporters (`transport:quadratic-terminal`) are proved (`Deg2/R4b/InstLin.lean`,
  `Deg2/R4b/ReduceBack.lean`).
* `W4R4.local_eval_large`: `W3Eval.local_eval` for every large `C_*`, without
  `classical_gens_gap`. It is the local step used by `transport_degree_two_evaluation`. -/

namespace GroupIso.Verification

-- `InstLin`: the transporter correspondence from a coordinate change.
#assert_proved GroupIso.W4R4.ClassicalPre GroupIso.W4R4.valid_of_pre GroupIso.W4R4.gOf
  GroupIso.W4R4.gOf_spec GroupIso.W4R4.inter_all GroupIso.W4R4.map_invariant
  GroupIso.W4R4.ch_congr GroupIso.W4R4.chI GroupIso.W4R4.cocycleOK_I GroupIso.W4R4.mem_trans_iff
  GroupIso.W4R4.trans_iff

-- `ReduceBack`: Step L2 from the coordinate change.
#assert_proved GroupIso.Deg2.W3R4.InstData GroupIso.Deg2.W3R4.mem_tr_iff
  GroupIso.Deg2.W3R4.L_congr GroupIso.Deg2.W3R4.instData_promises
  GroupIso.Deg2.W3R4.instOK_of_data

-- `ReduceBack`: the lifts and translations of Step L2.
#assert_proved GroupIso.Deg2.W3R4.matVecR GroupIso.Deg2.W3R4.decVec_matVecR
  GroupIso.Deg2.W3R4.wf_matVecR GroupIso.Deg2.W3R4.matVecR_polyTime GroupIso.Deg2.W3R4.withC
  GroupIso.Deg2.W3R4.instOf GroupIso.Deg2.W3R4.InstMats GroupIso.Deg2.W3R4.actFam_fullImage
  GroupIso.Deg2.W3R4.fullImage_congr GroupIso.Deg2.W3R4.instData_instOf
  GroupIso.Deg2.W3R4.setCT GroupIso.Deg2.W3R4.withC_eq GroupIso.Deg2.W3R4.withC_polyTime
  GroupIso.Deg2.W3R4.qp_polyTime GroupIso.Deg2.W3R4.qxlen_polyTime
  GroupIso.Deg2.W3R4.instOf_polyTime

-- The targets, modulo the remaining algorithmic sub-step.
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_instance_data
  [GroupIso.Deg2.W3R4.classical_instance_mats]
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_instance
  [GroupIso.Deg2.W3R4.classical_instance_mats]
#assert_proved_modulo GroupIso.Deg2.R4.classical_reduce
  [GroupIso.Deg2.W3R4.classical_instance_mats]
#assert_proved_modulo GroupIso.Deg2.R4.core_reduce [GroupIso.Deg2.W3R4.classical_instance_mats]

-- `thm:deg2` without `classical_gens_gap`.
#assert_proved_modulo GroupIso.Deg2.Alg.thm_deg2_alg
  [GroupIso.Deg2.Alg.step_prepare, GroupIso.Deg2.R4.classical_reduce,
    GroupIso.Deg2.prop_deg2_classical]

-- The local step of `transport:degree-two-evaluation` for a large threshold constant.
#assert_proved_modulo GroupIso.W4R4.local_eval_large
  [GroupIso.Deg2.R4.classical_reduce, GroupIso.Deg2.prop_deg2_classical]

end GroupIso.Verification
