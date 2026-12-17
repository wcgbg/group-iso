import GroupIso.Deg2.R4.JointAlg
import GroupIso.Deg2.R4b.Reduce
import GroupIso.Deg2.R4.Deg2Large
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, step R4 of `rewrite:common-algorithm`: `R4.joint_gens` (step R4(a), `rewrite:step-local`; `transport:joint-core`, with the constructive part of `lem:joint-separation`) and `R4.classical_reduce` (Steps L2–L3 of `quadratic:completion`, with the proof of `transport:quadratic-terminal`).

Proved: the lifts of block-diagonal matrices (`Deg2/R4/LiftVec.lean`), the generators of the
preimage of the classical core (`Deg2/R4/CoreGens.lean`), the recomputation of the classical
product from the components of the image on the active factors when `c ≤ C_*` or `C_* ≥ C₂`
(`Deg2/R4/Sel*.lean`, `Deg2/R4/StableClassical.lean`), and the return from the classical
instance (`Deg2/R4b/ReduceBack.lean`). `R4.joint_gens` was proved modulo `W3R4.classical_gens_gap`
(the case `c > C_*` with `C_* < C₂`, outside the regime of the paper) and the two sub-steps of
`app:matrix-layer` it uses; `R4.classical_reduce` modulo `W3R4.classical_instance` (Step L2: the
classical instance with lifts of its generators). `W3R4.thm_deg2_alg_large`, the statement of
`Alg.thm_deg2_alg` with `C_* = max(C₁, C₂)`, does not use `classical_gens_gap`. Since wave 8,
`W3R4.classical_gens`, `W3R4.joint_gens_main`, `R4.joint_gens` and `R4.joint_core` are stated for
every `C_* ≥ C₂` (the regime of the paper) and `classical_gens_gap` is deleted
(`Verification/W8Gap.lean`); the checks below no longer list it. -/

namespace GroupIso.Verification

-- `LiftVec`: block-diagonal matrices and their lifts to the group of a call.
#assert_proved GroupIso.Deg2.W3R4.kron_one_right_inj GroupIso.Deg2.W3R4.blockSum_inj
  GroupIso.Deg2.W3R4.shapeMat_sumShape_inj GroupIso.Deg2.W3R4.bdMat GroupIso.Deg2.W3R4.bdMat_inj
  GroupIso.Deg2.W3R4.bdHom_apply GroupIso.Deg2.W3R4.vecPerm GroupIso.Deg2.W3R4.vecGens
  GroupIso.Deg2.W3R4.vecGrp GroupIso.Deg2.W3R4.liftMat GroupIso.Deg2.W3R4.betaOf_slp
  GroupIso.Deg2.W3R4.vecHom GroupIso.Deg2.W3R4.vecPerm_rep GroupIso.Deg2.W3R4.vecGens_rep
  GroupIso.Deg2.W3R4.vecGrp_valid GroupIso.Deg2.W3R4.hGens GroupIso.Deg2.W3R4.hGens_val
  GroupIso.Deg2.W3R4.hGens_rep GroupIso.Deg2.W3R4.vecGens_map GroupIso.Deg2.W3R4.vecGrp_G
  GroupIso.Deg2.W3R4.liftMat_spec GroupIso.Deg2.W3R4.vecPerm_polyTime
  GroupIso.Deg2.W3R4.vecGens_polyTime GroupIso.Deg2.W3R4.liftMat_polyTime

-- `CoreGens`: step R4(a) from the classical product `D`.
#assert_proved GroupIso.Deg2.W3R4.actFam GroupIso.Deg2.W3R4.ClassWit
  GroupIso.Deg2.W3R4.exists_classWit GroupIso.Deg2.W3R4.ClassGens GroupIso.Deg2.W3R4.jgOf
  GroupIso.Deg2.W3R4.jgOf_polyTime GroupIso.Deg2.W3R4.forall₂_lift
  GroupIso.Deg2.W3R4.forall₂_and_mem_right GroupIso.Deg2.W3R4.genGroup_append
  GroupIso.Deg2.W3R4.fullKer GroupIso.Deg2.W3R4.actImage_apply_val
  GroupIso.Deg2.W3R4.auxImage_apply_val GroupIso.Deg2.W3R4.d_eq_zero_of_ge
  GroupIso.Deg2.W3R4.images_congr GroupIso.Deg2.W3R4.actFam_eq GroupIso.Deg2.W3R4.mem_fullKer_iff
  GroupIso.Deg2.W3R4.range_le_map_ker GroupIso.Deg2.W3R4.index_preimage_le
  GroupIso.Deg2.W3R4.aux_index_bound GroupIso.Deg2.W3R4.liftMat_call
  GroupIso.Deg2.W3R4.kerGens_call GroupIso.Deg2.W3R4.jgOf_genGroup GroupIso.Deg2.W3R4.jgOf_spec

-- `CallBudget`: the budget of a call.
#assert_proved GroupIso.Deg2.R4.cbudOf GroupIso.Deg2.R4.cbudOf_polyTime

-- `SelGroup`: the large components generate the classical core.
#assert_proved GroupIso.Deg2.W3R4.factorQ_normal GroupIso.Deg2.W3R4.iSup_selected_eq

-- `SelJoint`: the joint matrix image of the active factors.
#assert_proved GroupIso.Deg2.W3R4.ActTgtP GroupIso.Deg2.W3R4.actP
  GroupIso.Deg2.W3R4.actImage_eq_actP GroupIso.Deg2.W3R4.vA GroupIso.Deg2.W3R4.jpA
  GroupIso.Deg2.W3R4.actInst GroupIso.Deg2.W3R4.HA GroupIso.Deg2.W3R4.vA_eq
  GroupIso.Deg2.W3R4.embA GroupIso.Deg2.W3R4.off_add_le_vA GroupIso.Deg2.W3R4.embA_injective
  GroupIso.Deg2.W3R4.JRel GroupIso.Deg2.W3R4.actP_val GroupIso.Deg2.W3R4.actP_one
  GroupIso.Deg2.W3R4.jrel_one GroupIso.Deg2.W3R4.jrel_mul GroupIso.Deg2.W3R4.jrel_uniq_x
  GroupIso.Deg2.W3R4.jrel_uniq_g GroupIso.Deg2.W3R4.embA_gen GroupIso.Deg2.W3R4.genA_mem
  GroupIso.Deg2.W3R4.genA_cases GroupIso.Deg2.W3R4.gen_act GroupIso.Deg2.W3R4.jrel_exists_x
  GroupIso.Deg2.W3R4.jrel_exists_g_aux GroupIso.Deg2.W3R4.jrel_exists_g
  GroupIso.Deg2.W3R4.exists_theta GroupIso.Deg2.W3R4.vOf_le_sum GroupIso.Deg2.W3R4.actInst_valid

-- `SelOut`: block-diagonal matrices on all factor modules from joint matrices.
#assert_proved GroupIso.Deg2.W3R4.subBlk GroupIso.Deg2.W3R4.idBlk GroupIso.Deg2.W3R4.bdMats
  GroupIso.Deg2.W3R4.toBd GroupIso.Deg2.W3R4.actFamP GroupIso.Deg2.W3R4.decMat_subBlk
  GroupIso.Deg2.W3R4.decMat_subBlk_eq GroupIso.Deg2.W3R4.decMat_idBlk GroupIso.Deg2.W3R4.matOfZ
  GroupIso.Deg2.W3R4.decMat_matOfZ GroupIso.Deg2.W3R4.compEntry_nondual
  GroupIso.Deg2.W3R4.shapeFold_nondual GroupIso.Deg2.W3R4.tensorMatP_sumShapeT
  GroupIso.Deg2.W3R4.decMat_toBd GroupIso.Deg2.W3R4.decMat_toBd_of_jrel
  GroupIso.Deg2.W3R4.subBlk_polyTime GroupIso.Deg2.W3R4.idBlk_polyTime
  GroupIso.Deg2.W3R4.subBlk_polyTime' GroupIso.Deg2.W3R4.idBlk_polyTime'
  GroupIso.Deg2.W3R4.bdMats_polyTime GroupIso.Deg2.W3R4.toBd_polyTime

-- `SelAlg`: the recomputed classical product.
#assert_proved GroupIso.Deg2.W3R4.thrOf GroupIso.Deg2.W3R4.selTest GroupIso.Deg2.W3R4.selGens
  GroupIso.Deg2.W3R4.selAlg GroupIso.Deg2.W3R4.actInst_polyTime
  GroupIso.Deg2.W3R4.selTest_polyTime GroupIso.Deg2.W3R4.selGens_polyTime
  GroupIso.Deg2.W3R4.selAlg_polyTime GroupIso.Deg2.W3R4.actFam_eq_actFamP
  GroupIso.Deg2.W3R4.layerSpec_actInst GroupIso.Deg2.W3R4.selAlg_spec_wit
  GroupIso.Deg2.W3R4.selAlg_spec

-- `StableClassical`, `SelLarge`: the universal index bound for a large threshold constant.
#assert_proved GroupIso.Deg2.W3R4.isClassical_SL_stable GroupIso.Deg2.W3R4.isClassical_Sp_stable
  GroupIso.Deg2.W3R4.isClassical_Omega_stable GroupIso.Deg2.W3R4.isClassical_SU_stable
  GroupIso.Deg2.W3R4.isClassical_stable GroupIso.Deg2.W3R4.index_univ
  GroupIso.Deg2.W3R4.selAlg_spec_large

-- `ReduceBack`: the lifting part of Step L3.
#assert_proved GroupIso.Deg2.W3R4.fullImage GroupIso.Deg2.W3R4.InstOK GroupIso.Deg2.W3R4.liftEl
  GroupIso.Deg2.W3R4.backOf GroupIso.Deg2.W3R4.stabOf GroupIso.Deg2.W3R4.back_abstract
  GroupIso.Deg2.W3R4.fullImage_ker GroupIso.Deg2.W3R4.exists_list_of_lt
  GroupIso.Deg2.W3R4.liftEl_spec GroupIso.Deg2.W3R4.trans_mul_ker GroupIso.Deg2.W3R4.tr_mul_ker
  GroupIso.Deg2.W3R4.tr_coset' GroupIso.Deg2.W3R4.post_of_spec GroupIso.Deg2.W3R4.post_backOf
  GroupIso.Deg2.W3R4.cqtmt_polyTime GroupIso.Deg2.W3R4.liftEl_polyTime
  GroupIso.Deg2.W3R4.backOf_polyTime

-- The targets, modulo the algorithmic sub-steps (for `joint_gens`, the two sub-steps of
-- `app:matrix-layer`, which are leaves of `thm:large-component` as well).
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_gens 
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.W3R4.joint_gens_main 
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.R4.joint_gens 
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_reduce_main
  [GroupIso.Deg2.W3R4.classical_instance]
#assert_proved_modulo GroupIso.Deg2.R4.classical_reduce [GroupIso.Deg2.W3R4.classical_instance]
#assert_proved_modulo GroupIso.Deg2.R4.joint_core 
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]

-- For a large threshold constant `C_*` (the regime of the paper), without `classical_gens_gap`.
#assert_proved_modulo GroupIso.Deg2.W3R4.classical_gens_large
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.W3R4.joint_gens_large
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.W3R4.joint_core_large
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient]
#assert_proved_modulo GroupIso.Deg2.W3R4.quadratic_terminal_large
  [GroupIso.MatrixGroup.app_matrix_layer_components, GroupIso.MatrixGroup.app_matrix_layer_quotient,
    GroupIso.Deg2.R4.classical_reduce, GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.Deg2.W3R4.thm_deg2_alg_large
  [GroupIso.Deg2.Alg.step_prepare, GroupIso.MatrixGroup.app_matrix_layer_components,
    GroupIso.MatrixGroup.app_matrix_layer_quotient, GroupIso.Deg2.R4.classical_reduce,
    GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.Deg2.R4.core_reduce [GroupIso.Deg2.W3R4.classical_instance]

end GroupIso.Verification
