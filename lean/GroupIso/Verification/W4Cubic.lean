import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key `Cubic`: the cubic targets of `cubic:detection`
for the comparison on the semisimple head in the cover (`ThreeTensor/Alg3/CubicTgt*.lean`,
namespace `GroupIso.W4Cubic`, and `ThreeTensor/Alg3/CubicDetect.lean`). The construction, its
polynomial time, the validity of the targets and the detection argument are proved;
`W3Cubic.cubic_detection` is proved modulo the three mathematical sub-steps
`W4Cubic.natural_module_irreducible`, `W4Cubic.cubic_targets_h1` and
`W4Cubic.cubic_targets_detect`. -/

namespace GroupIso.Verification

-- `CubicTgtDefs`
#assert_proved GroupIso.W4Cubic.Slot GroupIso.W4Cubic.Trip GroupIso.W4Cubic.catalog
  GroupIso.W4Cubic.triples GroupIso.W4Cubic.trP GroupIso.W4Cubic.slotMat GroupIso.W4Cubic.tdims
  GroupIso.W4Cubic.trep GroupIso.W4Cubic.treps GroupIso.W4Cubic.invEnt GroupIso.W4Cubic.invRows
  GroupIso.W4Cubic.unflatL GroupIso.W4Cubic.formsJK GroupIso.W4Cubic.formsAt GroupIso.W4Cubic.tforms
  GroupIso.W4Cubic.insEnt GroupIso.W4Cubic.insVec GroupIso.W4Cubic.insAt GroupIso.W4Cubic.insVecs
  GroupIso.W4Cubic.unitsN GroupIso.W4Cubic.bud6 GroupIso.W4Cubic.tgtInst
  GroupIso.W4Cubic.cubicTargets GroupIso.W4Cubic.encTrip GroupIso.W4Cubic.YIn
  GroupIso.W4Cubic.encYIn GroupIso.W4Cubic.yinOf GroupIso.W4Cubic.tgtT GroupIso.W4Cubic.tgtF
  GroupIso.W4Cubic.tgtInst_eq GroupIso.W4Cubic.trP_polyTime GroupIso.W4Cubic.trP_polyTime'
  GroupIso.W4Cubic.slotMat_polyTime GroupIso.W4Cubic.slotMat_polyTime'
  GroupIso.W4Cubic.tdims_polyTime GroupIso.W4Cubic.tdims_polyTime' GroupIso.W4Cubic.trep_polyTime
  GroupIso.W4Cubic.treps_polyTime GroupIso.W4Cubic.treps_polyTime' GroupIso.W4Cubic.invEnt_polyTime
  GroupIso.W4Cubic.invEnt_polyTime' GroupIso.W4Cubic.invRows_polyTime
  GroupIso.W4Cubic.invRows_polyTime' GroupIso.W4Cubic.unflatL_polyTime
  GroupIso.W4Cubic.unflatL_polyTime' GroupIso.W4Cubic.formsJK_polyTime
  GroupIso.W4Cubic.tforms_polyTime GroupIso.W4Cubic.tforms_polyTime'
  GroupIso.W4Cubic.insEnt_polyTime GroupIso.W4Cubic.insEnt_polyTime'
  GroupIso.W4Cubic.insVec_polyTime GroupIso.W4Cubic.insVec_polyTime' GroupIso.W4Cubic.insAt_polyTime
  GroupIso.W4Cubic.insAt_polyTime' GroupIso.W4Cubic.insVecs_polyTime
  GroupIso.W4Cubic.insVecs_polyTime' GroupIso.W4Cubic.unitsN_polyTime
  GroupIso.W4Cubic.unitsN_polyTime' GroupIso.W4Cubic.bud6_polyTime GroupIso.W4Cubic.bud6_polyTime'
  GroupIso.W4Cubic.tgtT_polyTime GroupIso.W4Cubic.tgtF_polyTime GroupIso.W4Cubic.ptupSymm_polyTime'
  GroupIso.W4Cubic.yin_tuple_polyTime GroupIso.W4Cubic.yinOf_polyTime
  GroupIso.W4Cubic.catalog_polyTime GroupIso.W4Cubic.catalog_polyTime'
  GroupIso.W4Cubic.triples_polyTime GroupIso.W4Cubic.tgtInst_polyTime
  GroupIso.W4Cubic.cubicTargets_polyTime

-- `CubicTgtForms`
#assert_proved GroupIso.W4Cubic.invSub GroupIso.W4Cubic.decMat_unflatL
  GroupIso.W4Cubic.mulVec_eq_zero_iff_rows GroupIso.W4Cubic.natCast_sub_one
  GroupIso.W4Cubic.invRow_apply GroupIso.W4Cubic.span_formsJK

-- `CubicTgtRep`
#assert_proved GroupIso.W4Cubic.TripOK GroupIso.W4Cubic.mem_catalog GroupIso.W4Cubic.tripOK_of_mem
  GroupIso.W4Cubic.decMat_trP GroupIso.W4Cubic.decMat_slotMat GroupIso.W4Cubic.wf_trP
  GroupIso.W4Cubic.wf_matInvP GroupIso.W4Cubic.wf_slotMat GroupIso.W4Cubic.NatRep
  GroupIso.W4Cubic.slotHom GroupIso.W4Cubic.slotHom_apply GroupIso.W4Cubic.tgtRep
  GroupIso.W4Cubic.tgt_dims_length GroupIso.W4Cubic.slotHom_homOnGens GroupIso.W4Cubic.tgtRep_repOK
  GroupIso.W4Cubic.tgt_d_ge GroupIso.W4Cubic.tgt_rep_eq GroupIso.W4Cubic.inv_iff_gens
  GroupIso.W4Cubic.getD_map_of_lt GroupIso.W4Cubic.tgt_forms_getD GroupIso.W4Cubic.tgt_mem_Bsp

-- `CubicTgtJ`
#assert_proved GroupIso.W4Cubic.tgt_D GroupIso.W4Cubic.decVec_insVec GroupIso.W4Cubic.mem_insVecs
  GroupIso.W4Cubic.tgt_decVec_insVec GroupIso.W4Cubic.tgt_Psp_eq GroupIso.W4Cubic.tensorAct_ins₀
  GroupIso.W4Cubic.tensorAct_ins₁ GroupIso.W4Cubic.tensorAct_ins₂ GroupIso.W4Cubic.triCoord_tIdxE
  GroupIso.W4Cubic.contra_form GroupIso.W4Cubic.mem_image_sum GroupIso.W4Cubic.cmat
  GroupIso.W4Cubic.tgt_L_tIdxE GroupIso.W4Cubic.tgt_inv_form GroupIso.W4Cubic.tgt_L_ins₀
  GroupIso.W4Cubic.tgt_L_ins₁ GroupIso.W4Cubic.tgt_L_ins₂ GroupIso.W4Cubic.tgt_image_invariant

-- `CubicTgtValid`
#assert_proved GroupIso.W4Cubic.invForms GroupIso.W4Cubic.contra_irreducible
  GroupIso.W4Cubic.finrank_inv_le GroupIso.W4Cubic.decVec_unitN'
  GroupIso.W4Cubic.decVec_zeroN' GroupIso.W4Cubic.wf_unitN GroupIso.W4Cubic.spanVecs_unitsN
  GroupIso.W4Cubic.wf_insVec GroupIso.W4Cubic.wf_unflatL GroupIso.W4Cubic.nd_le_sum
  GroupIso.W4Cubic.tgt_Nsp_eq GroupIso.W4Cubic.tgt_Psp_le GroupIso.W4Cubic.tgt_Bsp_eq₀
  GroupIso.W4Cubic.tgt_Bsp_eq₁ GroupIso.W4Cubic.tgt_Bsp_eq₂ GroupIso.W4Cubic.bud6_ge

-- `CubicTgtMath`
#assert_proved GroupIso.W4Cubic.lowShape GroupIso.W4Cubic.lowShape_degree
  GroupIso.W4Cubic.lowShape_factors

-- `CubicTgtDetect`
#assert_proved GroupIso.W4Cubic.gact GroupIso.W4Cubic.gact_add GroupIso.W4Cubic.gact_smul
  GroupIso.W4Cubic.gact_zero GroupIso.W4Cubic.gact_mem
-- `CubicDetect`
#assert_proved GroupIso.ThreeTensor.W3Cubic.tgtOf_tgtInst

-- Reduced to the remaining sub-steps.
#assert_proved_modulo GroupIso.W4Cubic.natural_forms_finrank
  [GroupIso.W4Cubic.natural_module_irreducible]
#assert_proved_modulo GroupIso.W4Cubic.tgt_valid [GroupIso.W4Cubic.natural_module_irreducible]
#assert_proved_modulo GroupIso.W4Cubic.targets_detect [GroupIso.W4Cubic.cubic_targets_detect]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.targets_h1 [GroupIso.W4Cubic.cubic_targets_h1]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.cubic_detection
  [GroupIso.W4Cubic.natural_module_irreducible, GroupIso.W4Cubic.cubic_targets_h1,
    GroupIso.W4Cubic.cubic_targets_detect]

end GroupIso.Verification
