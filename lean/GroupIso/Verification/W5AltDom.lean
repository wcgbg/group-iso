import GroupIso.MatrixGroup.AltDom.Main
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, the running time of the alternating actions
(`thm:alternating-dominant-actions`, item 2, `thm:alternating-dominant-actions`): the compositional certificates
(`MatrixGroup/AltDom/ActPolyParts.lean`) and `W4AltDom.actAlg_polyTime`
(`MatrixGroup/AltDom/ActPolyTime.lean`). Hence `alternating_actions` and
`thm:alternating-dominant-actions` are proved. -/

namespace GroupIso.Verification

-- The compositional certificates of the pieces of `actAlg`.
#assert_proved GroupIso.W5AltDom.encAltBlockOut GroupIso.W5AltDom.altBase_polyTime'
  GroupIso.W5AltDom.altComp_polyTime' GroupIso.W5AltDom.lcBase_polyTime'
  GroupIso.W5AltDom.lcFlag_polyTime' GroupIso.W5AltDom.mgTuple_polyTime'
  GroupIso.W5AltDom.mgP_polyTime' GroupIso.W5AltDom.mgD_polyTime' GroupIso.W5AltDom.mgGens_polyTime'
  GroupIso.W5AltDom.mgBudget_polyTime' GroupIso.W5AltDom.flagT_polyTime'
  GroupIso.W5AltDom.stabGrp_polyTime' GroupIso.W5AltDom.lSpanL_polyTime'
  GroupIso.W5AltDom.uSpanL_polyTime' GroupIso.W5AltDom.spanEqL_polyTime'
  GroupIso.W5AltDom.matOpsF_evalL_polyTime' GroupIso.W5AltDom.bpt_polyTime'
  GroupIso.W5AltDom.trAns_polyTime' GroupIso.W5AltDom.sameOrb_polyTime'
  GroupIso.W5AltDom.trMat_polyTime' GroupIso.W5AltDom.repOf_polyTime'
  GroupIso.W5AltDom.basOfR_polyTime' GroupIso.W5AltDom.blkImgL_polyTime'
  GroupIso.W5AltDom.imgB_polyTime' GroupIso.W5AltDom.blkMat2_polyTime'
  GroupIso.W5AltDom.locGens_polyTime' GroupIso.W5AltDom.homogMk_polyTime'
  GroupIso.W5AltDom.matGrpMk_polyTime' GroupIso.W5AltDom.ambMat_polyTime' GroupIso.W5AltDom.szA_eq
  GroupIso.W5AltDom.aA_eq GroupIso.W5AltDom.mA_eq GroupIso.W5AltDom.foldl_add_eq
  GroupIso.W5AltDom.offA_eq' GroupIso.W5AltDom.szA_polyTime' GroupIso.W5AltDom.aA_polyTime'
  GroupIso.W5AltDom.mA_polyTime' GroupIso.W5AltDom.offA_polyTime'
  GroupIso.W5AltDom.fixPerm_polyTime' GroupIso.W5AltDom.inBlk_polyTime'
  GroupIso.W5AltDom.ownerA_polyTime' GroupIso.W5AltDom.entryL_eq GroupIso.W5AltDom.entryL_polyTime'
  GroupIso.W5AltDom.rMatL_polyTime' GroupIso.W5AltDom.lifts_polyTime'
  GroupIso.W5AltDom.chunk_polyTime' GroupIso.W5AltDom.realGens_polyTime'
  GroupIso.W5AltDom.chunkOff_polyTime' GroupIso.W5AltDom.realInst_polyTime'
  GroupIso.W5AltDom.rzReal_polyTime' GroupIso.W5AltDom.blockOutR_polyTime'
  GroupIso.W5AltDom.altList_polyTime' GroupIso.W5AltDom.cIdx_polyTime'
  GroupIso.W5AltDom.piC_polyTime' GroupIso.W5AltDom.muC_polyTime' GroupIso.W5AltDom.genMat_polyTime'

-- The running time of `actAlg` (`thm:alternating-dominant-actions`), hence item 2 and the theorem.
#assert_proved GroupIso.W4AltDom.actAlg_polyTime GroupIso.MatrixGroup.W3AltDom.alternating_actions
  GroupIso.MatrixGroup.thm_alternating_dominant_actions

end GroupIso.Verification
