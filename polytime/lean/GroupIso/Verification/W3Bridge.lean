import GroupIso.Deg2.Alg.Deg3Bridge
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, key `Bridge`: `GroupIso.Deg2.Alg.deg3_local_bridge`, the
local step of the cubic recursion template on call states (`thm:deg3`, `transport:joint-core`, `transport:tree-general`, `tensor:one-remaining-fibre`). It is proved (`Deg2/Alg/Bridge*.lean`) from the two algorithmic sub-steps
`GroupIso.Deg2.W3Bridge.normal_core` (`transport:joint-core` with `D ⊴ J`) and
`GroupIso.Deg2.W3Bridge.natural_modules` (the natural coordinates of `thm:large-component`(1),(4)),
and the cited `sims71_pointwiseStabilizer`, `sims71_membership` and `sims71_succinctGens`. -/

namespace GroupIso.Verification

-- The local call (`Deg2/Alg/BridgeSteps.lean`, `Deg2/Alg/BridgeLoc.lean`).
#assert_proved GroupIso.Deg2.W3Bridge.NormalCore GroupIso.Deg2.W3Bridge.natLoc
  GroupIso.Deg2.W3Bridge.NatOK GroupIso.Deg2.W3Bridge.locOf GroupIso.Deg2.W3Bridge.homOnGens_eq
  GroupIso.Deg2.W3Bridge.homOnGens_subtype GroupIso.Deg2.W3Bridge.CrOK
  GroupIso.Deg2.W3Bridge.validFp_of_pre GroupIso.Deg2.W3Bridge.jointOut_facts
  GroupIso.Deg2.W3Bridge.jointGens_facts GroupIso.Deg2.W3Bridge.kerLe_facts
  GroupIso.Deg2.W3Bridge.locOf_valid

-- The existence of the normal classical core (`Deg2/Alg/BridgeCore.lean`).
#assert_proved GroupIso.Deg2.W3Bridge.actImage_eq_one GroupIso.Deg2.W3Bridge.auxImage_eq_one
  GroupIso.Deg2.W3Bridge.prepared_normal_core_exists

-- The output of the local step (`Deg2/Alg/BridgeOut.lean`).
#assert_proved GroupIso.Deg2.W3Bridge.normL GroupIso.Deg2.W3Bridge.isPermL
  GroupIso.Deg2.W3Bridge.cmpOut GroupIso.Deg2.W3Bridge.okW GroupIso.Deg2.W3Bridge.fibOut
  GroupIso.Deg2.W3Bridge.ansOut GroupIso.Deg2.W3Bridge.outOf GroupIso.Deg2.W3Bridge.bridgeF
  GroupIso.Deg2.W3Bridge.isPermL_iff GroupIso.Deg2.W3Bridge.getD_normL
  GroupIso.Deg2.W3Bridge.length_normL GroupIso.Deg2.W3Bridge.permMulL_normL
  GroupIso.Deg2.W3Bridge.mulOut_normL GroupIso.Deg2.W3Bridge.exists_permRep_congr
  GroupIso.Deg2.W3Bridge.mulOut_eq GroupIso.Deg2.W3Bridge.permRep_normL
  GroupIso.Deg2.W3Bridge.transOutSpec_cmpOut GroupIso.Deg2.W3Bridge.post_iff
  GroupIso.Deg2.W3Bridge.permL GroupIso.Deg2.W3Bridge.permRep_permL
  GroupIso.Deg2.W3Bridge.forall₂_permL GroupIso.Deg2.W3Bridge.exists_specFp
  GroupIso.Deg2.W3Bridge.pre_fib GroupIso.Deg2.W3Bridge.mOf_fib GroupIso.Deg2.W3Bridge.vOf_fib
  GroupIso.Deg2.W3Bridge.post_fib GroupIso.Deg2.W3Bridge.okW_mem
  GroupIso.Deg2.W3Bridge.post_none_of_okW GroupIso.Deg2.W3Bridge.bridgeF_spec

-- Polynomial time (`Deg2/Alg/BridgePolyTime.lean`).
#assert_proved GroupIso.Deg2.W3Bridge.locOfTuple_polyTime GroupIso.Deg2.W3Bridge.locTup
  GroupIso.Deg2.W3Bridge.locOf_eq GroupIso.Deg2.W3Bridge.locOf_polyTime
  GroupIso.Deg2.W3Bridge.normL_polyTime GroupIso.Deg2.W3Bridge.isPermL_polyTime
  GroupIso.Deg2.W3Bridge.cmpOut_polyTime GroupIso.Deg2.W3Bridge.okW_polyTime
  GroupIso.Deg2.W3Bridge.fibOut_polyTime GroupIso.Deg2.W3Bridge.outOf_polyTime
  GroupIso.Deg2.W3Bridge.bridgeF_polyTime

-- The target, modulo its two algorithmic sub-steps.
#assert_proved_modulo GroupIso.Deg2.Alg.deg3_local_bridge
  [GroupIso.Deg2.W3Bridge.normal_core, GroupIso.Deg2.W3Bridge.natural_modules]

end GroupIso.Verification
