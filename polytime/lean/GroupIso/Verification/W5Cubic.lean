import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key `Cubic`: the remaining properties of `cubic:detection`
(`cubic:detection`). `W4Cubic.natural_module_irreducible` is proved;
`W4Cubic.cubic_targets_h1` is proved modulo the one-factor case `W5Cubic.fp_cubic_h1_one` of the
prime-field form of `tensor:cubic-cohomology` for the cover of the central
product (`ThreeTensor/Alg3/W5Cubic/*.lean`; positions on distinct factors split off by
`family:product-cocycles`); `W4Cubic.cubic_targets_detect` assembles the target detections in `ThreeTensor/Alg3/CubicTgtMath.lean`. -/

namespace GroupIso.Verification

-- `CubicTgtValid`: irreducibility of the natural modules over `F_p`.
#assert_proved GroupIso.W4Cubic.natural_module_irreducible GroupIso.W4Cubic.natural_forms_finrank
  GroupIso.W4Cubic.tgt_valid

-- `W5Cubic/Coord.lean`: coordinates of a cubic module and of its pairing submodule.
#assert_proved GroupIso.W5Cubic.mRep GroupIso.W5Cubic.cE GroupIso.W5Cubic.cE_tmul
  GroupIso.W5Cubic.mE GroupIso.W5Cubic.mE_tmul GroupIso.W5Cubic.cE_cubeRep
  GroupIso.W5Cubic.mE_tprod GroupIso.W5Cubic.invSub GroupIso.W5Cubic.mem_tprod_invariants
  GroupIso.W5Cubic.ins₀ GroupIso.W5Cubic.ins₁ GroupIso.W5Cubic.ins₂
  GroupIso.W5Cubic.cE_tmul_left GroupIso.W5Cubic.cE_kappa₂ GroupIso.W5Cubic.cE_kappa₃
  GroupIso.W5Cubic.insSpan GroupIso.W5Cubic.map_cE_pairingSub

-- `W5Cubic/TraceDual.lean`, `Transfer.lean`, `TgtCoord.lean`, `Slot.lean`.
#assert_proved GroupIso.W5Cubic.exists_trace_dual GroupIso.W5Cubic.tprod_invariants_eq_of_rel
  GroupIso.W5Cubic.pairingSub_eq_of_rel GroupIso.W5Cubic.h1_transfer GroupIso.W5Cubic.tΨ
  GroupIso.W5Cubic.cE_tΨ GroupIso.W5Cubic.tΨ_L GroupIso.W5Cubic.span_tS GroupIso.W5Cubic.tΨ_Psp
  GroupIso.W5Cubic.natActD_mul GroupIso.W5Cubic.natActD_one GroupIso.W5Cubic.natActD_not
  GroupIso.W5Cubic.factor_field GroupIso.W5Cubic.coverMat GroupIso.W5Cubic.coverMat_mulVec
  GroupIso.W5Cubic.slot_cover

-- `W5Cubic/Lonely.lean`, `FpStep.lean`: a position on its own factor splits off over `F_p`.
#assert_proved GroupIso.W5Cubic.DepOn GroupIso.W5Cubic.DepOn.single_ne GroupIso.W5Cubic.pB_invariant
  GroupIso.W5Cubic.lonely₁ GroupIso.W5Cubic.lonely₂ GroupIso.W5Cubic.lonely₃
  GroupIso.W5Cubic.depOn_of GroupIso.W5Cubic.fp_h0Zero_single GroupIso.W5Cubic.finiteDimensional_of
  GroupIso.W5Cubic.cover_perfect
#assert_proved_modulo GroupIso.W5Cubic.fp_cubic_h1 [GroupIso.W5Cubic.fp_cubic_h1_one]

-- `W5Cubic/H1.lean`: `H^1(D, C_j) = 0` from the prime-field step.
#assert_proved_modulo GroupIso.W5Cubic.tgt_h1 [GroupIso.W5Cubic.fp_cubic_h1_one]
#assert_proved_modulo GroupIso.W4Cubic.cubic_targets_h1 [GroupIso.W5Cubic.fp_cubic_h1_one]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.cubic_detection
  [GroupIso.W5Cubic.fp_cubic_h1_one, GroupIso.W4Cubic.cubic_targets_detect]

end GroupIso.Verification
