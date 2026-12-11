import GroupIso.Deg2.Alg.Deg3Bridge
import GroupIso.Deg2.Ctrl.LocalLarge
import GroupIso.Verification.Audit

/-! Axiom audit for wave 8, key `Gap`: the recomputation of the classical product of step R4(a)
of `rewrite:common-algorithm` (`rewrite:step-local`, `transport:joint-core` at `transport:joint-core`) for a
threshold constant `C_*` that is sufficiently large, as the paper fixes it (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`).

The sub-steps `W4Bridge.classical_gens_normal_gap` and `W3R4.classical_gens_gap` (the case
`C_* < c` with `C_*` below the universal constant of `lem:multiplicity-bound`, outside the regime
of the paper) are deleted. The intermediate statements that used them are restated for every
`C_* ≥ C₂`, in the form of their `*_large` versions (which are kept, now proved from them):
`W4Bridge.classical_gens_normal`, `W3R4.classical_gens`, `W3R4.joint_gens_main`,
`R4.joint_gens`, `R4.joint_core`, `Alg.quadratic_terminal` (`transport:quadratic-terminal`),
`W3Eval.local_eval`, `W3Bridge.normal_core` and `Alg.deg3_local_bridge`. `W4Bridge.ClassGensN`
and `ClassGensN.classGens` moved, unchanged, from the deleted `Deg2/W4Bridge/NormalGap.lean`
back to `Deg2/W4Bridge/NormalCore.lean`. The path of `GroupIso.headline` is unchanged (it used
the `*_large` forms already), so it depends on no new cited axiom.
-/

namespace GroupIso.Verification

-- Fully proved (modulo cited axioms only).
#assert_proved GroupIso.W4Bridge.ClassGensN GroupIso.W4Bridge.ClassGensN.classGens
  GroupIso.W4Bridge.classical_gens_normal GroupIso.W4Bridge.classical_gens_normal_large
  GroupIso.Deg2.W3R4.classical_gens GroupIso.Deg2.W3R4.joint_gens_main
  GroupIso.Deg2.R4.joint_gens GroupIso.Deg2.R4.joint_core
  GroupIso.Deg2.W3R4.joint_core_large
  GroupIso.Deg2.W3Bridge.normal_core GroupIso.Deg2.W3Bridge.normal_core_large
  GroupIso.Deg2.Alg.deg3_local_bridge GroupIso.Deg2.Alg.deg3_local_bridge_large

-- The local steps for two positions, modulo the classical solver `prop:deg2-classical` only
-- The checks below record the dependencies of the local step.
#assert_proved_modulo GroupIso.Deg2.Alg.quadratic_terminal [GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.Deg2.W3R4.quadratic_terminal_large
  [GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.Deg2.W3Eval.local_eval [GroupIso.Deg2.prop_deg2_classical]
#assert_proved_modulo GroupIso.W4R4.local_eval_large [GroupIso.Deg2.prop_deg2_classical]

end GroupIso.Verification
