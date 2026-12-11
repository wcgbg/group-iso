import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 8, key `Cogen`: step 1 of `family:representation-reduction` in
characteristic two (`family:representation-reduction`). `W7Cogen.twoModel_core` is proved
(`Classical/Alg/Cogen/W8/`) from the remaining algorithmic sub-step `W8Cogen.twoTarget_alg` (a
characteristic-two target model `E₀` in explicit coordinates with `H^1(D, E₀) = 0` whose admissible
maps detect `Q = N/P` modulo a sum of natural, dual and trivial modules). The answer is
`W8Cogen.twoOut`: `I = Q`, `π` the stack of a basis of the admissible maps `Q → E₀` (the linear
algebra of `family:cogenerator`), `E = E₀^s`, and the kernel presentation of the greedy algorithm
`W7Cogen.kerAlg`. No new cited axiom.
-/

namespace GroupIso.Verification

-- `Cogen/W8/TwoDefs`: the answer and the predicates.
#assert_proved GroupIso.W8Cogen.qPresM GroupIso.W8Cogen.qPres GroupIso.W8Cogen.embSolsM
  GroupIso.W8Cogen.twoOutM GroupIso.W8Cogen.twoOut GroupIso.W8Cogen.twoOut_eq
  GroupIso.W8Cogen.TwoTargetFacts GroupIso.W8Cogen.AdmMap GroupIso.W8Cogen.jointKer
  GroupIso.W8Cogen.mem_jointKer GroupIso.W8Cogen.TypeMap GroupIso.W8Cogen.JointKerSpanned

-- `Cogen/W8/TwoKer`: the kernel presentation from a spanning family of maps.
#assert_proved GroupIso.W8Cogen.KerSpanned GroupIso.W8Cogen.kerAlg_clauses
  GroupIso.W8Cogen.exists_ker_clauses

-- `Cogen/W8/TwoSpec`: correctness.
#assert_proved GroupIso.W8Cogen.repGL GroupIso.W8Cogen.matRepZ_repGL GroupIso.W8Cogen.repGL_gen
  GroupIso.W8Cogen.admMap_sol GroupIso.W8Cogen.mem_span_sols_of_adm GroupIso.W8Cogen.pi_mem_den_iff
  GroupIso.W8Cogen.modelOK_twoOutM GroupIso.W8Cogen.specCore_twoOut
  GroupIso.W8Cogen.cogenerates_twoOut

-- `Cogen/W8/TwoPolyTime`: polynomial time.
#assert_proved GroupIso.W8Cogen.twoOutT GroupIso.W8Cogen.twoOutT_polyTime
  GroupIso.W8Cogen.equivTuple_twoOut GroupIso.W8Cogen.twoOut_polyTime

-- `twoModel_core` rests only on the target-model sub-step.
#assert_proved_modulo GroupIso.W7Cogen.twoModel_core [GroupIso.W8Cogen.twoTarget_alg]
#assert_proved_modulo GroupIso.Classical.W3Cogen.twoModel_of_fieldData
  [GroupIso.W8Cogen.twoTarget_alg]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.W8Cogen.twoTarget_alg]

end GroupIso.Verification
