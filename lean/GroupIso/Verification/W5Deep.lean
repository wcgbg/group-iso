import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 5, key `Deep`: Step G4 of `tensor:algorithm` (`tensor:G4`, with the
orbit procedure at `tensor:G5`, `tensor:balanced-subspace`, `thm:group-1`(2),
`(tensor:restricted-call)` and `transport:fiber`) is constructed and proved in
`ThreeTensor/TTI2/Deep/G4/` (`GroupIso.W5Deep.g4_spec`: the algorithm `g4A` with the fibre builder
`fib4A` meets `TTI2.G4Spec`), and `GroupIso.ThreeTensor.W3Deep.deep_rest` is proved from it and the
sub-step `GroupIso.ThreeTensor.W3Deep.deep_after_g4` (Steps G2 (presentation), G5–G7, T0–T4 and
part (ii) of `tensor:recursive-call-bounds`, for the dispatcher with the proved Steps G1 and G4).
-/

namespace GroupIso.Verification

open GroupIso.W5Deep in
-- `G4/Find`, `G4/Half`: the blocks of an irreducible argument and the balanced subspace.
#assert_proved mem_matK_iff isPermutedBy_matK_iff matK_valid len_one blocks_spec primArg_iff
  findK4_none_iff vecSpan_flatten_take finrank_sumT span_subL isBasisL_subL half_dims map_L_mem
  length_le_of_nodup

open GroupIso.W5Deep in
-- `G4/Orbit`: the orbit of the balanced subspace, its stabilizer and the Schreier generators.
#assert_proved mem_stabD inD4_iff repOK4 card_cosets card_cosets_budget orbit_spec schL_spec
  gensKL_spec

open GroupIso.W5Deep in
-- `G4/Split`, `G4/Restrict`, `G4/Step`: the restricted comparisons, their splits, correctness.
#assert_proved bG_mul_biG span_fibFG GSplit.q_props GSplit.fibIn GSplit.fib_props fibIn_rCall
  tinv_rCall tr_rCall carries_rCall g4_correct

open GroupIso.W5Deep in
-- `G4/PolyFind`, `G4/PolyOrbit`, `G4/PolyStep`, `G4/Main`: polynomial time; Step G4 meets
-- `G4Spec`.
#assert_proved matK_polyTime subL_polyTime inD4_polyTime orbL_polyTime schL_polyTime
  gensKL_polyTime fibFG_polyTime g4A_polyTime fib4A_polyTime g4_spec smallerNow_of_layer
  g4_children_smaller

-- The remaining steps, reduced to Steps G1 and G4 (proved) and the remaining sub-step.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_rest
  [GroupIso.ThreeTensor.W3Deep.deep_after_g4]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps
  [GroupIso.ThreeTensor.W3Deep.deep_after_g4]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_after_g4]

end GroupIso.Verification
