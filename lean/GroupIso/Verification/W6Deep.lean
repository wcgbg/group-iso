import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 6, key `Deep`: Step G5 of `tensor:algorithm` (`tensor:G5`, with the
orbit procedure at `tensor:G5`, `tensor:balanced-subspace`, the local data of `thm:large-component`,
`(tensor:restricted-call)` and `transport:fiber`) is constructed and proved in
`ThreeTensor/TTI2/Deep/G5/` (`GroupIso.W6Deep.g5_spec`: for every threshold constant `C` the
algorithm `g5A C` with the fibre builder `fib5A C` is polynomial-time and returns correct plans of
the shape `G5Layers`; `GroupIso.W6Deep.g5_children_smaller`: its children meet
`(tensor:smaller-call)`), and `GroupIso.ThreeTensor.W3Deep.deep_after_g4` is proved from it and the
sub-step `GroupIso.ThreeTensor.W3Deep.deep_after_g5` (Steps G2 (presentation), G6, G7, T0–T4 and
part (ii) of `tensor:recursive-call-bounds`, for the dispatcher with the proved Steps G1, G4 and
G5).
-/

namespace GroupIso.Verification

open GroupIso.W6Deep in
-- `G5/Bfs`, `G5/Orbit`: the orbit search closed by its length; the orbit of a listed subspace,
-- its stabilizer and the Schreier generators.
#assert_proved orbit_closed_len filt_spec_len mem_stabD5 stabD5_le inD5_iff repOK5 orbit_spec5
  schL5_spec gensKL5_spec

open GroupIso.W6Deep in
-- `G5/Find`, `G5/Step`: the test of Step G5 and the correctness of its plans.
#assert_proved findK5_spec test5_dims test5_orbit g5_correct

open GroupIso.W6Deep in
-- `G5/PolyFind`, `G5/PolyOrbit`, `G5/PolyStep`, `G5/Main`: polynomial time; Step G5 meets its
-- specification; its children meet `(tensor:smaller-call)`.
#assert_proved jK_polyTime locK_polyTime wK_polyTime clsK_polyTime ordK_polyTime subL5_polyTime
  inD5_polyTime orbL5_polyTime schL5_polyTime gensKL5_polyTime test5_polyTime g5A_polyTime
  fib5A_polyTime g5_spec g5_children_smaller

open GroupIso.W6Deep in
-- `G5/Faithful`: on the calls reaching Step G5, its test is the paper's (up to the orbit search).
#assert_proved length_spanBasis_take blocks_one t_eq_one L_zero U_zero dim_zero jK_valid
  locK_spec ordK_eq clsK_iff subL5_length test5_iff

open GroupIso.ThreeTensor.W3Deep in
-- The congruences used to assemble Steps G5–G7 and T0–T4 from Step G5 and the rest.
#assert_proved locCorrect_congr g5Keep_congr g5Shape_congr

-- The remaining steps, reduced to Steps G1, G4 and G5 (proved) and the remaining sub-step.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_after_g4
  [GroupIso.ThreeTensor.W3Deep.deep_after_g5]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_rest
  [GroupIso.ThreeTensor.W3Deep.deep_after_g5]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps
  [GroupIso.ThreeTensor.W3Deep.deep_after_g5]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_after_g5]

end GroupIso.Verification
