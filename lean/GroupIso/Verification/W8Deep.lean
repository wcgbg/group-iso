import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 8, key `Deep`: the cost obligation of the sub-step
`GroupIso.ThreeTensor.W3Deep.deep_steps_g6` (`GroupIso.W7Deep.SegLists6`) is weakened to the
bounds that `tensor:g7-image-budget` states (`tensor:g7-image-budget`): `p^{Cb Σ_i a_i}` at every
call of a segment, and `p^{Cb (Σ_i (a_i - dim A_i) + min_i a_i)}` only at a call whose local step
is a reset at Step G3 or a subspace orbit of Step G4 or G5 (`GroupIso.W7Deep.OrbitStep`; the
charges preceding that last orbit, `tensor:g7-image-budget`). The payment of the subspace orbits
(`GroupIso.W7Deep.segLists_of_six`, `tensor:g7-image-budget`) is proved again from the weakened
obligation; the helper lemmas `cases_nonstage`, `child_facts`, `PathState`, `pathState_step` and
`pathState_of` now also record that the call making a subspace orbit is an `OrbitStep`.
-/

namespace GroupIso.Verification

open GroupIso.W7Deep in
-- `Lists6`: the subspace orbits of Steps G4 and G5 in part (ii) of
-- `tensor:recursive-call-bounds`, from the weakened `SegLists6`.
#assert_proved cases_nonstage child_facts pathState_step pathState_of segLists_of_six

-- The steps after Step G5, reduced to the remaining sub-step with the weakened `SegLists6`.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_after_g5
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g6]

end GroupIso.Verification
