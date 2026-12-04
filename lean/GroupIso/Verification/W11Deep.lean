import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 11, key `Deep`: the sub-step `GroupIso.ThreeTensor.W3Deep.deep_steps_g8` of
`tensor:algorithm` is restructured into three parts (`GroupIso/ThreeTensor/TTI2/Deep/G6/Exit.lean`,
`Solv.lean`, and `Deep/Steps.lean`):

* (i) `GroupIso.W11Deep.g2_exit` (algorithmic sub-step): Step G2 (presentation) with the exit
  property of `tensor:degree-two-exit`: on the calls with
  irreducible primitive arguments where it finds no presentation, all three arguments have a large
  classical component (`GroupIso.W11Deep.G2Exit`);
* (ii) `GroupIso.W11Deep.g6_solvable`: on these calls, if the translations of the kernel of the
  action on the three arguments lie in `J(Z)`, the system of Step G6 is solvable
  (`tensor:affine-normalization`). Proved from the elementary sub-step
  `GroupIso.W11Deep.g6_cubic` (`H¹(D, Z/J(Z)) = 0` and `(Z/J(Z))^D = 0`,
  `tensor:cubic-cohomology`) by the argument of `tensor:change-origin-h` (`mem_of_fix`) and the
  completeness of the linear solver on the system of Step G6 (`solve_isSome_of`, `tensor:change-origin-h`);
* (iii) `GroupIso.ThreeTensor.W3Deep.g7_steps` (algorithmic sub-step): the restriction of the
  translations to the kernel on the calls of a run (`tensor:restriction-c-r`), Steps G7 and T0–T4 and
  the cost bound of the candidate lists.
-/

namespace GroupIso.Verification

open GroupIso.W11Deep in
-- `G6/Exit`, `G6/Solv`: the proved glue.
#assert_proved g2Exit_of_paper mem_of_fix sum_range_block solve_isSome_of

-- The solvability of the system of Step G6, from the cohomology of the cubic quotient.
#assert_proved_modulo GroupIso.W11Deep.g6_solvable [GroupIso.W11Deep.g6_cubic]

-- `deep_steps_g8` and the statements above it, reduced to the three sub-steps.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g8
  [GroupIso.W11Deep.g2_exit, GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_steps]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g7
  [GroupIso.W11Deep.g2_exit, GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_steps]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.W11Deep.g2_exit, GroupIso.W11Deep.g6_cubic, GroupIso.ThreeTensor.W3Deep.g7_steps]

end GroupIso.Verification
