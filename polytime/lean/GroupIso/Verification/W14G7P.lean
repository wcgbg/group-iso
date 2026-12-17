import GroupIso.ThreeTensor.TTI2.Deep.G7P.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 14, key `G7P`:

* `GroupIso.W14G7P.g7_core_paper` (the remaining alternatives of Step G7 in the format of
  `W12G7.g7With`, with the local conclusions of `W3Deep.g7_core_run` about `core`, `fibC` and the
  charges `W14G7P.G7Charge` of `tensor:affine-reduction`, `tensor:g7-image-budget`) is proved from the
  algorithmic sub-step `GroupIso.W14G7P.g7_alt_paper`: the case analysis of
  `tensor:affine-reduction` with outcomes in the format of the tensor
  reductions and the charges of the paper.
* Proved: the passage from outcomes in the format of the tensor reductions to the remaining
  alternatives of Step G7 (`TTI2/Deep/G7P/Alt.lean`: polynomial time, `W12G7.CoreOK7`,
  `W12Glue.OrigKids`, `W13Glue.KerOut`), and the bound `W12G7.CountOut` from the charges
  (`TTI2/Deep/G7P/Charge.lean`).
-/

namespace GroupIso.Verification

open GroupIso.W14G7P in
-- `Deep/G7P/Alt`, `Deep/G7P/Charge`: outcomes in the format of the tensor reductions.
#assert_proved coreOfAlt_polyTime locOf_plan coreOK7_of_alt origKids_of_alt kerOut_of_alt
  countOut_of_charge

-- `Deep/G7P/Main`: the remaining alternatives of Step G7 with the charges of the paper.
#assert_proved_modulo GroupIso.W14G7P.g7_core_paper [GroupIso.W14G7P.g7_alt_paper]

end GroupIso.Verification
