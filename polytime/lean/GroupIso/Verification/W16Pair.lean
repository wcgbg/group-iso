import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `Pair`:

* `GroupIso.W15Alt.pairing_alternatives` (the pairing alternatives of `tensor:affine-reduction`) is proved by `W16Pair.pairOf`, the dispatch on the pattern computed from
  the pairing spaces of Step G6, from three algorithmic sub-steps, one per pattern:
  `GroupIso.W16Pair.unbalanced_alt` (`tensor:g7-unbalanced-pairing`, `tensor:paired-pair-larger-unpaired-argument`),
  `GroupIso.W16Pair.balanced_alt` (one pair with a smaller or equal unpaired argument, `tensor:affine-reduction`) and `GroupIso.W16Pair.paired_alt` (the self-dual and mixed general-linear
  patterns, `tensor:affine-reduction`), the last two up to the target test.
* Proved (`TTI2/Deep/W16Pair/Glue.lean`): the pattern without pairing does not occur after the
  direct test (ii) (`tensor:affine-reduction`), the target test (`tensor:affine-reduction`), the dispatch
  and its polynomial-time certificate.
-/

namespace GroupIso.Verification

open GroupIso.W16Pair in
-- `Deep/W16Pair/Glue`: the pattern without pairing, the target test, the dispatch.
#assert_proved bSp_nil_of_pairB jBasis_nil_of_noPairB noPairB_false empty_of_dom emptyOut_ok
  extFin_ok manyB_of pairOf_spec

open GroupIso.W16Pair in
-- `Deep/W16Pair/Glue`: polynomial time.
#assert_proved pairB_polyTime unbalAt_polyTime one3_polyTime onePairB_polyTime unbalB_polyTime
  balB_polyTime extFin_polyTime pairOf_polyTime

-- `Deep/W16Pair/Glue`, `Deep/W15Alt/Steps`: the pairing alternatives from the three patterns.
#assert_proved_modulo GroupIso.W16Pair.pairing_from_pieces
  [GroupIso.W16Pair.unbalanced_alt, GroupIso.W16Pair.balanced_alt, GroupIso.W16Pair.paired_alt]

#assert_proved_modulo GroupIso.W15Alt.pairing_alternatives
  [GroupIso.W16Pair.unbalanced_alt, GroupIso.W16Pair.balanced_alt, GroupIso.W16Pair.paired_alt]

end GroupIso.Verification
