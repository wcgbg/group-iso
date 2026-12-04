import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Core
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `PNat`: the progress of the children of the bad-tuple family of the
patterns with at least two paired pairs (`W19Paired.paired_natSmall`;
`tensor:g7-centralizer-progress`, with `tensor:field-quotient-alternative`(ii), for the projected operators of `tensor:projected-pairing-contractions`, as used for `tensor:affine-reduction`, charged in
`tensor:g7-image-budget`), in `GroupIso/ThreeTensor/TTI2/Deep/W20PNat/`:

* `Comm.lean`: the third derived subgroup of the stabilizer of three admissible marks and of
  their projected observations centralizes the projected tuple algebra
  (`pv_comm_of_fix`: the projections are fixed; `proj_shift`: the shift `λ_v(h) P_v` of a
  projected operator; `comm_of_shift`: the shift is a homomorphism to an additive group;
  `derived_comm_tAlgP`, `tensor:g7-centralizer-progress`);
* `Call.lean`: the assembly on a comparison (`natSmall_ofP`), as `W19NatSmall.natSmall_of`, with
  `W19NatSmall.block_simple` and `W19NatSmall.qpass_of_simple`.

`W19Paired.paired_natSmall` is proved. Hence `W19Paired.paired_bad` is proved modulo
`W11Cogen.twoEnvCover_alg_same` only, and `W18Paired.paired_core` modulo that and
`W19Paired.paired_noFail`. No new cited axiom: the proof uses the axioms of `thm:group-1` and
`thm:large-component` (`sims71_*`, `jzp11_largePrimitive`, `gmp17_simpleSection_bound`,
`kl90_compositionSeries`, `kl90_centralizer`, `steinberg60_iso_semilinear`), and the statement
mentions the tuple test, which uses `ron90_quotient`; all are already among the axioms of
`GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W20PNat in
#assert_proved comm_of_shift pv_comm_of_fix proj_shift derived_comm_tAlgP natSmall_ofP

#assert_proved GroupIso.W19Paired.paired_natSmall

-- The degree-2 comparisons use `Deg2.transport_degree_two_evaluation`, which rests on the §6
-- sub-step `W11Cogen.twoEnvCover_alg_same` (key Cogen), as in `Verification/W19Paired.lean`.
#assert_proved_modulo GroupIso.W19Paired.paired_bad [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W18Paired.paired_core
  [GroupIso.W19Paired.paired_noFail, GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
