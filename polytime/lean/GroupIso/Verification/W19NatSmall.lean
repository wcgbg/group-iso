import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadSub
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `NatSmall`: the progress of the children of the bad-tuple family of
the balanced one-pair pattern (`W18Bal.bad_natSmall`; `tensor:g7-centralizer-progress`, with `tensor:field-quotient-alternative`(ii), for
`tensor:affine-reduction`, charged in `tensor:g7-image-budget`), in
`GroupIso/ThreeTensor/TTI2/Deep/W19NatSmall/`:

* `Core.lean`: a simple subquotient `U/L` of a family commuting with a matrix algebra `B`, with
  `2 dim(U/L) > n`, gives `B` a field quotient whose kernel annihilates a subspace of dimension
  `dim(U/L)` (the least covering subspace is killed or permuted bijectively by every element of
  `B`; `qpass_of_simple`);
* `Comm.lean`: the third derived subgroup of the stabilizer of the observations centralizes the
  tuple algebra (`comm_conj`: the Galois group of `𝕂` is cyclic; `comm_le_stN`: the pairing
  multiplier; `comm_le_centOp`: the operator shifts; `derived_comm_tAlg`);
* `Block.lean`: a classical block of `thm:large-component` above `p^{68 d_s}` gives a simple
  subquotient of dimension `dim X_s` for the third derived subgroup (`natural_dim_big`,
  `block_simple`);
* `Call.lean`: the invariant for a larger root parameter (`tinv_mono`), the restricted
  representations (`qT_rep_entry'`), `d_j = [𝕂 : F_p] a` with `a > 68` (`dj_big`), and the
  assembly (`natSmall_of`).

`W18Bal.bad_natSmall` is proved. No new cited axiom: it uses the axioms of `thm:group-1` and
`thm:large-component` (`sims71_*`, `jzp11_largePrimitive`, `gmp17_simpleSection_bound`,
`kl90_compositionSeries`, `kl90_centralizer`, `steinberg60_iso_semilinear`), all already among the
axioms of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W19NatSmall in
#assert_proved sup_eq_of_covers finrank_covers not_le_of_big cover_inf exists_least kill_or_bij
  le_finrank_of_covers qpass_of_simple

open GroupIso.W19NatSmall in
#assert_proved comm_le_self pos_a commSub_comm comm_conj kappa_mul comm_le_stN op_shift shift_mul
  comm_le_centOp derived_comm_tAlg

open GroupIso.W19NatSmall in
#assert_proved map_derived_three der3_mono map_der3 natural_dim_big block_simple

open GroupIso.W19NatSmall in
#assert_proved tinv_mono qT_rep_entry' dj_big inv_map inv_comap simple_map fix_of_gen
  der3_map_of_eq cast_mulVec natSmall_of

#assert_proved GroupIso.W18Bal.bad_natSmall

end GroupIso.Verification
