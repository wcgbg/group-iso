import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Unbal`:

* `GroupIso.W16Pair.unbalanced_alt` (`tensor:g7-unbalanced-pairing`, `tensor:paired-pair-larger-unpaired-argument`, used at
  `tensor:affine-reduction`) is proved by the algorithm `W17Unbal.unbalWith` (`TTI2/Deep/W17Unbal/`) modulo two
  sub-steps: `GroupIso.W17Unbal.pair_field_dim` (elementary: the invariant pairings have dimension
  at most `b/64`, `tensor:paired-pair-larger-unpaired-argument`, `tensor:writing-pairing-maps-coordinates`; that the paired arguments have
  the same dimension `b` is proved, `pair_dims_eq`) and `GroupIso.W17Unbal.high_rank_family`
  (algorithmic: the high-rank marked family of case (iii), `tensor:g7-unbalanced-pairing`).
* Proved: the rank test and its invariance under every affine transporter (`tensor:g7-unbalanced-pairing`),
  emptiness when exactly one tensor passes it, and the whole low-rank case (`tensor:g7-unbalanced-pairing`:
  the canonical pencil and its covariance, the canonical pair by the cited IQS18 algorithm, the
  subspace transporters of `W` and of `E_0`, and the exclusion of `E_0 = 0` by the failed direct
  test (i)), with the polynomial-time certificate of the algorithm. The subspace transporters
  use `Deg2.transport_frames`, which rests on the §6 sub-step `W11Cogen.twoEnvCover_alg_same`.
-/

namespace GroupIso.Verification

open GroupIso.W17Unbal in
-- `Deep/W17Unbal/Pos`, `Pen`: contractions at the unpaired position, the pencil, covariance.
#assert_proved triOf_injective prod3 con_cov eq_of_con con_insI qrow_kron insI_eq0 insI_eq1
  insI_eq2 pen_cov blk_injective comap_map_blk penS_eq_span range_cov

open GroupIso.W17Unbal in
-- `Deep/W17Unbal/Dec`, `Cov`: decoding, the canonical pair, covariance at the comparison.
#assert_proved decMat_penM matS_penMs wB_spec eL_spec e0B_spec perp_take_perp uIdx_spec
  pairB_false jBasis_one decVec_insV mem_span_insI con_of_mem_span qmat_cov pen_cov_call

open GroupIso.W17Unbal in
-- `Deep/W17Unbal/Low`, `LowSpec`, `Main`: the low-rank case and the rank test.
#assert_proved pair_dims_eq canon_cov penS_cov rank_pen_le mem_span_of_graph exitIB_of_mem
  reD_mem_of_span
  charge_coreOf low_spec hiB_iff hiB_eq emptyOut_ok budget_X

open GroupIso.W17Unbal in
-- `Deep/W17Unbal/Poly`: polynomial time.
#assert_proved dispatch3 uIdx_polyTime conEnt'_polyTime qEnt_polyTime conM_polyTime qM_polyTime
  penM_polyTime crkK_polyTime hiBK_polyTime penMsK_polyTime wBK_polyTime eLK_polyTime
  e0BK_polyTime lowAlgK_polyTime unbalWith_polyTime

#assert_proved_modulo GroupIso.W17Unbal.pair_dims [GroupIso.W17Unbal.pair_field_dim]

-- `Deep/W17Unbal/Main`, `Glue`: the unbalanced one-pair pattern from its two sub-steps. The
-- subspace transporters use `Deg2.transport_frames`, which rests on the §6 sub-step
-- `W11Cogen.twoEnvCover_alg_same` (key Cogen), as Step T4 does (`Verification/W13T.lean`).
#assert_proved_modulo GroupIso.W17Unbal.unbal_spec [GroupIso.W17Unbal.pair_field_dim]

#assert_proved_modulo GroupIso.W17Unbal.unbalanced_alt_main
  [GroupIso.W17Unbal.pair_field_dim, GroupIso.W17Unbal.high_rank_family,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.W16Pair.unbalanced_alt
  [GroupIso.W17Unbal.pair_field_dim, GroupIso.W17Unbal.high_rank_family,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
