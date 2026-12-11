import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Bal`: the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`), with the extraction of `tensor:balanced-pairing-contractions` (`tensor:mixed-general-linear-pattern`), in `GroupIso/ThreeTensor/TTI2/Deep/W17Bal/`:

* `W17Bal/Math.lean`: tensors as slices along the unpaired argument; the domain `Om` (every mark
  has a scalar `c` of the commutant `𝕂` with `3 rank(T(ξ) - c N₀) < a`), the uniqueness and
  linearity of the scalar parts (`good_unique`, `cOf_add`, `cOf_smul`), the scalar pairing
  parameter `piT` and its laws (`om_act`, `piT_act`, `om_addJ`, `piT_addJ`, `piT_inJ`);
* `W17Bal/Coord.lean`, `W17Bal/Bridge.lean`: the slices of the vectors of `Z` along the unpaired
  argument (`slcN_unslcN`, `unslcN_slcN`, `slcN_L`), the insertions (`slcN_insV`), `J(Z)` in the
  one-pair pattern (`mem_jSpan_iff`), the setting on the calls of Step G7 (`irrOn_g`,
  `setting_g`);
* `W17Bal/Alg.lean`, `W17Bal/Spec.lean`, `W17Bal/Poly.lean`: the list algorithm (the commutant
  `𝕂` from the listed lifts, `mem_comm_iff`, `kAll_complete`, `length_kBas_le`; the tests
  `goodB_iff`, `inOm_iff`; the parameters `decVec_piL`) and its polynomial time;
* `W17Bal/Main.lean`, `W17Bal/Glue.lean`: the explicitly tested domain (`extI_ok`), emptiness when
  only the target lies in it (`emptyExt_ok`), and the dispatch (`balWith_ok`, `balWith_polyTime`);
* `W17Bal/Tup.lean`, `W17Bal/TupAlg.lean`, `W17Bal/TupPoly.lean`, `W17Bal/TupExit.lean`: the
  tuple tests (`tensor:affine-reduction`): the tuple algebras `⟨𝕂, T(ξ) N₀^{-1} : ξ ∈ S⟩` and the
  invariance of a failing triple under the action and the pairing submodule (`qpass_map_iff`,
  `tAlg_addJ`, `tAlg_act`, `tFail_act`, `tFail_addJ`), the list algorithm through
  `struct:algebra` and its correctness (`opBL_mul`, `tAlg_eq`, `passT_iff`, `tupB_iff`) and
  polynomial time (`tupA_polyTime`), and emptiness when exactly one tensor has a failing triple
  (`empty_pred`, `tupEmpty_ok`);
* `W17Bal/Zero.lean`, `W17Bal/ZeroCall.lean`: the case of zero quotient-value maps does not occur
  outside the domain (`tensor:affine-reduction`): `dim 𝕂` divides `d_j` (`finrank_comm_dvd`), the
  listed basis of `𝕂` has `dim 𝕂` vectors (`fK_eq`), `3 (d_j - f (a - ⌊a/32⌋)) < d_j`
  (`three_sub_needT_lt`), and every tensor outside the domain has a mark whose quotient values
  lie outside `𝕂` (`rank_le_of_ann`, `nz_of_not_om`, `nzA_of`);
* `W17Bal.bal_outside` (the inputs with source and target outside the domain) is proved from
  `W17Bal.bal_rest` (the inputs with the same result of the tuple tests), which is proved from the
  algorithmic sub-step `W17Bal.bal_vals` (those inputs, whose source and target have nonzero
  quotient-value maps: the bad-tuple family and the field-value maps, `tensor:affine-reduction`), so
  `W16Pair.balanced_alt` is proved modulo `W17Bal.bal_vals`.

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W17Bal in
#assert_proved rank_add_le' con_act good_unique cOf_add cOf_smul cOf_eq_sum con_piT piT_inJ
  exists_kappa conj_mem_comm om_act piT_act om_addJ piT_addJ idx_spec dig_spec slcN_unslcN
  unslcN_slcN slcN_shapeMat slcN_L slcN_insV unslcN_single irrOn_g mem_jSpan_iff setting_g
  decMat_resL decMat_matV mem_comm_iff kAll_mem length_kBas_le kAll_complete goodB_iff inOm_iff
  decMat_cL decVec_piL dom_gen empty_gen extI_ok emptyExt_ok balB_unique balWith_ok
  inOm_polyTime piL_polyTime balWith_polyTime

open GroupIso.W17Bal in
#assert_proved conjAH_injective qpass_map qpass_map_iff tAlg_le_addJ tAlg_addJ tFail_addJ
  kappa_unit tAlg_act tPass_act tFail_act dim_eq_of_setting op_unique sqM_cancel opBL_mul tAlg_eq
  passT_iff tupB_iff opBL_polyTime' passT_polyTime tupB_polyTime tupA_polyTime empty_pred tupA_eq
  emptyExt_of_post tupEmpty_ok outWith_polyTime

-- The balanced one-pair pattern, reduced to the inputs outside the explicitly tested domain.
#assert_proved_modulo GroupIso.W16Pair.balanced_alt [GroupIso.W17Bal.bal_outside]

-- The inputs outside the domain, reduced to those with the same result of the tuple tests.
#assert_proved_modulo GroupIso.W17Bal.bal_outside [GroupIso.W17Bal.bal_rest]
#assert_proved_modulo GroupIso.W16Pair.balanced_alt [GroupIso.W17Bal.bal_rest]

open GroupIso.W17Bal in
#assert_proved finrank_comm_dvd rank_le_of_ann nz_of_not_om fK_eq three_sub_needT_lt nzA_of

-- The inputs with the same result of the tuple tests, reduced to those whose source and target
-- have nonzero quotient-value maps.
#assert_proved_modulo GroupIso.W17Bal.bal_rest [GroupIso.W17Bal.bal_vals]
#assert_proved_modulo GroupIso.W17Bal.bal_outside [GroupIso.W17Bal.bal_vals]
#assert_proved_modulo GroupIso.W16Pair.balanced_alt [GroupIso.W17Bal.bal_vals]

end GroupIso.Verification
