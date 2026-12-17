import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Sys
import GroupIso.ThreeTensor.TTI2.Deep.T.T3Step
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `FMaps`: the construction of `tensor:compatible-field-quotients`
(`tensor:putting-field-values-one-field`) used by `tensor:ordinary-field-maps` (`tensor:T3-proof`), in
`GroupIso/ThreeTensor/TTI2/Deep/W18FMaps/`:

* `Alg.lean`: the list algorithm `fsAlg` (field quotients by `struct:algebra`, the field `𝕂` by
  successive tensor products, embeddings at recorded roots and their Frobenius conjugates, the
  greedy choice of the values);
* `Exist.lean`: existence of a compatible system (`exists_emb_omega`, gluing by
  `ThreeTensor.exists_compatible_family`; `exists_sys_omega`, linearity; `exists_sys_field`, in a
  given field over a given embedding of `𝔽`);
* `Greedy.lean`: the greedy values are a Frobenius twist of a compatible system (`greedy_crt`,
  generalised Chinese remainder theorem; `sys_twist`);
* `FieldSpec.lean`, `Bound.lean`, `Quot.lean`, `Tens.lean`: decoding of the field arithmetic,
  `lcm(1, …, n) ≤ 2^{8n}`, field factors of listed algebras, the tensor step and the field `𝕂`
  (`kField_spec`);
* `Call.lean`, `Data.lean`, `Test.lean`, `Main.lean`: the listed algebras at a call, their selected
  factors, the embedding tests, the greedy fold and the correctness of `fsAlg` (`fsAlg_spec`);
* `PolyArith.lean`, `PolyCall.lean`, `PolyFold.lean`, `PolyGreedy.lean`, `Poly.lean`: polynomial
  time of the field arithmetic, of the call-level pieces, of the fold constructing `𝕂` (states
  bounded by the invariant `KStInv`), of the embeddings, tests and greedy fold, and of the whole
  list algorithm (`fsAlg_polyTime`).

`W17FMaps.field_sys_alg` is fully proved from `fsAlg_spec` and the polynomial-time certificate
`fsAlg_polyTime`; hence `W14T23.t3_field_maps` (`tensor:ordinary-field-maps`) is fully proved.
No new cited axiom (`Cited.ron90_quotient` was already on the path of
`headline`).
-/

namespace GroupIso.Verification

open GroupIso.W18FMaps in
#assert_proved annKer_le_comp annKer_comp_inj annKer_eq_top exists_hom_same_ker exists_emb_omega
  exists_sys_omega eq_zero_of_isField exists_sys_field sys_twist greedy_crt evalR_map
  aeval_toPoly evalR_root tauY_dec eq_tauY dec_combE dec_evalE dec_frobE dec_frobIt decMat_regL
  kronM_mul decMat_kronL finrank_dvd_of_ringHom finrank_le_of_pow lcmUpto_le lcmUpto_le_budget
  exists_facH facH_basis first_factor finrank_le_of_annKer tens_dec tens_mem tens_E tens_mul
  tens_valid tens_step kInv_step kField_spec decMat_opX bX_E bX_valid selJ_spec jF_spec coordL_spec
  endD_isField fI_E fI_valid F_data needL_eq S_data red_eq_of_dec_eq eq_of_dec_eq rd_evalE
  frobK_pow_apply endD_hom_ext test_spec polysL_x1 polysL_y1 polysL_x2 polysL_y2 trD_single
  trD_pair gX_cases kData_spec eps_spec length_greedyFold greedy_spec lin_eq_sum fsAlg_spec
  evalE_polyTime frobE_polyTime frobIt_polyTime combStep_polyTime combE_polyTime regL_polyTime
  kronL_polyTime tensBasis_polyTime
  algInst_polyTime algInst_polyTime' bF_polyTime opX_polyTime bX_polyTime qX_polyTime qF_polyTime
  selJ_polyTime jX_polyTime gX_polyTime jF_polyTime entL_polyTime' degL_polyTime'
  tensBasis_polyTime' tensQ_polyTime' transE_polyTime newRoot_polyTime tensStep_polyTime
  length_combE foldl_mod_le' le_of_mem_combE tensStep_inv length_encList_le_mul length_encKSt_le
  kField_polyTime qy_polyTime coordL_polyTime piE_polyTime gXs_polyTime gXp_polyTime
  polysL_polyTime kData_polyTime kPoly_polyTime rootL_polyTime epsE_polyTime valE_polyTime
  extOK_polyTime candY_polyTime candX_polyTime pairOK_polyTime greedyStep_polyTime
  length_encFElt_valE length_encFElt_greedy_new greedy_polyTime fsAlg_polyTime

-- The construction of the compatible field-value systems of Step T3, fully proved, and with it
-- the field-value maps of Step T3 (`tensor:ordinary-field-maps`).
#assert_proved GroupIso.W17FMaps.field_sys_alg GroupIso.W14T23.t3_field_maps

end GroupIso.Verification
