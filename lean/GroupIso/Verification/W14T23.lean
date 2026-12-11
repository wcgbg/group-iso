import GroupIso.ThreeTensor.TTI2.Deep.T.T0Full
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 14, key `T23`: Step T0 with Steps T2 and T3 of `tensor:algorithm` (`tensor:tensor-reductions`; `tensor:tensor-reduction`, proof of `tensor:tensor-details`) and the charges of the outcomes of
the tensor reductions from `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), standalone in
`GroupIso/ThreeTensor/TTI2/Deep/T/`:

* `T/T23Defs.lean`: the contraction algebras `𝓑_S` (`𝔽 = End_D(A₂)`, `O(v) = ι^{-1} C_v(T)`),
  the test of Step T2 (`Passes`), the charges (`TupleCharge`, `Charge23`, `ChargeOut`,
  `T0Charge`) and the specification `T23OK` of Steps T2 and T3;
* `T/T0Full.lean`: Step T0 (permutation, type comparison) followed by Steps T1–T4 (`t0With`);
  `t0With_spec` (`W13Glue.T0Spec`), `t0With_charge` (`T0Charge`), `t0With_polyTime`; `A₂` is
  irreducible under `D` on the inputs of the tensor reductions (`irredD_of_tIn`), so different
  types mean that there is no equivariant bijection (`no_iota_of_tIn`); `t0_exists`;
* `T/T23Inst.lean`, `T/T23Cos.lean`, `T/T23Poly.lean`: the cosets of a failing triple of Step T2
  (the degree-2 instance of a triple, `valid6`, `trans6_iff`; `cosT2_spec`, `cosT2_len`,
  `cosT2_polyTime`);
* `T/T3Step.lean`, `T/T3Poly.lean`: Step T3 with the kernel of the field-value map read off the
  ranks: Step T3(c) (rejection or Step T4), Step T3(a) by `transport:frames`, Step T3(b) from the
  sub-step `t3b_step` (`t3With_ok`, `t3With_polyTime`);
* `T/T23.lean`: Steps T2 and T3 (`t23With_ok`, `t23_exists`), from the sub-steps `t2_test` and
  `t3b_step` (`t3_step` is proved from `t3b_step`).

`W14T23.t2_test` computes the test and `W14T23.t3b_step` handles Step T3(b). Their proofs are
audited in `Verification/W15T23.lean` and `Verification/W18FMaps.lean`.
-/

namespace GroupIso.Verification

open GroupIso.W14T23 in
-- `T/T23Inst`, `T/T23Cos`, `T/T23Poly`: the cosets of a failing triple.
#assert_proved blockSum_mulVec_castAdd blockSum_mulVec_natAdd kron1_mulVec kron2_mulVec
  vecZ_ext mulVecZ_inl mulVecZ_inr mulVecZ_sh decVec_append_e2Z decVec_append_sh2 valid6
  copy_iff of_cV vecZ_eq_iff trans6_iff length_allVecs_le length_triples triples_complete
  cosT2_len coset_iffT mapT_iff cosT2_spec inst6_eq vec6_polyTime inst6_polyTime
  evalInst6_polyTime triples_polyTime ansT2_polyTime cosT2_polyTime

open GroupIso.W14T23 in
-- `T/T23`, `T/T3Step`, `T/T0Full`: the glue of Steps T0, T2 and T3 and the charges.
#assert_proved t23With_ok t23With_polyTime failTr_polyTime nzTr_iff length_of_mem_allVecs
  lowB_iff span_wL wL_all_iff lowSet_cov lowSet_map coreOf_len lowB_polyTime wL_polyTime
  reord_eq permC_of_le tIn_permC le_permC permC_eq permC_x_ne_zero permC_y_ne_zero
  t1With_len irredD_of_tIn no_iota_of_tIn d12_of_same

-- Step T4 (`W13Glue.t4A`) and Step T3(a) use `Deg2.transport_frames`, which rests on the
-- remaining §6 sub-step through `W11Cogen.twoEnvCover_alg_same`.
#assert_proved_modulo GroupIso.W14T23.t4OK_t4A [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t4A_len [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.core23_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.core23_ok [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.coreT0_ok [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t0With_spec [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t0With_charge [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.coreT0_charge [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t0With_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.coreT0_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t3With_ok [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t3With_polyTime [GroupIso.W11Cogen.twoEnvCover_alg_same]

-- The targets, reduced to the sub-steps `t2_test` (Step T2's test) and `t3b_step` (Step T3(b)).
#assert_proved_modulo GroupIso.W14T23.t3_step [GroupIso.W14T23.t3b_step,
  GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t23_exists [GroupIso.W14T23.t2_test,
  GroupIso.W14T23.t3b_step, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W14T23.t0_exists [GroupIso.W14T23.t2_test,
  GroupIso.W14T23.t3b_step, GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
