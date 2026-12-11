import GroupIso.ThreeTensor.TTI2.Deep.G7P.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 15, key `Alt`:

* `GroupIso.W14G7P.g7_alt_paper` (the case analysis of `tensor:affine-reduction`, with the charges of the paper) is proved by `W15Alt.altOf` from two algorithmic
  sub-steps: `GroupIso.W15Alt.jz_presentation` (the controlled degree-`2` presentation of the
  comparisons inside `J(Z)`, from `tensor:affine-normalization`) and
  `GroupIso.W15Alt.pairing_alternatives` (the pairing alternatives of `tensor:affine-reduction`, up to
  the scalar pairing parameters).
* `GroupIso.W15Alt.jz_transporter` (the comparisons inside `J(Z)` are computable) is proved from
  `jz_presentation` and `transport:degree-two-evaluation`; the latter rests on the cogenerator
  sub-step `GroupIso.W14Cogen.factorEnvCover_alg` (key Cogen), which is therefore also listed.
* Proved: exit (i) of `tensor:affine-direct-exits`, the
  parameter comparison of `tensor:affine-parameter-separation` with its single proper-subgroup
  coset (`tensor:G7-proof`, `tensor:affine-reduction`), the completeness of the direct test (ii), and the
  polynomial-time certificates (`TTI2/Deep/W15Alt/`).
-/

namespace GroupIso.Verification

open GroupIso.W15Alt in
-- `Deep/W15Alt/Valid`, `Solve`: calls with new translations and points; the direct test (ii).
#assert_proved tinv_withPts cocycleOK_shift mem_tr_iff solC_ne_none

open GroupIso.W15Alt in
-- `Deep/W15Alt/ExitI`: exit (i) of `tensor:affine-direct-exits`.
#assert_proved decVec_deltaL wf_deltaL decVec_wVec wf_wVec decVec_zeroZ wf_zeroZ memSpan_jz
  deltaL_mem cocycleOK_callI tinv_callI tr_callI callI_lifts exitI_empty

open GroupIso.W15Alt in
-- `Deep/W15Alt/Param`: the parameter comparison of `tensor:affine-parameter-separation`.
#assert_proved decVec_norm tinv_callP callP_lifts tr_sub_callP stab_callP param_half paramOut_ok

open GroupIso.W15Alt in
-- `Deep/W15Alt/Glue`, `PolyTime`, `Jz`: the case analysis and its polynomial time.
#assert_proved grp_callI ansOut_ok altOf_spec qy_polyTime qN_polyTime deltaL_polyTime
  wVec_polyTime exitIB_polyTime wInB_polyTime withPts_eq_tT withPts_polyTime callI_polyTime
  callP_polyTime ansOut_polyTime paramOut_eq paramOut_polyTime altOf_polyTime
  transOutSpec_compress

-- `Deep/W15Alt/Jz`: the comparisons inside `J(Z)`, from their controlled presentation
-- (`transport:degree-two-evaluation` itself rests on the cogenerator sub-step
-- `W14Cogen.factorEnvCover_alg`, through the classical solver of `prop:deg2-classical`).
#assert_proved_modulo GroupIso.W15Alt.jz_transporter
  [GroupIso.W15Alt.jz_presentation, GroupIso.W14Cogen.factorEnvCover_alg]

-- `Deep/G7P/Main`: the case analysis of `tensor:affine-reduction`.
#assert_proved_modulo GroupIso.W14G7P.g7_alt_paper
  [GroupIso.W15Alt.jz_presentation, GroupIso.W15Alt.pairing_alternatives,
    GroupIso.W14Cogen.factorEnvCover_alg]

end GroupIso.Verification
