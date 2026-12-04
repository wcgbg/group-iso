import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 7, key MTC: one radical layer of the lifting of §4.4 (`thm:matrix-tuple-now`), `GroupIso.W6MTC.layer_step`, is **proved** (`MTC/Alg/W7/`): from
`prop:affine-transporter-flag`, `Cited.sims71_succinctGens` and `GroupIso.W7MTC.layer_flag`
(`thm:matrix-tuple-now`, `lem:obstruction-space-structure`: bases of `J^i`, `J^{i+1}` and the invariant flag of
`lem:obstruction-space-structure`), which is itself proved from `Cited.ron90_quotient`
(`struct:algebra` on the restriction of scalars to `F_2`). Hence `norm_coset`,
`matrix_tuple_coset`, `cor:form-tuples-char2`, `thm:matrix-tuple-now`,
`cor:q-form-tuples-char2-basic` and `thm:matrix-tuple-congruence` rest only on
`GroupIso.MTC.Leaves.starq_semisimple` (through `lem:semisimple-quotient`).

`starq_semisimple` (`lem:semisimple-quotient`) is itself proved modulo the fixed-factor case
`GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`, `MTC/Leaves/W7/`): the involution in
coordinates and its orbits on the factors (`lem:semisimple-quotient`), the exchanged pairs from
`Cited.ron90_unitGenerators` (`lem:semisimple-quotient`, `starq_pair`, proved), and the combination of
the orbits (`lem:semisimple-quotient`). Hence all the results above rest only on `starq_fixed`, which is
itself proved (wave 8, through `GroupIso.W8MTC.normal_gens`, `lem:semisimple-quotient`; see
`W8MTC.lean`, where these results are asserted fully proved). -/

namespace GroupIso.Verification

-- The layer step, its flag, and the results of §4 that rest on them.
#assert_proved GroupIso.W7MTC.layer_flag GroupIso.W6MTC.layer_step
#assert_proved_modulo GroupIso.W6MTC.norm_coset [GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.Alg.matrix_tuple_coset [GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.cor_form_tuples_char2 [GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_now [GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.cor_q_form_tuples_char2_basic
  [GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_congruence
  [GroupIso.MTC.Leaves.starq_semisimple]

-- The semisimple step of `lem:semisimple-quotient` in coordinates, and the results of §4 above,
-- modulo the fixed-factor case.
#assert_proved GroupIso.W7MTC.starq_pair
#assert_proved_modulo GroupIso.MTC.Leaves.starq_semisimple [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.W6MTC.norm_coset [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.MTC.Alg.matrix_tuple_coset [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.MTC.cor_form_tuples_char2 [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_now [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.MTC.cor_q_form_tuples_char2_basic [GroupIso.W7MTC.starq_fixed]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_congruence [GroupIso.W7MTC.starq_fixed]

open GroupIso.W7MTC in
-- The involution in coordinates, its orbits, and the combination of the orbits
-- (`SQTau*.lean`, `SQOrbit.lean`, `SQGlue*.lean`).
#assert_proved decT_tauL tau_unique tau_eP_single tau_eP_piL piL_piL nzE_iff firstT_eq
  tauT_polyTime piT_polyTime uRestr_unitary tau_agree tau_eP_inv central_idem_apply
  orbRes_spec glueAlg_spec glueAlg_polyTime

open GroupIso.W7MTC in
-- The exchanged pairs (`SQPair*.lean`).
#assert_proved phiU_mul phiU_unitary eq_phiU phiU_apply_j' pair_solution pair_isUnit
  span_unitsL mem_EA algI_valid regRep_gL regRep_giL pairAlg_spec pairAlg_polyTime

open GroupIso.W7MTC in
-- The flag algorithm: correctness and polynomial time (`Flag*.lean`).
#assert_proved flagAlg_spec flagAlg_polyTime powL_polyTime spanP_radL spanP_powL spanP_redP
  spanP_prodsP spanP_imSL spanP_kerSL epsL_spec prim_of_pi cover_of_pi flagU_of_steps
  finrank_sup_span_le exists_cyclic_le ker_le_of_cover inv_span_sup_Im conj_mem_span_sup_Im

open GroupIso.W7MTC in
-- The algorithm of one layer: correctness and polynomial time (`Main.lean`, `LayerPolyTime.lean`).
#assert_proved layerAlg_spec layerAlg_polyTime atInst_polyTime finishT_polyTime
  LCtx.validFq LCtx.mem_Trans LCtx.yOf_spec LCtx.card_le LCtx.none_spec LCtx.exists_out
  LCtx.sol_spec LCtx.gensT_units LCtx.us_close LCtx.ker_mem LCtx.gen_close LCtx.linOK LCtx.cocOK
  LCtx.Qj_eq

open GroupIso.W7MTC in
-- The algebra of a radical layer (`Math.lean`, `thm:matrix-tuple-now`).
#assert_proved Layer'.cR_mul Layer'.cR_one_add Layer'.twist_one_add Layer'.cR_corr
  Layer'.sol_of_cR Layer'.cR_mem_I'_iff Layer'.cR_sub_mem_Im Layer'.one_add_ker
  Layer'.mem_Ker_of Layer'.prod_one_add_sub Layer'.exists_close

open GroupIso.W7MTC in
-- Coordinates on the obstruction space (`Coords.lean`, `Inst.lean`, `eq:Qi_def`).
#assert_proved ℓ_add ℓ_smul ℓ_eq_iff ℓ_twist Lmat_one Lmat_mul ℓ_cR_mul span_image_ℓ Cs_top
  Cs_lt finrank_Cs Cs_invariant coordOK decVec_lamQL spanVecs_map_pairToVec spanP_kerL

open GroupIso.W7MTC in
-- The list routines (`Decode.lean`).
#assert_proved decPair_addP decPair_mulP decPair_invP decPair_twL decPair_cRawL decPair_deltaL
  decVec_pairToVec decMat_blkL decPair_unblkL blkU_injective

end GroupIso.Verification
