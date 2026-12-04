import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 6, key MTC: the reduction of §4.2 (`linear:framework-reduction`) for
`GroupIso.MTC.Alg.matrix_tuple_coset` (`MTC/Alg/W6/`). The augmented equivalence step
(`W6MTC.frame_step`, by `struct:corner-isomorphism`) and the passage from the norm equation
`x^* x = h` in `F` to the congruence coset (`W6MTC.mtcAlg_spec`, `W6MTC.mtcAlg_polyTime`) are
proved, and so is the norm equation solver `W6MTC.norm_coset` (`thm:matrix-tuple-now`: the loop over
the radical layers, `J^{2n²+1} = 0`, and the run with `h = 1` for the generators of `U(F)`), from
`lem:semisimple-quotient` and the algorithmic sub-step `GroupIso.W6MTC.layer_step` (one layer,
`thm:matrix-tuple-now`). `matrix_tuple_coset`, hence `cor:form-tuples-char2`, `thm:matrix-tuple-now`,
`cor:q-form-tuples-char2-basic` and `thm:matrix-tuple-congruence`, now rest only on `layer_step`
and on `GroupIso.MTC.Leaves.starq_semisimple` (through `lem:semisimple-quotient`). -/

namespace GroupIso.Verification

-- The remaining sub-steps and the results of §4 that rest on them.
#assert_proved_modulo GroupIso.W6MTC.norm_coset
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.Alg.matrix_tuple_coset
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.cor_form_tuples_char2
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_now
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.cor_q_form_tuples_char2_basic
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]
#assert_proved_modulo GroupIso.MTC.thm_matrix_tuple_congruence
  [GroupIso.W6MTC.layer_step, GroupIso.MTC.Leaves.starq_semisimple]

open GroupIso.W6MTC in
-- A basis of `F` by linear algebra (`linear:framework-reduction`; `FBasis.lean`).
#assert_proved fBasisL_li fBasisL_span fBasisL_wf kerMatL_mulVec kerMatL_mulVec_eq_zero_iff
  forall_augT_iff toE_ofE ofE_toE decPair_vecToPair

open GroupIso.W6MTC in
-- The corner pair of the augmented equivalence (`linear:framework-reduction`; `Blocks.lean`).
#assert_proved augEquiv_of_pair pair_of_congruent eq_blk blk_mul blk_transpose blk_inj eE_mem

open GroupIso.W6MTC in
-- The augmented equivalence step (`linear:framework-reduction`; `Frame.lean`, `FramePolyTime.lean`).
#assert_proved frame_step frameAlg_spec frameAlg_polyTime recoverL_spec cornerI_valid
  eInst_validOver decMat_diagL FAlg_hatL eInst_polyTime fBasisL_polyTime

open GroupIso.W6MTC in
-- From the norm equation to the congruence coset (`linear:framework-reduction`, `thm:matrix-tuple-now`; `Glue.lean`).
#assert_proved norm_of_congruent congruent_of_norm aut_iff_unitary normInstOf_valid mtcAlg_spec
  mtcAlg_polyTime normInstOf_polyTime

open GroupIso.W6MTC in
-- The radical is nilpotent of index at most `2n² + 1` (`thm:matrix-tuple-now`; `Nil.lean`).
#assert_proved radF_pow_le_jac exists_radF_pow_eq_bot finrank_E radF_pow_eq_bot

open GroupIso.W6MTC in
-- The loop over the radical layers (`thm:matrix-tuple-now`, `linear:represented-algebra-outputs`; `Lift.lean`).
#assert_proved advance_semInv ssq_semInv stepL_iterate liftRun_semInv oneInst_valid JJ_pow_eq_bot
  normAlg_spec advance_polyTime advance_NF length_encState_le stateB_polyBounded liftRun_polyTime

end GroupIso.Verification
