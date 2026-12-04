import GroupIso.Deg2.W5Cl.OddMTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 8, key ClOdd: the odd-characteristic semisimple step
`GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`, with the reduction of `sec:matrix-tuple-congruence` and the factor
bound of `linear:represented-algebra-outputs`).

`ssq_odd` is proved (`W8ClOdd.oddSSQ`, `MTC/Leaves/W8ClOdd/`) from `struct:algebra`
(`GroupIso.Cited.ron90_quotient` for the matrix factors of `F/J`, and
`GroupIso.Cited.ron90_unitGenerators` for the exchanged pairs, `lem:semisimple-quotient`, `linear:represented-algebra-outputs`) and
Witt's theorem (`GroupIso.Cited.taylor92_witt_extension`, [Taylor92, Thm 7.4], for the fixed
factors): the involution in the coordinates of `F/J` and the lift to `F` (`ssqStep_spec_g`), the
orbits of the involution and their combination (`glueAlg_spec_g`), the exchanged pairs
(`starq_pair_g`), all stated for any prime `p` (`SValid`), the unary budget `budget²` padded into
the instance (`padQ`), which bounds `|K_j|^{a_j}` by the factor bound `a_j [K_j : F_p] ≤ 2n`
(`factor_bound`), and the fixed factors `starq_fixed_odd` (`linear:represented-algebra-outputs`): the matrix `D`
of the involution (`dL_spec`) and the isometries of `ε`-Hermitian forms by enumeration
(`formL_spec`, complete by Witt's theorem). -/

namespace GroupIso.Verification

-- The target, its fixed-factor case, and the matrix tuple congruence over `F_p`.
#assert_proved GroupIso.W7ClOdd.ssq_odd GroupIso.W8ClOdd.starq_fixed_odd
  GroupIso.W7ClOdd.norm_coset_odd GroupIso.W5Cl.matrix_tuple_coset_odd

open GroupIso.W8ClOdd in
-- Witt's theorem in matrix form and the column search (`Witt.lean`, `Greedy.lean`).
#assert_proved sesq_mulVec mat_eq_of_dot gram_apply witt_core witt_sesq col_mul gramOK_snoc sound
  isUnit_of_gram cand_of_ext ext_snoc closure_of_chain

open GroupIso.W8ClOdd in
-- The isometry enumeration, its correctness and running time (`FormAlg.lean`, `FormSpec.lean`,
-- `FormPolyTime.lean`).
#assert_proved decVec_sgV dec_sfL eqE_iff okL_iff mem_vecsL decMat_matOfCols fold_sound
  fold_complete searchL_sound searchL_complete isoL_spec candL_spec gensL_spec formL_spec
  stepL_polyTime length_stepL_le chosenL_polyTime searchL_polyTime isoL_polyTime candL_polyTime
  gensL_polyTime formL_polyTime

open GroupIso.W8ClOdd in
-- The involution and the matrix `D` on a fixed factor, and the fixed-factor algorithm
-- (`FormMath.lean`, `Factor.lean`, `FixedAlg.lean`, `FixedSpec.lean`, `FixedPolyTime.lean`).
#assert_proved candD_sol exists_candD_ne isUnit_of_sol conjT_eq_smul phi_mul_iff conjT_mul_smul
  tau_single tauJ_invol tau_apply_self tau_embJ_apply_ne sigL_spec d0L_spec dL_spec
  fixedOddAlg_spec dL_polyTime formJ_polyTime fixedOddAlg_polyTime

open GroupIso.W8ClOdd in
-- The padding, the orbit glue in odd characteristic and the assembled algorithm
-- (`MTC/Leaves/W8ClOdd/SValid.lean`, `Pad.lean`, `Core.lean`, `Step.lean`).
#assert_proved SValid.of_valid getD_append_replicate length_padQ_gens decT_padQ invOK_padQ_iff
  svalid_padQ spec_of_padQ replicate_nil_polyTime padTuple_polyTime padQ_polyTime starq_pair_g
  oddCore_polyTime oddCore_spec stepB_polyTime toSSQ_polyTime budget_polyTime oddSSQ_polyTime
  length_starsOf oddSSQ_spec

open GroupIso.W8ClOdd in
-- The factor bound (`linear:represented-algebra-outputs`; `MTC/Leaves/W8ClOdd/Bound.lean`).
#assert_proved finrank_K exists_minpoly_natDegree algebraMap_surjective exists_aeval_E
  map_sum_pow factor_bound

open GroupIso.W7MTC in
-- The orbit glue of the semisimple step, restated for any prime `p` (`MTC/Leaves/W7/`).
#assert_proved decT_tauL_g tau_unique_g field_valid_g central_idem_apply_g one_ne_zero_apply_g
  tau_eP_single_g tau_eP_piL_g piL_piL_g tau_eP_inv_g piL_lt_g rep_piL_g rep_le_piL_g
  tau_eP_rep_g mem_orb_iff_g orbRes_spec_g glueAlg_spec_g pairAlg_spec_g

-- The semisimple step from the computation in coordinates, for any prime `p`.
#assert_proved GroupIso.MTC.Leaves.ssqStep_spec_g

end GroupIso.Verification
