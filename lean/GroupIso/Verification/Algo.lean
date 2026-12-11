import GroupIso.Algo
import GroupIso.Verification.Audit

/-! Axiom audit for `GroupIso.Algo` (the algorithmic toolkit): every declaration recorded as
proved. -/

namespace GroupIso.Verification

open GroupIso.FpLA in
-- FpLinAlg/PolyTime.lean: the five operations and their components.
#assert_proved rank_polyTime kernel_polyTime solve_polyTime memSpan_polyTime spanBasis_polyTime
  subMul_eq inv_eq pivotIdx_eq reduce_size elimStep_size
  fmac_polyTime subMul_polyTime scale_polyTime inv_polyTime pivotIdx_polyTime reduce_polyTime
  elimStep_polyTime elim_polyTime entry_polyTime vecN_polyTime toFVec_polyTime augCol_polyTime
  elimCols_polyTime

-- Loops and linear recursion bounded by a unary budget (`Algo/Budget.lean`).
#assert_proved GroupIso.loopFuel_eq_iterate GroupIso.loopFuel_done_of_measure
  GroupIso.loopFuelWith_spec GroupIso.loopFuel_spec
  GroupIso.linRecFuel_eq_getD GroupIso.linRecOpt_eq_some_of_measure
  GroupIso.linRecFuel_eq_of_measure
  GroupIso.linRecFuelWith_spec GroupIso.linRecFuel_spec
  GroupIso.linRecFuel_example_sum GroupIso.loopFuel_example_dropZeros

-- `Algo/FpLinAlg/Spec.lean`: correctness of linear algebra over `F_p`.
#assert_proved GroupIso.FpLA.rank_eq GroupIso.FpLA.kernel_wellFormed
  GroupIso.FpLA.kernel_linearIndependent GroupIso.FpLA.kernel_span GroupIso.FpLA.solve_some
  GroupIso.FpLA.solve_eq_none_iff GroupIso.FpLA.memSpan_iff GroupIso.FpLA.spanBasis_wellFormed
  GroupIso.FpLA.spanBasis_linearIndependent GroupIso.FpLA.spanBasis_span

/-! ### Linear algebra over `F_q` (`Algo/FqLinAlg/`) -/

-- The five operations: correctness and polynomial time.
#assert_proved GroupIso.FqLA.memSpan_iff GroupIso.FqLA.spanBasis_span
  GroupIso.FqLA.spanBasis_linearIndependent GroupIso.FqLA.rank_eq GroupIso.FqLA.solve_some
  GroupIso.FqLA.solve_eq_none_iff GroupIso.FqLA.kernel_linearIndependent GroupIso.FqLA.kernel_span
  GroupIso.FqLA.memSpan_polyTime GroupIso.FqLA.spanBasis_polyTime GroupIso.FqLA.rank_polyTime
  GroupIso.FqLA.solve_polyTime GroupIso.FqLA.kernel_polyTime
  GroupIso.FqLA.memSpan_polyTime' GroupIso.FqLA.spanBasis_polyTime' GroupIso.FqLA.rank_polyTime'
  GroupIso.FqLA.solve_polyTime' GroupIso.FqLA.kernel_polyTime'

-- The defining polynomial and the power basis.
#assert_proved GroupIso.FieldPres.toPoly_coeff GroupIso.FieldPres.Valid.length_poly
  GroupIso.FieldPres.Valid.p_pos GroupIso.FieldPres.Valid.getD_poly_deg
  GroupIso.FieldPres.Valid.natDegree_toPoly GroupIso.FieldPres.Valid.monic_toPoly
  GroupIso.FqLA.powBasis_apply

-- Field elements: decoding, Horner's rule, reduction and coordinates.
#assert_proved GroupIso.FqLA.natCast_K GroupIso.FqLA.natCast_p GroupIso.FqLA.natCast_mod_p
  GroupIso.FqLA.dec_eq_sum_range GroupIso.FqLA.dec_nil GroupIso.FqLA.dec_cons
  GroupIso.FqLA.dec_replicate_append GroupIso.FqLA.length_hornerStep
  GroupIso.FqLA.lt_of_mem_hornerStep GroupIso.FqLA.root_pow_deg GroupIso.FqLA.dec_hornerStep
  GroupIso.FqLA.red_nil GroupIso.FqLA.red_cons GroupIso.FqLA.length_red
  GroupIso.FqLA.lt_of_mem_red GroupIso.FqLA.dec_red GroupIso.FqLA.coord_dec_of_length_le
  GroupIso.FqLA.coord_dec

-- Vectors over `F_q` as vectors over `F_p`.
#assert_proved GroupIso.FqLA.getD_map_range GroupIso.FqLA.flat_apply
  GroupIso.FqLA.flat_symm_apply GroupIso.FqLA.divNat_finProdFinEquiv
  GroupIso.FqLA.modNat_finProdFinEquiv GroupIso.FqLA.decFp_singleton
  GroupIso.FqLA.decVec_expandVec GroupIso.FqLA.decVec_shiftVec GroupIso.FqLA.decVec_collapse
  GroupIso.FqLA.decVec_normVec GroupIso.FqLA.wellFormed_normVec GroupIso.FqLA.wellFormed_collapse
  GroupIso.FqLA.decMat_expandMat GroupIso.FqLA.decMat_expandMat_mulVec

-- Spans and bases.
#assert_proved GroupIso.FqLA.spanVecs_cons GroupIso.FqLA.span_range_eq_spanVecs
  GroupIso.FqLA.spanVecs_spanGens GroupIso.FqLA.spanBasis_nil GroupIso.FqLA.spanBasis_cons
  GroupIso.FqLA.spanBasis_wellFormed GroupIso.FqLA.linearIndependent_cons_iff
  GroupIso.FqLA.span_cols GroupIso.FqLA.kernel_wellFormed

-- Polynomial time of the auxiliary functions.
#assert_proved GroupIso.FqLA.length_encList_unary_le GroupIso.FqLA.le_length_encList_unary
  GroupIso.FqLA.le_of_mem_hornerStep GroupIso.FqLA.foldl_hornerStep_bound
  GroupIso.FqLA.hornerStep_polyTime GroupIso.FqLA.red_polyTime GroupIso.FqLA.deg_polyTime
  GroupIso.FqLA.shiftVec_polyTime GroupIso.FqLA.normVec_polyTime
  GroupIso.FqLA.expandVec_polyTime GroupIso.FqLA.collapse_polyTime
  GroupIso.FqLA.spanGens_polyTime GroupIso.FqLA.expandMat_polyTime GroupIso.FqLA.cols_polyTime

-- Branching recursion as a table of subproblems (`Algo/BudgetTree.lean`).
#assert_proved GroupIso.memoTable_induction GroupIso.memoTableWith_spec GroupIso.memoTableWith_getD
  GroupIso.memoTable_example_digitSum

end GroupIso.Verification
