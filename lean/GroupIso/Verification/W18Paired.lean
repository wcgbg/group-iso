import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Paired`: the patterns with at least two paired pairs of
`tensor:affine-reduction`, with the explicitly tested domain of
`tensor:scalar-pairing-extraction` (`tensor:G7-proof`) for the projected operators of
`tensor:projected-pairing-contractions` (`tensor:G7-proof`), in
`GroupIso/ThreeTensor/TTI2/Deep/W18Paired/`:

* `W18Paired/Math.lean`: the defect `dim(X(W) + U) + codim W` (`rank_le_defect`,
  `defect_add_null`, `defect_conj`, `defect_smul`), the subspaces `U_ξ`, `W_ξ` of the insertions of
  the other pairs and their equivariance (`Uof_act`, `Wof_act`), the domain `Om2`, the uniqueness
  and linearity of the scalar parts (`good2_unique`, `cOf2_add`, `cOf2_smul`), the scalar pairing
  parameter `piT2` and its laws (`om2_act`, `piT2_act`, `om2_addJ`, `piT2_addJ`, `piT2_inJ`);
* `W18Paired/Bridge.lean`: the insertions at each argument, their invariance (`jZ_inv`,
  `jSl_act`), `J(Z)` in the pairing submodule with the other pairs (`inJ2_of_jSpan`) and the
  converse for the main part (`jSpan_of_inJ`);
* `W18Paired/Alg.lean`, `W18Paired/Spec.lean`, `W18Paired/Poly.lean`: the list algorithm (the
  listed defect by two rank computations, `defL_eq`; the tests `goodP_iff`, `inOmP_iff`; the
  parameters `decVec_piLP`) and its polynomial time;
* `W18Paired/Main.lean`, `W18Paired/Glue.lean`: the domain `Ω = ⋂_{B_i ≠ 0} Ω_i` and the map
  `π = Σ_{B_i ≠ 0} π_i` over all orientations (`domM_act`, `domM_add`, `piM_mem`, `inOmM_iff`,
  `decVec_piLM`), the explicitly tested domain (`extM_ok`), emptiness when only the target lies in
  it (`emptyM_ok`), and the dispatch (`pairedWith_ok`, `pairedWith_polyTime`);
* `W18Paired/TupMath.lean`: the projections `P_v` of the marks `v = (ξ, η)` onto `X_v` along
  `U_v` (`isProj_unique`, `exists_isProj`, `pv_comm`, `pv_null`), the projected tuple algebras
  `B_{T,𝒱} = alg(𝕂, P_v, P_v M P_v)` of `(tensor:g7-projected-algebras)` and their invariance under
  the pairing submodule and the action (`tAlgP_addJ`, `tAlgP_act`, `tFailP_addJ`, `tFailP_act`;
  `tensor:removing-pairing-terms-from-marked-contractions`, `tensor:affine-reduction`);
* `W18Paired/TupAlg.lean`, `W18Paired/TupPoly.lean`: the projected tuple tests as a list algorithm
  (`admP_iff`, `decMat_prjL`, `tAlgP_eq`, `passP_iff`, `tupP_iff`) and its polynomial time
  (`tupM_polyTime`);
* `W18Paired/TupExit.lean`, `W18Paired/Rest.lean`: emptiness when exactly one tensor has a failing
  triple (`tupMEmpty_ok`, `tensor:affine-reduction`), and `W18Paired.paired_rest` proved from it;
* `W18Paired/Kern.lean`, `W18Paired/KernPoly.lean`, `W18Paired/Vals.lean`: the marks with a scalar
  (`zSet2`) and their covariance (`zSet2_act`, `zSet2_addJ`, `finrank_zSet2_act`), the listed spans
  (`span_zL2`, `zD_eq`, `perp_sol2`), the first case of `tensor:g7-field-value-exits` (emptiness on a dimension mismatch, one coset of a proper subgroup for a proper
  nonzero span, `kerO_ok`), the dispatch over the orientations (`kerWith_ok`) and its polynomial
  time, and `W18Paired.paired_vals` proved from it;
* `W16Pair.paired_alt`, `W18Paired.paired_rest` and `W18Paired.paired_vals` are proved modulo the
  algorithmic sub-step `W18Paired.paired_core` (the inputs whose source and target lie outside
  `Ω`, have the same result of the projected tuple tests and have no exit of the marks with a
  scalar: the bad-tuple family and the injective field-value maps, `tensor:affine-reduction`) and,
  through `Deg2.transport_frames` in that exit, the §6 sub-step `W11Cogen.twoEnvCover_alg_same`
  (key Cogen), on which `headline` already depends through Step T4.

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W18Paired in
#assert_proved rank_le_defect defect_add_null defect_conj defect_smul act_mul act_one Uof_act
  Wof_act Uof_smul Wof_smul defect_zero_mark good2_unique cOf2_add cOf2_smul cOf2_eq_sum con_piT2
  piT2_inJ conj_good2 om2_act piT2_act good2_add om2_addJ piT2_addJ inJ2_neg

open GroupIso.W18Paired in
#assert_proved jZ_inv jSl_act inJ2_of_jSpan jSpan_of_inJ decMat_mulVec_eq_zero_iff
  rank_eq_finrank_spanVecs spanVecs_uGen wOf_eq_ker defL_eq goodP_iff inOmP_iff decMat_cLP
  decVec_piLP uGen_polyTime wKer_polyTime goodP_polyTime inOmP_polyTime piLP_polyTime

open GroupIso.W18Paired in
#assert_proved inJ_of_jZ domI_act domI_add piI_mem domM_act jSpan_split domM_add piM_mem inOmM_iff
  decVec_piLM domM_gen extM_ok emptyM_ok pairedWith_ok inOmM_polyTime piLM_polyTime
  pairedWith_polyTime

open GroupIso.W18Paired in
#assert_proved mat_ext_mulVec isProj_U isProj_X isProj_unique exists_isProj isProj_prj prj_eq
  isProj_conj isProj_pv pv_comm pv_null exists_op op_cancel tAlgP_le_addJ tAlgP_addJ tFailP_addJ
  stab_map Uv_act Wv_act Xv_act adm_act pv_act tAlgP_act_le tAlgP_act admV_act_iff tPassP_act
  tFailP_act

open GroupIso.W18Paired in
#assert_proved decMat_colsM colsM_mulVec_single colsM_mulVec_mem spanVecs_le_range_colsM
  decMat_colsM_append isProj_of_cols spanVecs_uGenV wv_eq_ker spanVecs_xGenV stabL_iff admP_iff
  decMat_prjL tAlgP_eq passP_iff tupOK_iff tupP_iff admP_polyTime' prjL_polyTime' dOp_polyTime'
  gensP_polyTime passP_polyTime tupOK_polyTime tupP_polyTime tupM_polyTime

open GroupIso.W18Paired in
#assert_proved empty_inv failM_act failM_add tupM_iff tupMEmpty_ok outWithM_polyTime

open GroupIso.W18Paired in
#assert_proved zSet2_act_mem zSet2_act finrank_zSet2_act zSet2_addJ_mem zSet2_addJ span_zL2 zD_eq
  jSl_inv zC_sol finrank_zC_act zC_add perp_sol2 charge_coreOf2 kerO_ok kerWith_ok zL2_polyTime
  zD_polyTime kerB_polyTime kerO_polyTime kerWith_polyTime

-- The patterns with at least two pairs, reduced to the inputs outside the explicitly tested
-- domain with the same result of the projected tuple tests and no exit of the marks with a
-- scalar. The subspace transporter of that exit uses `Deg2.transport_frames`, which rests on the
-- §6 sub-step `W11Cogen.twoEnvCover_alg_same` (key Cogen), as Step T4 does
-- (`Verification/W13T.lean`).
#assert_proved_modulo GroupIso.W18Paired.paired_vals
  [GroupIso.W18Paired.paired_core, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W18Paired.paired_rest
  [GroupIso.W18Paired.paired_core, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W16Pair.paired_alt
  [GroupIso.W18Paired.paired_core, GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
