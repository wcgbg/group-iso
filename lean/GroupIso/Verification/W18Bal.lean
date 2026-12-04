import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Bal`: the bad-tuple family and the field-value maps of the balanced
one-pair pattern of `tensor:affine-reduction`, `W17Bal.bal_vals`, in
`GroupIso/ThreeTensor/TTI2/Deep/W18Bal/`:

* `W18Bal/ZMath.lean`: when every triple of marks passes the test, the kernel of the field-value
  map modulo `𝕂` is the set `zSet` of marks with a scalar `c ∈ 𝕂`, `3 rank(T(ξ) - c N₀) < d_j`
  (a nonzero field value acts injectively on the annihilator, `phi_eq_zero_of_ker`,
  `phi_eq_of_good`, `good_of_phi`); it is a subspace (`zSet_add`, `zSet_smul`, `zSet_zero`,
  `span_zSet`; `tensor:compatible-field-quotients`), covariant under the action (`zSet_act`) and unchanged by the
  pairing submodule (`zSet_addJ`);
* `W18Bal/ZCall.lean`, `W18Bal/ZPoly.lean`: its computation from the scalar tests (`span_zL`,
  `z0_iff`), the covariance at the call (`zSet_sol`, `perp_sol`), the first case of
  `tensor:g7-field-value-exits`: a proper nonzero kernel gives emptiness or
  one coset of a proper subgroup by `transport:frames` (`kerOut_ok`), a kernel zero for exactly one
  tensor gives emptiness (`zEmpty_ok`), with polynomial time (`kerOut_polyTime`);
* `W18Bal/Glue.lean`: the dispatch (`valsWith_ok`, `valsWith_polyTime`);
* `W18Bal/BadCoord.lean`, `BadInst.lean`, `BadTrans.lean`, `BadCos.lean`, `BadPoly.lean`,
  `BadGlue.lean`: the bad-tuple family (`tensor:affine-reduction`): the degree-2 instance of the
  observations of a triple of marks with the invariant pairings `𝕂 N₀` as relations
  (`mem_PspB_iff`, `validB`, `transB_iff`), the candidate cosets and their correctness
  (`cosB_spec`, `cosB_len`, `cosB_polyTime`), the zero triple passes (`tPass_zero`), a nonzero
  mark is moved (`exists_move_dual`), and the outcome with its charge (`badI_ok`);
* `W18Bal.bal_bad` is proved modulo the elementary sub-step `W18Bal.bad_natSmall` (the progress of
  the children, `tensor:g7-centralizer-progress` with `tensor:field-quotient-alternative`(ii));
* `W18Bal/Frame.lean`, `Inj.lean`, `InjPoly.lean`, `InjGlue.lean`: the injective case of
  `tensor:g7-field-value-exits` from candidate actions on the marks of
  `V_i`: the coset of the elements with a given action (a degree-one comparison of a frame of
  marks, `validF`, `transF_iff`), the trivial evaluation presentation of `V_i` under its group
  (`trivPres`), Step G2 on the restricted comparison, `transport:union` (`candOut_spec`,
  `injOut_post`, `injI_ok`), with polynomial time (`injOut_polyTime`, `injWith_polyTime`);
* `W18Bal/FCov.lean`, `FCands.lean`, `FSys.lean`: the candidate actions on the marks of `V_i`
  (`tensor:g7-field-value-exits`): the transport of compatible systems by the conjugation of the tuple
  algebras with the pairing translations and the covariance `λ_y ∘ h = κ θ λ_x` modulo `𝕂`
  (`pull_le`, `compSys_pull`, `cov_abs`, `op_rel`), the injectivity modulo `𝕂` (`good_of_lam`),
  one linear system per pair `(θ, κ)` (`lamM_append`, `sum_mem_eps`, `candsG_spec`), with
  polynomial time (`candsG_polyTime`, `injCands_polyTime`);
* `W18Bal.inj_cands` is proved modulo the algorithmic sub-step `W18Bal.g7_field_sys` (the
  construction of the compatible field-value maps of `tensor:compatible-field-quotients`,
  `tensor:putting-field-values-one-field`, for the operators of the balanced pattern);
* `W18Bal.bal_inj` (the field-value maps modulo `𝕂` are injective for the source and the target,
  `tensor:affine-reduction` with `tensor:g7-field-value-exits`) is proved modulo `W18Bal.g7_field_sys`;
* `W17Bal.bal_vals` is proved modulo `W18Bal.bad_natSmall`, `W18Bal.g7_field_sys`, and
  `Deg2.transport_frames` and `transport:degree-two-evaluation`, which rest on the §6 sub-step
  `W11Cogen.twoEnvCover_alg_same`.

No new cited axiom (Step G2 uses the cited `sims71_succinctGens` and the restricted comparisons the
cited `sims71_membership`, both already among the axioms of `GroupIso.headline`).
-/

namespace GroupIso.Verification

open GroupIso.W18Bal in
#assert_proved phi_eq_zero_of_ker exists_inv rank_eq_of_mul phi_eq_of_good good_of_phi zSet_add
  zSet_smul zSet_zero span_zSet act_inv_act zSet_act zSet_addJ isEmpty_spanBasis span_zL z0_iff
  zSet_sol perp_sol charge_coreOf' kerOut_ok zEmpty_ok zL_polyTime z0_polyTime kerOut_polyTime
  valsWith_eq valsWith_polyTime altExt_ok zeroP_of valsWith_ok

open GroupIso.W18Bal in
#assert_proved flatM_polyTime getD_flatMap_range decFp_flatM vecB3_ext mkB_mulVec mtB_mulVec
  mkB_vB3 mtB_vB3 pair_act pair_act_iff obsL_dec pzL_dec mem_PspB_iff coset_iffB ch_mem_Psp
  psp_invB validB transB_iff length_triplesI cosB_len mapB_sol cosB_spec evalB_polyTime
  cosB_polyTime tPass_zero exists_move_dual failS_polyTime badWith_polyTime badI_ok

-- The bad-tuple family, reduced to the progress of its children. The degree-2 comparisons use
-- `transport:degree-two-evaluation`, which rests on the §6 sub-step
-- `W11Cogen.twoEnvCover_alg_same` (key Cogen).
#assert_proved_modulo GroupIso.W18Bal.bal_bad
  [GroupIso.W18Bal.bad_natSmall, GroupIso.W11Cogen.twoEnvCover_alg_same]

open GroupIso.W18Bal in
#assert_proved shapeDimF_succ shapeDimF mem_shapeF degree_shapeF length_vecN
  decVec_append_castAdd decVec_append_natAdd decVec_vecN vecF_ext mulF_iff instF_D wf_vecF validF
  transF_iff transOutSpec_mulOut trivPres inv_hom mark_one unitRows_getD trans_frame candOut_spec
  injOut_post shapeF_rep shapeFT_map vecF_eq instF_eq vecFL_polyTime shapeFT_polyTime
  instFT_polyTime instF_polyTime evalInstF_polyTime rCall_polyTime candOut_polyTime
  injOut_polyTime injWith_eq injWith_polyTime injI_ok

open GroupIso.W18Bal in
#assert_proved pull_le compSys_pull cov_abs op_rel good_of_lam length_normM lamM_append
  ringHom_smul sum_mem_eps candsG_spec normM_polyTime candsG_polyTime injCands_eq
  injCands_polyTime

-- The candidate actions on the marks of `V_i`, reduced to the construction of the compatible
-- field-value maps.
#assert_proved_modulo GroupIso.W18Bal.inj_cands [GroupIso.W18Bal.g7_field_sys]

-- The injective field-value maps. The degree-one comparisons and Step G2 use
-- `transport:degree-two-evaluation`.
#assert_proved_modulo GroupIso.W18Bal.bal_inj
  [GroupIso.W18Bal.g7_field_sys, GroupIso.W11Cogen.twoEnvCover_alg_same]

-- The bad-tuple family and the field-value maps, reduced to the progress of the children of the
-- bad-tuple family and the compatible field-value maps of the injective case. The subspace
-- transporter uses `Deg2.transport_frames`, which rests on the same §6 sub-step, as Step T4 does
-- (`Verification/W13T.lean`).
#assert_proved_modulo GroupIso.W17Bal.bal_vals
  [GroupIso.W18Bal.bad_natSmall, GroupIso.W18Bal.g7_field_sys,
    GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W16Pair.balanced_alt
  [GroupIso.W18Bal.bad_natSmall, GroupIso.W18Bal.g7_field_sys,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
