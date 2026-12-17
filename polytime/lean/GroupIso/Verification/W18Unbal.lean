import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Pieces
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Unbal` (the remaining parts of `tensor:g7-unbalanced-pairing`,
`tensor:paired-pair-larger-unpaired-argument`):

* `GroupIso.W17Unbal.pair_field_dim` (`tensor:paired-pair-larger-unpaired-argument`, `tensor:g7-unbalanced-pairing`, `tensor:writing-pairing-maps-coordinates`) is proved:
  the large classical component of `X` acts through the selected product (`W18Unbal.cont_D`, from
  the proof of `W13Cover.arg_D`) and commutes with its commutant field `𝔽`, and the matrices
  commuting with a division subalgebra of order `p^f` number at most `p^{b a}`, `b = f a`
  (`W18Unbal.card_comm_le`); hence `pair_dims` is proved.
* `GroupIso.W17Unbal.high_rank_family` (case (iii), `tensor:g7-unbalanced-pairing`, proof of `tensor:g7-unbalanced-pairing`) is
  proved by the algorithm `W18Unbal.hrWith` (`TTI2/Deep/W18Unbal/`: the projection along the
  `𝔽`-line and the compressed contraction, its covariance `obs_cov`, the degree-2 comparisons,
  the correctness `hr_ok`, the count `hr_count`, the polynomial-time certificate
  `hrWith_polyTime`, and the loss in `ν` of its cosets `hr_nu_charge`,
  `tensor:g7-offdiagonal-progress`), modulo only the degree-2 algorithm
  `Deg2.transport_degree_two_evaluation` (which rests on §6 sub-steps of key Cogen, as Step T1
  does).
* `GroupIso.W18Unbal.hr_nu_charge` is proved (`TTI2/Deep/W18Unbal/Nu.lean`): the group of the
  cosets fixes the compressed contraction (`cosU_stab`), whose rank is at least the compressed
  rank (`rank_proj_ge`, `Rank.lean`); the dual of `V_l` and `V_k` have different types since the
  pair `{k, l}` is unpaired (`no_pair_iso`); and `nuSel_qT_le_g` (`NuBound.lean`) is the bound
  `W18Nu.nuSel_qT_le` of key Nu under the hypotheses `GIn` that hold at the comparison of Step G7
  (which has translations in `J(Z)`, so is not an input `W12Glue.TIn` of the tensor reductions).
  This branch merges `w18-nu` (commit `9d8bf699`) for `TTI2/Deep/W18Nu/`.
-/

namespace GroupIso.Verification

-- `Deep/W18Unbal/Card`, `Cont`: the dimension of the invariant pairings.
#assert_proved GroupIso.W18Unbal.card_comm_le GroupIso.W18Unbal.cont_D
  GroupIso.W17Unbal.pair_field_dim GroupIso.W17Unbal.pair_dims

open GroupIso.W18Unbal in
-- `Deep/W18Unbal/Proj`: the projection along an `𝔽`-line.
#assert_proved exists_comm_mul exists_comm_inv pair_kill line_cov proj_cov qw_unit

open GroupIso.W18Unbal in
-- `Deep/W18Unbal/Dec`, `Inst`, `Basis`: decoding, the degree-2 instance, the listed basis.
#assert_proved vel_nRow decMat_nMat decVec_nVec decMat_aMat decMat_zMat decMat_pMat decMat_projL
  decFp_oVec shapeDimU shapeDimU' shapeMatU instU_D validU transU_iff etaF_mem nB_mem nB_li nB_span
  pair_inv qmat_eq partA_pairV partM_pairV

open GroupIso.W18Unbal in
-- `Deep/W18Unbal/Cov`, `Act`, `Spec`, `HrSpec`: covariance and correctness.
#assert_proved mulVec_eq_sum' final_alg conj_comm xVs_spec qw_unit_call obs_cov actX_eq actX_mul
  actX_one actX_inj actY_mul actY_one actY_inj cosetU_iff noFixedAt con_cov_call wf_pairV
  exists_dot_of_row irrOn_all cosU_ok cast_dotP_qM firstPair_some hr_ok length_pairsK hr_count

open GroupIso.W18Unbal in
-- `Deep/W18Unbal/PolyA`, `PolyB`: polynomial time.
#assert_proved nRow_polyTime nVec_polyTime nMat_polyTime xV_polyTime xVs_polyTime wRow_polyTime
  aMat_polyTime zMat_polyTime pMat_eq pMat_polyTime projL_polyTime oVec_polyTime instU_eq
  nnU_polyTime instUT_polyTime evalU_polyTime pairsK_polyTime obsK_polyTime pairV_polyTime
  okPair_polyTime firstPair_polyTime ansU_polyTime cosU_polyTime hrK_polyTime hrWith_polyTime

open GroupIso.W18Unbal in
-- `Deep/W18Unbal/NuBound`, `Rank`, `Nu`: the loss in `ν` of the cosets.
#assert_proved gIn_tCall arg_D_g occ_irr_g sameType_derived_g occ_opc_g Dh_triv_g notSame_of_g
  nu_eq_nuSel_g nuSel_qT_le_g rank_proj_ge cosU_stab hr_child stab_conv' pairSp_zero no_pair_iso
  hr_bound hr_nu_charge

-- `Deep/W17Unbal/Steps`: the high-rank marked family, modulo the degree-2 algorithm of §7.
#assert_proved_modulo GroupIso.W17Unbal.high_rank_family
  [GroupIso.Deg2.transport_degree_two_evaluation]

-- `tensor:g7-unbalanced-pairing` (`W16Pair.unbalanced_alt`) now rests only on the degree-2 and
-- frame algorithms of §7 (with their §6 sub-steps).
#assert_proved_modulo GroupIso.W16Pair.unbalanced_alt
  [GroupIso.Deg2.transport_degree_two_evaluation, GroupIso.Deg2.transport_frames]

end GroupIso.Verification
