import GroupIso.ThreeTensor.TTI2.Deep.T.Main
import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 11, key `DeepT`: the tensor reductions of `tensor:algorithm` (`tensor:tensor-reductions`, `tensor:tensor-reduction`, proof of `tensor:tensor-details`), standalone in
`GroupIso/ThreeTensor/TTI2/Deep/T/`:

* the local step from an outcome of Steps T0–T4 (`GroupIso.W11DeepT.tStep`, `fibT`): the answer for
  zero tensors (`tensor:tensor-reductions`), and for candidate cosets the restricted comparisons
  `(tensor:restricted-call)` with the original spaces listed and trivial fibres
  (`(tensor:union-return)`); correct, keeping the bookkeeping, with the progress of `G5Shape`
  (`tStep_spec`), polynomial-time (`tStep_polyTime`);
* a proper image on the original spaces has at most half the order (`two_mul_imgCard_le`,
  `tensor:tensor-reduction`);
* Step T1 (`tensor:T1`, `tensor:ordinary-contraction`, `tensor:T1-proof`): the rank test, the
  rejection, and the candidate cosets of a marked contraction from
  `transport:degree-two-evaluation` (`t1_spec`, `t1With_polyTime`, `t1_exists`), with its
  hypotheses from irreducibility (`noFixed_of_irred`) and for calls listing only their arguments
  (`argFactor_of_three`).

`t1_exists` instantiates `t1_spec` with the algorithm of `Deg2.transport_degree_two_evaluation`,
which rests on the remaining sub-step `W9Cogen.twoEnvCover_alg_sq`. These are not on the path of
`GroupIso.headline` (the coordinator glues them into the remaining
sub-step of Steps G7 and T0–T4). The `example`s check that the unfolded progress conclusions are
`W3Deep.G5Shape`.
-/

namespace GroupIso.Verification

open GroupIso.W11DeepT in
-- `T/Aug`, `T/Plan`, `T/PolyPlan`: the restricted comparisons of a family of candidate cosets.
#assert_proved augI_d grp_augC pOf_augC hinvI triI Tm_id phi_inj augI_valid tinv_augC
  callOK_augC tr_augC carries_augC zeroN_fibT callOK_fibT tinv_fibT tr_fibT qT_book pOf_qT grp_qT
  qT_d tinv_qT tr_qT carries_qT rep_mem gs_le gs_perms locT_nil locT_cons planT_getD getD_mem
  locT_correct locT_keep locT_shape augI_polyTime qT_polyTime planT_polyTime locT_eq locT_polyTime
  fibT_polyTime

open GroupIso.W11DeepT in
-- `T/Index`, `T/Zero`, `T/Step`: half order, zero tensors, the local step of the tensor reductions.
#assert_proved imgCard_eq two_mul_imgCard_le proper_of_args ch_eq_zero trans_ordinary vzB_iff
  wf_x wf_y zeroT_spec zeroT_none locOf_spec tStep_spec locOf_polyTime vzB_polyTime
  zeroT_polyTime tStep_polyTime

open GroupIso.W11DeepT in
-- `T/Contr`, `T/Inst2`: contractions and the degree-2 instance of a marked contraction.
#assert_proved contr_add_left contr_zero_left contr_cov rank_contr_cov decFp_getD cEnt_dec
  decMat_cM decVec_cV shapeDim2 shapeDim2' e2_inl_val e2_inr_val e2_injective blockSum_cast_nat
  blockSum_nat_cast blockSum_natAdd shapeMat2_inl_inl shapeMat2_inl_inr shapeMat2_inr_inl
  shapeMat2_inr_inr mulVec2_inl mulVec2_inr inst2_d inst2_D length_cEnt_lt wf_vec2 decVec_zeroV
  catalogueOK_cat0 valid2 vec2_inl vec2_inr vec2_cV_inr vec2_ext trans2_iff

open GroupIso.W11DeepT in
-- `T/T1`, `T/PolyT1`, `T/Main`: Step T1.
#assert_proved inv_rho actA_eq actA_mul actA_one actA_inj actC_mul actC_one actC_inj coset_iff
  rkB_iff isUnit_det_rho rank_actC contr_actA firstMark_isSome castL_decVec trans_root cosT1_ok
  pass_iff_of_tr t1_spec argFactor_of_three noFixed_of_irred cEnt_polyTime cEnt_polyTime'
  cV_polyTime cM_polyTime inst2_eq zeroV_polyTime vec2_polyTime nn_polyTime cList_polyTime
  xv_polyTime inst2T_polyTime inst2_polyTime evalInst2_polyTime marks_polyTime rkB_polyTime
  firstMark_polyTime ansT1_polyTime cosT1_polyTime t1With_polyTime

-- `t1_exists` uses `Deg2.transport_degree_two_evaluation`, which rests on the remaining §6
-- sub-step `W9Cogen.twoEnvCover_alg_sq` (key Cogen); everything else above is proved.
#assert_proved_modulo GroupIso.W11DeepT.t1_exists [GroupIso.W9Cogen.twoEnvCover_alg_sq]

/-- The progress conclusion of `locT_shape` is `W3Deep.G5Shape`. -/
example {R : GroupIso.ThreeTensor.TTI.TRoot} {f : GroupIso.Deg2.Alg.CallSt}
    {us gs : List (List ℕ)} (hf : GroupIso.ThreeTensor.TTI2.TInv R f)
    (hc : GroupIso.W11DeepT.CoverOK R f us gs)
    (hhalf : 2 * GroupIso.ThreeTensor.W3Deep.imgCard R f (genGroup R.m gs) ≤
      GroupIso.ThreeTensor.W3Deep.origCard R f)
    {g : GroupIso.Deg2.Alg.CallSt → GroupIso.ThreeTensor.TTI.TLoc}
    (hg : g f = GroupIso.W11DeepT.locT f us gs) :
    GroupIso.ThreeTensor.W3Deep.G5Shape R g GroupIso.W11DeepT.fibT f :=
  GroupIso.W11DeepT.locT_shape hf hc hhalf hg

/-- The progress conclusion of `tStep_spec` is `W3Deep.G5Shape`. -/
example {R : GroupIso.ThreeTensor.TTI.TRoot} {f : GroupIso.Deg2.Alg.CallSt}
    {core : GroupIso.Deg2.Alg.CallSt → GroupIso.W11DeepT.TCore}
    (hf : GroupIso.ThreeTensor.TTI2.TInv R f) (hi : GroupIso.ThreeTensor.TTI2.Initialized f)
    (hord : GroupIso.W11DeepT.Ordinary f)
    (hcore : decVec (decFp (GroupIso.Deg2.Alg.pOf f)) f.1.D f.1.x ≠ 0 →
      decVec (decFp (GroupIso.Deg2.Alg.pOf f)) f.1.D f.1.y ≠ 0 →
      GroupIso.W11DeepT.CoreOK R f (core f)) :
    GroupIso.ThreeTensor.W3Deep.G5Shape R (GroupIso.W11DeepT.tStep core) GroupIso.W11DeepT.fibT f :=
  (GroupIso.W11DeepT.tStep_spec hf hi hord hcore).2.2

end GroupIso.Verification
