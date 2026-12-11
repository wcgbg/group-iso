import GroupIso.ThreeTensor.TTI2.Deep.T.T0
import GroupIso.ThreeTensor.TTI2.Deep.T.T0Type
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `T`: Steps T0 and T4 of `tensor:algorithm` (`tensor:T0`, `tensor:tensor-reductions`; `tensor:tensor-reduction`, proof of `tensor:tensor-details`), standalone in
`GroupIso/ThreeTensor/TTI2/Deep/T/`:

* Step T4 in polynomial time (`W12T.t4With_polyTime`, `T/T4Poly.lean`, from the work file of wave
  12) and as an algorithm (`W13T.t4_exists`, `T/T4Exists.lean`), with the canonical subspace through
  the cited [IQS18] (`Cited.iqs18_maxDeficiency`) and the subspace match of `transport:frames`;
  wave 12's correctness theorem `W12T.t4_spec` and its ingredients are recorded here as well;
* Step T0's permutation of the argument positions (`tensor:T0`): the rotated call
  (`T/Rot.lean`, `T/RotValid.lean`) is an input of the tensor reductions with the same group,
  transporter and action on the original spaces (`T/RotTransfer.lean`: `tIn_rotC`,
  `coreOK_of_rotC`), computed in polynomial time (`T/RotPoly.lean`); `reord_ok`: an algorithm
  correct when `dim A₁` is least gives one correct on every input;
* Steps T0 (permutation), T1 and T4 meet `W12Glue.TSpec` (`T/T0.lean`: `tSpec_route`,
  `tspec_route`), on the route of different types;
* Step T0's type comparison (`tensor:T0`, `T/T0Type.lean`): the equivariant maps
  `A₂ → A₃^*` are the invariant pairing `(V₂ ⊗ V₃)^D` of Step G6; an output is an equivariant
  bijection (`sameType_some`), and no output means different types when `A₂` is irreducible under
  `D` (`sameType_none`).

Not formalized: Steps T2 and T3. `t4_exists` and `tspec_route` use `Deg2.transport_frames`,
which rests on `transport:degree-two-evaluation` and hence on the remaining §6 sub-step
`W11Cogen.twoEnvCover_alg_same`. None of this is on the path of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W12T in
-- `T/T4`, `T/Canon`, `T/SubTr` (wave 12) and `T/T4Poly`: Step T4 and its polynomial time.
#assert_proved t4_spec canon_spec subTr_spec cMs_polyTime padM_polyTime mvR_polyTime
  xPerp_polyTime eB_polyTime coreOf_polyTime xB_polyTime t4With_polyTime canon_polyTime
  subTr_polyTime

open GroupIso.W13T in
-- `T/Rot`, `T/RotValid`: the rotated call is a valid comparison with the same transporter.
#assert_proved length_rotL getD_rotL_add rotI_H rotI_d0 rotI_d1 rotI_d2 rotI_d_add
  rotI_dims_length rotI_D rotS_eG rotS_injective rotS_zero rotIdx_eG eG_lt decVec_rotV mulVec_rotS
  rotRep_zero rotRep_one rotRep_two homOnGens_comp decMat_cast repOK_rotRep exists_cons3 rotL_cons3
  sum_rotL rotIdx_lt wf_rotV wf_unitV' rotI_P_bot rotI_N_top rotI_validFp dims3_of_tinv
  callOK_rotC rotC_init refDim_rotC0 refDim_rotC1 refDim_rotC2 origDim_rotC pOf_rotC grp_rotC
  tinv_rotC ordinary_rotC decVec_rotC_x decVec_rotC_y tr_rotC

open GroupIso.W13T in
-- `T/RotTransfer`, `T/RotPoly`: the rotated call is an input of the tensor reductions; `reord`.
#assert_proved rep_rotC rep_rotC' irredArg_rotC primArg_rotC origIdx_rotC rotRep_add_iff
  rotRep_three_iff origRep_rotC_iff argFactorAll_rotC gensK_rotI matK_rotI locK_rotI largeCl_rotC
  g5Paper_rotC tIn_rotC rotC_ne_zero rotC_x_ne_zero rotC_y_ne_zero exists_moved_of_half
  coreOK_of_rotC reord_ok rotL_polyTime rotIdx_polyTime rotV_polyTime rotI_eq rotIT_polyTime
  rotI_polyTime rotC_polyTime reord_polyTime

open GroupIso.W13T in
-- `T/T0`, `T/T0Type`: Steps T0 (permutation), T1, T4 meet `TSpec`; the type comparison.
#assert_proved t4_of_t1_bound core14_ok tSpec_route decMat_matOfV matOf_injective
  matOf_kron_mulVec mem_bSp_iff_mat sameType_some rank_of_inv sameType_none matOfV_polyTime
  nondegB_polyTime sameType_polyTime

-- `t4_exists` and `tspec_route` use `Deg2.transport_frames`, which rests on the remaining §6
-- sub-step `W11Cogen.twoEnvCover_alg_same` (key Cogen); everything else above is proved.
#assert_proved_modulo GroupIso.W13T.t4_exists [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W13T.tspec_route [GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
