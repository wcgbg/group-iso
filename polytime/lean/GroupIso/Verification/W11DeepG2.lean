import GroupIso.ThreeTensor.TTI2.Deep.G2.Final
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 11, key `DeepG2`: Step G2 of `tensor:algorithm` (`tensor:G2`) with
the exit property of `tensor:degree-two-exit` (proof of `tensor:degree-two-exit`), in
`GroupIso/ThreeTensor/TTI2/Deep/G2/`:

* `Pad`, `PadPres`: the presentation with catalogue `R_0 = V_k` (one summand) for an argument with
  an image of order at most `p^{β 2^j d}`, with every module of the call listed `2^j` times (the
  bounded case and the case of a classical component with `|S/Z(S)| ≤ T_cl`, `tensor:degree-two-exit`);
* `Center`: the order bound `|G_k| ≤ p^{5d} p^d |S/Z(S)|` for a classical component (the centre
  acts by scalars, `tensor:degree-two-exit`), and `|G_k| ≤ p^{c₀ d}` for a bounded block;
* `AltData`, `AltDefs`, `AltPoly`, `AltPerm`, `AltRep`, `AltLift`, `AltAlg`, `AltMat`, `Tens3`,
  `AltAbs`, `AltCoord`, `AltDec`, `AltRepA`, `AltValid`, `AltCatA`, `AltPres`, `AltStep`: the
  alternating case (`tensor:degree-two-exit`): the instance of `app:matrix-alternating-realization`
  and its validity, the explicit presentation `altInst` with the catalogue `F_p^a ⊗ F_p^m` and
  its polynomial time, the decoding of its lists, the subquotient presentation
  `N ≅ q^{-1}(N)/ker q` with `q = ε ⊗ 1 ⊗ 1` (validity and transporter), the catalogue
  conditions, and the completeness of the test (`alt_sound`, `alt_pres`);
* `Final`: the presentation part `g2pC`, the exit for one argument (`exit_arg`) and the final
  theorem `step_G2_pres`.
-/

namespace GroupIso.Verification

open GroupIso.W11DeepG2 in
-- `G2/Pad`, `G2/PadPres`: repeated modules and the presentation of a small image.
#assert_proved dupI_valid tr_dupI padI_valid tr_padI genMats_padI presP_spec dupI_polyTime
  padI_polyTime presP_polyTime bndP_polyTime

open GroupIso.W11DeepG2 in
-- `G2/Center`: the order of the image of a bounded block or of a classical component.
#assert_proved blockKer_bot_top card_le_of_bounded card_center_le card_le_of_classical

open GroupIso.W11DeepG2 in
-- `G2/Final`: the order test, the exit for one argument, polynomial time.
#assert_proved matK_H_eq lt_card_of_bndP card_le_of_bndP exit_arg g2pC_polyTime

open GroupIso.W11DeepG2 in
-- `G2/Alt*`, `G2/Tens3`: the alternating case, constructed.
#assert_proved realK_valid altInst_polyTime altp_polyTime altTest_of decFp_liftAt
  tmapN_tmapN tmapN_pos_comp exists_mul_eq_of_ker exists_decomp Sm_spec permMat_mul permMat_one
  permMat_mulVec sumMat_mul_permMat blockSub_isInternal map_permMat_blockSub decMat_rMatJ
  range_toGL psiK_gen

open GroupIso.W11DeepG2 in
-- `G2/AltAbs` to `G2/AltPres`: the correctness of the presentation of an alternating argument.
#assert_proved SubqOK.mem_N SubqOK.invariant SubqOK.cocycle_lift SubqOK.cocycle_down tr_subq
  exists_Kl Km_spec Km_inj Km_span decVec_liftZ Psp_alt Nsp_alt repOK_repA cJ_L cI_L qL_alt
  SgL_alt exists_E_perm subqOK_alt subq_of altBase_valid tr_altBase spanVecs_summL blk_internal
  blk_map blk_stab simpleSectionBound_of_sectionBound catA_ok card_mrange_le_relIndex
  altInst_pres

open GroupIso.W11DeepG2 in
-- `G2/AltStep`, `G2/Final`: Step G2 with the exit property.
#assert_proved alt_sound alt_pres step_G2_pres

end GroupIso.Verification
