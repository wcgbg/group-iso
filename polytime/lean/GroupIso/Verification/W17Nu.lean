import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Nu`:

* `GroupIso.ThreeTensor.W3Deep.g7_nu_run` (the charges `W14Run.NuRun` of the candidate lists of
  Steps G6, G7, T0–T4 along a segment; `tensor:g7-image-budget`, `tensor:tensor-details`) is proved, by the case
  analysis of the lists of Steps G7 and T0–T4, from:
  * `GroupIso.W17Nu.g7In_run` (proved modulo `W16RunFacts.kerComm_local` and the §6 sub-step
    `W16Cogen.factorEnvCover_typed` reached through Step T4, as for `g7_run_facts`): the calls of a
    run with lists are inputs of Step G7;
  * `GroupIso.W17Nu.nu_eq_nuSel` (proved): `W14Run.nu = W14G7P.nuSel` on the inputs of Step G7
    (`TTI2/Deep/W17Nu/Bridge.lean`, with the Jordan–Hölder argument of `TTI2/Deep/W17Nu/Types.lean`);
  * three algorithmic sub-steps of the path argument of `tensor:g7-image-budget`:
    `GroupIso.W17Nu.seg_types` (`tensor:g7-image-budget`, with `tensor:g7-centralizer-progress`:
    the types only merge and `nuSel` does not increase from a child to a later list),
    `GroupIso.W17Nu.tuple_final` (`tensor:g7-image-budget`, `tensor:field-quotient-alternative`(ii): no list lies below a tuple choice) and `GroupIso.W17Nu.t1_progress` (`tensor:what-matching-contraction-operators-forces`, `tensor:g7-offdiagonal-progress`: the loss in `nuSel` of Step T1).
* No statement of a paper result or of a consumer changed; no new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W17Nu in
-- `Deep/W17Nu/Basic`: paths below a leaf, the frame of a call.
#assert_proved segPath_leaf loc_none_of_zeroB fibT_zeroB fibT_book nuSel_sameFrame nu_sameFrame
  minDim_sameFrame pOf_sameFrame nuSel_plQ

open GroupIso.W17Nu in
-- `Deep/W17Nu/Types`: distinct simple constituents of a direct sum of simple modules.
#assert_proved isoSQ_id isoSQ_trans exists_inv_lift isoSQ_symm finrank_eq_of_isoSQ
  isoSQ_of_simpleSQ exists_repsO typeSum_eq Decomp.top Decomp.disj Decomp.simpleSub
  Decomp.nontriv Decomp.iso_iff Decomp.typeSum_eq

open GroupIso.W17Nu in
-- `Deep/W17Nu/Bridge`: the two forms of `ν` agree on the calls reaching Step G6.
#assert_proved blkP_ιK blkP_ιK_ne sum_ιK_blkP dualP_dot sum_dualE_dualP occDecomp blkP_rhoJ
  occ_equivariant dual_irr liftGroup_le_GJ nu_eq_nuSel_of

-- `Deep/Steps`: the bridge on the inputs of Step G7.
#assert_proved GroupIso.W17Nu.nu_eq_nuSel

-- `Deep/Steps`: the inputs of Step G7 along the run.
#assert_proved_modulo GroupIso.W17Nu.g7In_run
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

-- `g7_nu_run`, reduced to the three algorithmic sub-steps (and, through `g7In_run`, to
-- `kerComm_local` and the §6 sub-step `factorEnvCover_typed`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_nu_run
  [GroupIso.W17Nu.seg_types, GroupIso.W17Nu.tuple_final, GroupIso.W17Nu.t1_progress,
    GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

end GroupIso.Verification
