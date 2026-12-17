import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Nu`:

* `GroupIso.W17Nu.t1_progress` (the loss in `ν` of a high-rank contraction of Step T1;
  `tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`, for the observation of Step T1,
  `tensor:T1`; its charge in `tensor:g7-image-budget`) is proved, as
  `GroupIso.W18Nu.t1_progress_of` (`TTI2/Deep/W18Nu/`), from:
  * `W18Nu.nuSel_qT_le` (`TTI2/Deep/W18Nu/Bound.lean`): at a restricted comparison keeping an
    equivariant map `ψ` between two occurrences of different types, `ν' + rank ψ ≤ ν`
    (`tensor:g7-offdiagonal-progress`), by the Jordan–Hölder count of `TTI2/Deep/W18Nu/JH.lean`, the
    perfectness of the selected product modulo `O_p` (`TTI2/Deep/W18Nu/Perf.lean`,
    `thm:large-component`(2)–(3)), the triviality of `O_p` on simple subquotients, and the
    invariance of the old isomorphisms under the second derived subgroup
    (`TTI2/Deep/W18Nu/Kappa.lean`: Schur, Wedderburn, cyclic Galois groups of finite fields);
  * the specification of Step T1 (`W11DeepT.t1_spec`; the stabilizer `cosT1_stab`), the type
    comparison of Step T0 (`W13T.sameType_none`) and the permutation of the positions
    (`W13T.coreOK_of_rotC`, `W13T.repOK_rotRep`).
* Remaining sub-steps of `g7_nu_run` in this key: `GroupIso.W17Nu.seg_types` and
  `GroupIso.W17Nu.tuple_final` (unchanged).
* No statement of a paper result or of a consumer changed; no new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W18Nu in
-- `Deep/W18Nu/JH`: Jordan–Hölder counting of distinct simple constituents.
#assert_proved SSQ.of_simpleSQ SSQ.inf SSQ.sup count count_le localize SSQ.map finrank_biSup_le
  exists_repT sum_le_of_decomp pgroup_triv typeSum_le_of_sub

open GroupIso.W18Nu in
-- `Deep/W18Nu/Kappa`, `Deep/W18Nu/Perf`: intertwiners and the second derived subgroup;
-- the selected classical product is perfect modulo `O_p`.
#assert_proved kappa map_subtype_top' map_derived_two map_derived_one perfect_mod sup_perfect
  opc_conj opc_le isPGroup_opc selD_perf Dh_perf

open GroupIso.W18Nu in
-- `Deep/W18Nu/Occ`, `Deep/W18Nu/Child`, `Deep/W18Nu/Bound`: occurrences, restricted comparisons,
-- and the bound on `ν` keeping an equivariant map.
#assert_proved occHom_apply Dh_normal arg_D_tIn occ_irr sameType_derived occ_opc qT_rep_entry
  mv_transpose mulVec_cast occ_cast wdHom sameType_equiv repsT_sameType derived_incl nuSel_qT_le

open GroupIso.W18Nu in
-- `Deep/W18Nu/T1`: Step T1.
#assert_proved cosT1_stab t1_bound notSame_of Dh_triv no_iso_of t1_child stab_conv t1_rot_facts
  t1_progress_of

-- `Deep/Steps`: the loss in `ν` of Step T1.
#assert_proved GroupIso.W17Nu.t1_progress

-- `g7_nu_run`, now reduced to the two remaining algorithmic sub-steps of this key (and, through
-- `g7In_run`, to `kerComm_local` and the §6 sub-step `factorEnvCover_typed`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_nu_run
  [GroupIso.W17Nu.seg_types, GroupIso.W17Nu.tuple_final,
    GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

end GroupIso.Verification
