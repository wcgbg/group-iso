import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `Nu`:

* `GroupIso.W17Nu.seg_types` (the types of the six occurrences only merge along a segment, and
  `ν` does not increase below a list; the path argument of `tensor:g7-image-budget`) is proved from the remaining sub-step `GroupIso.W17Nu.seg_nu` (its second part:
  `nuSel` does not increase from a restricted comparison of `h` to `g`) and:
  * `W17Nu.seg_restr`, `W17Nu.nu_kids`, `W17Nu.nu_inv` (`TTI2/Deep/Steps.lean`): along a segment
    the calls of a run are restrictions (`W19Nu.Restr`), from the children of Steps G1 (layers),
    G6, G7, T0–T4 (restricted comparisons at a comparison with the frame of the call), and the
    reset test for the layers of Steps G4 and G5;
  * `W19Nu.restr_qCall`, `W19Nu.restr_fCall`, `W19Nu.restr_qT`, `W19Nu.restr_sameFrame`
    (`TTI2/Deep/W19Nu/Kids.lean`, from the block triangular layers of `TTI2/Deep/W19Nu/Block.lean`);
  * `W19Nu.sameType_restr` (`TTI2/Deep/W19Nu/Types.lean`): types merge under restriction, by the
    second derived subgroup of the new selected product (`W18Nu.kappa`, `W18Nu.Dh_perf`) and the
    uniqueness of large simple subquotients (`W19Nu.merge`, `TTI2/Deep/W19Nu/Merge.lean`).
* `GroupIso.W17Nu.tuple_final` proves the finality of tuple charges in `TTI2/Deep/Steps.lean`.
* No statement of a paper result or of a consumer changed; no new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W19Nu in
-- `Deep/W19Nu/Merge`: two large simple subquotients are isomorphic; formal duals.
#assert_proved SubPres.invL SubPres.ssq SubPres.finrank_eq isoSQ_refl iso_of_two
  SubPres.transport merge SubPres.dual

open GroupIso.W19Nu in
-- `Deep/W19Nu/Block`: layers of a block triangular action.
#assert_proved sum_top sum_bot mv_lt conj_mulVec Bi_B pres_top pres_bot

open GroupIso.W19Nu in
-- `Deep/W19Nu/Types`: restrictions and the merging of the types.
#assert_proved occM_mul occMat_eq arg_D7 occ_irr7 occ_opc7 sameType_derived7 exists_rep
  Restr.refl Restr.trans SubPres.comp Restr.occ sameType_restr

open GroupIso.W19Nu in
-- `Deep/W19Nu/Kids`: the children of the steps along a segment are restrictions.
#assert_proved child_pres restr_sameFrame restr_qCall restr_qT restr_fCall

-- `Deep/Steps`: the calls along a segment of a run (the invariant along the runs uses
-- `kerTrans_local`, hence `kerComm_local`, and `factorEnvCover_typed`, as `g7In_run`).
#assert_proved GroupIso.W17Nu.zeroN_trivFib

#assert_proved_modulo GroupIso.W17Nu.nu_inv
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.nu_kids
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.seg_restr
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

-- `seg_types`, reduced to `seg_nu` (and, through `g7In_run`, to `kerComm_local` and the §6
-- sub-step `factorEnvCover_typed`).
#assert_proved_modulo GroupIso.W17Nu.seg_types
  [GroupIso.W17Nu.seg_nu, GroupIso.W16RunFacts.kerComm_local,
    GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_nu_run
  [GroupIso.W17Nu.seg_nu, GroupIso.W17Nu.tuple_final,
    GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

end GroupIso.Verification
