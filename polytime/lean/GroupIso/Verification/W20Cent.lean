import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `Cent`:

* `GroupIso.W17Nu.seg_nu` (`ν` does not increase below a list; the path argument of
  `tensor:g7-image-budget`, with `tensor:g7-centralizer-progress`) is proved from `W20Cent.nuSel_le_of_restr` (`TTI2/Deep/W20Cent/Call.lean`): the large
  quasisimple sections of the new selected product lie in the preimage of the old one
  (`W20Cent.le_comap_sup`, with the section bound `W20Cent.relSB_selectedD` from
  `thm:large-component`, `TTI2/Deep/W20Cent/Sec.lean`), and the lower bound for the distinct
  simple constituents (`W20Cent.typeSum_ge`, `TTI2/Deep/W20Cent/Count.lean`). Hence
  `GroupIso.W17Nu.seg_types` is proved (modulo the sub-steps reached through the run invariant).
* `GroupIso.W17Nu.tuple_final` is proved from its two parts. The first,
  `GroupIso.W17Nu.tuple_final_g7` (a bad-tuple family of Step G7 is final), is proved from
  `W20Cent.natSmall_restr` (`TTI2/Deep/W20Cent/Nat.lean`, with the block localization
  `W20Cent.block_of_ssq`, `TTI2/Deep/W20Cent/Block.lean`). The second,
  `GroupIso.W17Nu.tuple_final_t2` (a same-type tuple choice of Step T2 is final), is proved from
  `W20Cent.natSmall_t2` (`TTI2/Deep/W20Cent/T2.lean`: `tensor:field-quotient-alternative`(ii)
  for the test of Step T2, with the dual constituents and transposed algebras of
  `TTI2/Deep/W20Cent/T2Alg.lean`) and `W20Cent.natSmall_restr`.
* Hence `GroupIso.ThreeTensor.W3Deep.g7_nu_run` is proved modulo the sub-steps reached through the
  run invariant (`kerComm_local`, `factorEnvCover_typed`, other agents' targets).
* No statement of a paper result or of a consumer changed; no new cited axiom (the section bound
  uses `gmp17_simpleSection_bound`, already on the path of `headline`).
-/

namespace GroupIso.Verification

open GroupIso.W20Cent in
-- `Deep/W20Cent/Sec`: large simple sections lie in the selected classical product.
#assert_proved RelSB.mono RelSB.mono_right RelSB.refl RelSB.trans RelSB.of_relIndex
  RelSB.of_perm exists_lift_range lift_range_surjective center_eq_bot RelSB.of_factor
  conj_mem_sup conj_mem_biSup RelSB.of_list cq_nonabelian le_comap_sup sectionBound_alt_cq
  SectionBound.mono_T sectionBound_unselected relSB_selectedD

open GroupIso.W20Cent in
-- `Deep/W20Cent/Count`: a lower bound for the distinct simple constituents.
#assert_proved IsoSQ.comp inv_map_sup transport_ssq triv_of_iso exists_sigma_factor
  iso_of_isoSQ typeSum_ge

open GroupIso.W20Cent in
-- `Deep/W20Cent/Call`: `ν` does not increase under restriction.
#assert_proved thresholds restr_lambda SubPres.emb occM_congr nuSel_le_of_restr

open GroupIso.W20Cent in
-- `Deep/W20Cent/Block`: a simple constituent of the selected product lies in one copy.
#assert_proved chain_localize localize_above triv_of_iso_one block_of_ssq

open GroupIso.W20Cent in
-- `Deep/W20Cent/Nat`: a large natural occurrence of a restriction bounds `NatSmall`.
#assert_proved natural_bound natSmall_restr

open GroupIso.W20Cent in
-- `Deep/W20Cent/T2Alg`: dual constituents and the transposed algebra of the test of Step T2.
#assert_proved dotL dotE dotE_apply perp_eq_comap finrank_perp perp_perp perp_anti dot_tr tr_tr
  perp_inv dual_simple opO_transpose_mul endD_transpose con_tenS algB_transpose

open GroupIso.W20Cent in
-- `Deep/W20Cent/T2`: a failing triple of Step T2 bounds the natural constituents of the children.
#assert_proved irrOn_tIn dims_tIn finrank_endD t2_small child_simple natSmall_of_bound fix_comap
  natSmall_t2

-- `Deep/Steps`: the targets (the run invariant is reached through `nu_inv` and `g7In_run`).
#assert_proved_modulo GroupIso.W17Nu.seg_nu
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.seg_types
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.tuple_final_g7
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.tuple_final_t2
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.W17Nu.tuple_final
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_nu_run
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.W16Cogen.factorEnvCover_typed]

end GroupIso.Verification
