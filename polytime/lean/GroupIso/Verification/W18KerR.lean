import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `KerR`:

* `GroupIso.W16RunFacts.kerR_trans` (`tensor:restriction-c-r`; statement unchanged) is proved
  (`GroupIso.W18KerR.kerR_trans_core`, the same statement with `OrigEq` unfolded) using the insertion theorem in
  `TTI2/Deep/W18KerR/Insert.lean`:
  * `GroupIso.W18KerR.kerR_insertion` (`tensor:restriction-c-r`, with `thm:large-component`, and the prime-field form of `tensor:insertion-support`(ii)): an
    `H`-invariant subspace of `Z` whose composition factors occur in the conjugation module
    `∏_a End_{F_p}(U_a)` of the original spaces lies in `J(Z)`.
* Proved: the composition-factor part of `struct:flag-translations` (proof of `struct:flag-translations`), without flags, for a nilpotent span `J = Span{σ(r) - 1 : r ∈ R}`
  (`TTI2/Deep/W18KerR/Flag.lean`, with the subquotient calculus of `Corr.lean`), and on the calls
  (`Call.lean`): `J` is nilpotent for the kernel `R` on the composition factors of the original
  spaces (`jAlg_orig_nil`), the span of the translations of `R` is `H`-invariant
  (`kerR_span_inv`), and its composition factors occur in the conjugation module of the original
  spaces (`kerR_compFactors`).
* No new cited axiom; no statement of the paper changed.
* Since wave 19, `kerR_insertion` is itself proved modulo `GroupIso.W19KerR.kerR_degTwo_six`; see
  `Verification/W19KerR.lean`.
-/

namespace GroupIso.Verification

open GroupIso.W18KerR in
-- `Deep/W18KerR/Corr`, `Flag`, `Call`: the composition factors of the translations of `R`.
#assert_proved subquotIso_trans isSimpleSubquot_of_subquotIso corrImg mem_corrImg corrImg_mono
  exists_section simple_of_corr exists_layer conjRep conjRep_apply sigma_inv_mul sigma_mul_inv
  conjRep_mul conjRep_sub_one jAlg sub_one_mem_jAlg jAlg_mul_le jPow_succ_le jPow_anti
  mul_mem_jPow conj_mem_jAlg conj_mem_jPow eFil gen_mem_eFil eFil_anti tau_one eFil_inv flag_translations OrigEnd origSig
  origSig_apply origConj zRep zRep_apply jAlg_lowers jPow_kills jAlg_orig_nil kerR_tau
  kerR_span_inv kerR_compFactors

-- `Deep/W18KerR/Insert` and `Deep/W16RunFacts/Ker`: `kerR_trans` from the degree-two step.
#assert_proved_modulo GroupIso.W18KerR.kerR_trans_core [GroupIso.W18KerR.kerR_insertion]

#assert_proved_modulo GroupIso.W16RunFacts.kerR_trans [GroupIso.W18KerR.kerR_insertion]

end GroupIso.Verification
