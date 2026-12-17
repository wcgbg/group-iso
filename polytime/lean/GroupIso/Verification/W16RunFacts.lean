import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `RunFacts`:

* `GroupIso.ThreeTensor.W3Deep.g7_run_facts` (the facts `RunCore` about the runs of the dispatcher
  built from any algorithms `alt`, `t0` meeting the local specifications of `W14G7P.g7_alt_paper`
  and `W14T23.t0_exists`) is proved from two statements:
  * `GroupIso.W16RunFacts.kerComm_local` (elementary; `tensor:restriction-c-r`, with
    `struct:flag-translations`, `tensor:insertion-support`(ii), and
    `thm:large-component`): on every call with the invariants `TInv`,
    `W12Glue.OrigInv`, `W16RunFacts.OrigEq` and `W13Glue.KerI` reaching Step G6, the commutators
    `[d, k]` of the preimage `D̂` of the selected classical product with the kernel of the action
    on the arguments have translations in `J(Z)`. From it `W16RunFacts.kerTrans_local` (the
    translations of the kernel lie in `J(Z)`) is proved by `(Z/J(Z))^D = 0`
    (`W11Deep.g6_cubic`, `tensor:cubic-cohomology`) and the commutator identity `W16RunFacts.ch_comm`.
    It gives the field `RunCore.kern` through the run induction `W3Deep.reach_inv_ker_loc`
    (proved), which carries the new invariant `W16RunFacts.OrigEq` (`d₀ = 2 Σ_a dim U_a`, proved
    along the run);
  * `GroupIso.ThreeTensor.W3Deep.g7_nu_run` (algorithmic sub-step; `tensor:g7-image-budget`): the
    field `RunCore.nu`, the charges `W14Run.NuRun` of the lists along a segment.
  Through Step T4 of the dispatcher (`W13Glue.tSpec_t4A`) it also rests on the §6 sub-step
  `GroupIso.W11Cogen.twoEnvCover_alg_same` (reduced to `W14Cogen.factorEnvCover_alg`, key Cogen),
  as recorded for `t0_exists`.
* The statement of `g7_run_facts` is unchanged; no new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W16RunFacts in
-- `Deep/W16RunFacts/Ker`: the invariant `d₀ = 2 Σ_a dim U_a` along the run.
#assert_proved origEq_root origEq_initChild origEq_resetChild origEq_of_carries origEq_trivFib
  origEq_of_zero child_origEq ch_comm

-- `Deep/W16RunFacts/Ker`: the kernel translations from the commutators, by `(Z/J(Z))^D = 0`.
#assert_proved_modulo GroupIso.W16RunFacts.kerTrans_local [GroupIso.W16RunFacts.kerComm_local]

-- `Deep/Steps`: the run induction with the kernel translations obtained locally.
#assert_proved GroupIso.ThreeTensor.W3Deep.reach_inv_ker_loc
  GroupIso.ThreeTensor.W3Deep.reach_inv_ker

-- `g7_run_facts`, reduced to `kerComm_local` and `g7_nu_run` (and, through Step T4 in the
-- dispatcher, the §6 sub-step `twoEnvCover_alg_same`, as recorded for `t0_exists`).
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_run_facts
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.ThreeTensor.W3Deep.g7_nu_run,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

-- `g7_core_run` and `g7_run`, through `g7_run_facts`.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_core_run
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.ThreeTensor.W3Deep.g7_nu_run,
    GroupIso.W14G7P.g7_alt_paper, GroupIso.W14T23.t2_test, GroupIso.W14T23.t3b_step,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.g7_run
  [GroupIso.W16RunFacts.kerComm_local, GroupIso.ThreeTensor.W3Deep.g7_nu_run,
    GroupIso.W14G7P.g7_alt_paper, GroupIso.W14T23.t2_test, GroupIso.W14T23.t3b_step,
    GroupIso.W11Deep.g6_cubic, GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
