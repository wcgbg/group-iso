import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Ker`:

* `GroupIso.W16RunFacts.kerComm_local` (`tensor:restriction-c-r`; statement unchanged) is proved from
  two sub-steps in `TTI2/Deep/W16RunFacts/Ker.lean` with the
  hypotheses of `kerComm_local`:
  * `GroupIso.W16RunFacts.kerR_trans` (`tensor:restriction-c-r`, with `struct:flag-translations`, `thm:large-component`, and `tensor:insertion-support`(ii)): the
    translations of the kernel `R` of the action on the composition factors of the original
    spaces (`W17Ker.rSub`) lie in `J(Z)`;
  * `GroupIso.W16RunFacts.kerComm_mod_R` (the passage from `R` to the kernel `K` of the action on
    the arguments, not written out in the paper; `thm:large-component`): `[D̂, K] ≤ R [K, K]`.
* Proved (`TTI2/Deep/W17Ker/Kernel.lean`): `R` is a normal subgroup of `H` (`W17Ker.rSub_normal`)
  acting unipotently on the original spaces (`W17Ker.trivOn_nilpotent`), hence trivially on the
  irreducible arguments on a call with `W13Glue.KerI` (`W17Ker.rSub_trivial`, `tensor:pairing-map-its-parameters`, `tensor:restriction-c-r`); the translations of an exact cocycle are additive on `K`, vanish on
  `[K, K]` and map `R [K, K]` into `J(Z)` when they map `R` there (`W17Ker.ch_sup_mem`).
* No new cited axiom; no statement of the paper changed.
-/

namespace GroupIso.Verification

open GroupIso.W17Ker in
-- `Deep/W17Ker/Kernel`: the kernel `R` on the original composition factors, and the
-- translations on the kernel `K` of the action on the arguments.
#assert_proved trivOn_one trivOn_mul trivOn_inv trivOn_conj rSub_normal exists_irrSub
  trivOn_nilpotent_on trivOn_nilpotent pow_eq_one_of_nilpotent kSub_normal rSub_pow_orig
  rSub_trivial ch_one ch_kSub_mul ch_kSub_inv ch_commutator ch_sup_mem

-- `Deep/W16RunFacts/Ker`: `kerComm_local` and `kerTrans_local` from the two sub-steps.
#assert_proved_modulo GroupIso.W16RunFacts.kerComm_local
  [GroupIso.W16RunFacts.kerR_trans, GroupIso.W16RunFacts.kerComm_mod_R]

#assert_proved_modulo GroupIso.W16RunFacts.kerTrans_local
  [GroupIso.W16RunFacts.kerR_trans, GroupIso.W16RunFacts.kerComm_mod_R]

end GroupIso.Verification
