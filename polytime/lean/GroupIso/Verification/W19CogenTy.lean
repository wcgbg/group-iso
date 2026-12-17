import GroupIso.Classical.Alg.Cogen.W16.Typed
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `CogenTy`: the characteristic-two target model for the components of
one factor of type `SU`, `Sp` or `Ω` (`W17Cogen.factorEnvCover_type`, `family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`), split by the type (`Classical/Alg/Cogen/W19/`, namespace
`GroupIso.W19CogenTy`).

* `Cogen/W19/UnitH1`: `FactorH1` for a stable special unitary factor in characteristic two
  (`factorH1_unitary_two`; `family:binary-acyclic` for `SU_n`, `family:binary-acyclic`, and the
  natural modules, `tensor:su-cubic-cohomology`; duals are twists through the Hermitian form).
* `Cogen/W19/UnitFix`: `fqOut` is a characteristic-two target model given `FactorH1`
  (`twoTargetFacts_fqOut_of_factorH1`, the proof of `W17Cogen.twoTargetFacts_fqOut`), hence for a
  special unitary factor (`twoTargetFacts_fqOut_unitary`).
* `Cogen/W19/Types`: the special unitary case of `factorEnvCover_type` with the answer `fqOut`
  (`factorEnvCover_unitary`), modulo the sub-step `envCoverK_fqOut_unitary`; the symplectic and
  orthogonal cases are the algorithmic sub-step `factorEnvCover_spOmega`. Since wave 20,
  `envCoverK_fqOut_unitary` is itself proved (`Classical/Alg/Cogen/W20SU/`) modulo the elementary
  sub-step `W20CogenSU.su_fqOut_injective_models` (audit `Verification/W20CogenSU`); the
  `#assert_proved_modulo` lines below, which stop at `envCoverK_fqOut_unitary`, stay valid.

No new cited axiom; the cited axioms used (`ffss99_gl_h1_short`,
`putman23_sl_stabilization_injective`, `steinberg81_derived_perfect_centralExt_split`) are already
on the path of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W19CogenTy in
-- `Cogen/W19/UnitH1`, `Cogen/W19/UnitFix`: the target facts for a special unitary factor.
#assert_proved twistDual_conj h1Zero_twistPair factorH1_unitary_two
  twoTargetFacts_fqOut_of_factorH1 twoTargetFacts_fqOut_unitary

-- `Cogen/W19/Types`: the special unitary case, reduced to the elementary sub-step.
#assert_proved_modulo GroupIso.W19CogenTy.envCover0_fqOut_unitary
  [GroupIso.W19CogenTy.envCoverK_fqOut_unitary]
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_unitary
  [GroupIso.W19CogenTy.envCoverK_fqOut_unitary]

-- `factorEnvCover_type` and its consumer, reduced to the remaining sub-steps.
#assert_proved_modulo GroupIso.W17Cogen.factorEnvCover_type
  [GroupIso.W19CogenTy.envCoverK_fqOut_unitary, GroupIso.W19CogenTy.factorEnvCover_spOmega]
#assert_proved_modulo GroupIso.W16Cogen.factorEnvCover_typed
  [GroupIso.W17Cogen.envCoverK_fqOut_linear, GroupIso.W19CogenTy.envCoverK_fqOut_unitary,
    GroupIso.W19CogenTy.factorEnvCover_spOmega]

end GroupIso.Verification
