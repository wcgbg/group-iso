import GroupIso.Classical.Alg.Cogen.W16.Typed
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `Cogen`: the characteristic-two target model for the components of
one special linear factor (`family:combined-characteristic-two-action`, `family:representation-reduction`).

* `Cogen/W18/DegOne`: the degree-one components of the block are removed (`family:binary-images`, `family:representation-reduction`): maps from the dual of the enveloping algebra of the components of degree two that
  kill every type image extend to the whole module (`envCover0_of_deg2`), since the degree-one
  components only contribute type images and `M₂/M₂^D` has no nonzero fixed vectors
  (`fqOut_noFix`).
* `Cogen/W17/Steps`: `W17Cogen.envCover0_fqOut_linear` is proved from the remaining elementary
  sub-step `W17Cogen.envCoverK_fqOut_linear` (the components of degree two). No new cited axiom;
  `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

open GroupIso.W18Cogen in
-- `Cogen/W18/DegOne`: the reduction to the components of degree two.
#assert_proved mem_closure_of_inj dualInc_injective envCover0_of_deg2 fqOut_noFix

-- `envCover0_fqOut_linear` and its consumers, reduced to the remaining sub-steps.
#assert_proved_modulo GroupIso.W17Cogen.envCover0_fqOut_linear
  [GroupIso.W17Cogen.envCoverK_fqOut_linear]
#assert_proved_modulo GroupIso.W16Cogen.factorEnvCover_typed
  [GroupIso.W17Cogen.envCoverK_fqOut_linear, GroupIso.W17Cogen.factorEnvCover_type]

end GroupIso.Verification
