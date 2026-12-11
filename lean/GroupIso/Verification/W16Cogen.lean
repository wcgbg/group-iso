import GroupIso.Classical.Alg.Cogen.W14.FacStep
import GroupIso.Classical.Alg.Cogen.W9.EnvAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `Cogen`: the classical type of the factor of a block, and the
reduction of `W14Cogen.factorEnvCover_alg` (`family:combined-characteristic-two-action`, `family:representation-reduction`) to the case where
the classical types of the factors are given.

* `Cogen/W16/TypeCore`: typed classical matrix groups (`ClTyped`), the type of a derived classical
  group, transport along field isomorphisms and conjugation, and the type test `W5MG.formCore` of
  `LC.classical_form` returns the type (`matrix:local-structural-input-its-construction`).
* `Cogen/W16/TypeNat`: for every classical witness, the natural matrices of a factor computed by
  `natCoords` generate a classical group of the type of the factor.
* `Cogen/W16/TypeAlg`: the types of the factors, `typesAlg`, in polynomial time and correct for
  every classical witness.
* `W14Cogen.factorEnvCover_alg` is proved from the remaining algorithmic sub-step
  `W16Cogen.factorEnvCover_typed` (`Cogen/W16/Typed`: the same computation with the types as an
  additional input). No new cited axiom; `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

open GroupIso.W16Cogen in
-- `Cogen/W16/TypeCore`: typed classical groups and the type test.
#assert_proved clTyped_derived clTyped_map formCore_type

open GroupIso.W16Cogen in
-- `Cogen/W16/TypeNat`: the natural matrices of a factor have the type of the factor.
#assert_proved range_typed natRep_typed natCoords_facMats entry_len_le facMats_wf natMat_eq
  natMats_unit genGroup_natC natC_type

open GroupIso.W16Cogen in
-- `Cogen/W16/TypeAlg`: the types of the factors in polynomial time.
#assert_proved natCoords_polyTime' formCore_polyTime' facType_polyTime facType_polyTime'
  typesT_polyTime typesAlg_polyTime typesAlg_spec

-- `factorEnvCover_alg` and its consumers, reduced to the sub-step with the types given.
#assert_proved_modulo GroupIso.W14Cogen.factorEnvCover_alg [GroupIso.W16Cogen.factorEnvCover_typed]
#assert_proved_modulo GroupIso.W13Cogen.blockEnvCover_alg [GroupIso.W16Cogen.factorEnvCover_typed]
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg [GroupIso.W16Cogen.factorEnvCover_typed]

end GroupIso.Verification
