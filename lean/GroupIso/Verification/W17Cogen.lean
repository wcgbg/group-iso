import GroupIso.Classical.Alg.Cogen.W14.FacStep
import GroupIso.Classical.Alg.Cogen.W9.EnvAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Cogen`: the characteristic-two target model for the components of
one classical factor (`family:combined-characteristic-two-action`, `family:representation-reduction`), split by the classical type of the
factor (the table of `family:binary-target-models`).

* `Cogen/W17/FixOut`: the degree-two part `M₂` of `M` modulo its fixed vectors, `fqOut`, in explicit
  coordinates and in polynomial time.
* `Cogen/W17/FixLemmas`, `Cogen/W17/FixSpec`: for a special linear factor, `fqOut` is a
  characteristic-two target model with vanishing first cohomology (`twoTargetFacts_fqOut`; `family:representation-reduction`: `family:finite-gl`, `family:trivial-h2`, `family:quotient-cocycles`).
* `Cogen/W16/Typed`: `W16Cogen.factorEnvCover_typed` is proved by a dispatch on the type, from the
  remaining sub-steps `W17Cogen.envCover0_fqOut_linear` (the maps from `D(A_ρ)` to `fqOut` for a
  special linear factor, elementary) and `W17Cogen.factorEnvCover_type` (the unitary, symplectic
  and orthogonal factors, algorithmic). No new cited axiom; `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

open GroupIso.W17Cogen in
-- `Cogen/W17/FixOut`: the answer in polynomial time.
#assert_proved shapeT_filter_deg2 equivTuple_fqOut fixL_polyTime fixL_polyTime' shF_polyTime
  fqD_polyTime fqG_polyTime fqB_polyTime fqS_polyTime fqT_polyTime fqm_polyTime fqR_polyTime
  fqOutT_eq fqOutT_polyTime fqOut_polyTime

open GroupIso.W17Cogen in
-- `Cogen/W17/FixLemmas`, `Cogen/W17/FixSpec`: the target facts for a special linear factor.
#assert_proved castE_decVec spanVecs_castE decVec_one_one decMat_one_one spanVecs_idMatL'
  mem_fixL_iff den_mk_of_kind fixed_iff_gens isoAdd_quot isoAdd_binOfTwoSidedC pair_of_mem
  form_linear twoTargetFacts_fqOut

open GroupIso.W16Cogen in
-- `Cogen/W16/Typed`: the dispatch on the type.
#assert_proved firstIdx_eq firstIdxT_polyTime getD_bits_polyTime firstIdx_polyTime
  firstIdx_of_block typedAlg_polyTime

-- `factorEnvCover_typed` and its consumers, reduced to the two remaining sub-steps.
#assert_proved_modulo GroupIso.W16Cogen.factorEnvCover_typed
  [GroupIso.W17Cogen.envCover0_fqOut_linear, GroupIso.W17Cogen.factorEnvCover_type]
#assert_proved_modulo GroupIso.W14Cogen.factorEnvCover_alg
  [GroupIso.W17Cogen.envCover0_fqOut_linear, GroupIso.W17Cogen.factorEnvCover_type]
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg
  [GroupIso.W17Cogen.envCover0_fqOut_linear, GroupIso.W17Cogen.factorEnvCover_type]

end GroupIso.Verification
