import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 9, key `Cogen`: step 1 of `family:representation-reduction` in
characteristic two (`family:representation-reduction`). `W8Cogen.twoTarget_alg` is proved
(`Classical/Alg/Cogen/W9/`) from the remaining algorithmic sub-step `W9Cogen.twoEnvCover_alg` (a
characteristic-two target model `E₀` in explicit coordinates with `H^1(D, E₀) = 0` to which the
dual `D(A_ρ)` of the enveloping algebra of `M` maps with a kernel of natural, dual and trivial
types, `family:representation-reduction`), the embedding `Q ↪ D(A_ρ)^{dim M}` (`W9Cogen.twoCover_of_envCover`,
`family:representation-reduction`) and the semisimplicity argument of `family:representation-reduction`
(`W9Cogen.jointKerSpanned_of_cover`). No new cited axiom.
-/

namespace GroupIso.Verification

-- `Cogen/W9/Compl`: invariant complements in sums of simple invariant subgroups.
#assert_proved GroupIso.W9Cogen.isInv_sup GroupIso.W9Cogen.exists_compl_of_simple
  GroupIso.W9Cogen.pr GroupIso.W9Cogen.pr_spec GroupIso.W9Cogen.pr_mem GroupIso.W9Cogen.sub_pr_mem
  GroupIso.W9Cogen.pr_eq GroupIso.W9Cogen.pr_add GroupIso.W9Cogen.pr_zero GroupIso.W9Cogen.pr_neg
  GroupIso.W9Cogen.pr_self GroupIso.W9Cogen.pr_rep GroupIso.W9Cogen.prMap
  GroupIso.W9Cogen.prMap_apply

-- `Cogen/W9/Cover`: the kernel clause from the paper's data.
#assert_proved GroupIso.W9Cogen.typeImgs GroupIso.W9Cogen.TwoCover
  GroupIso.W9Cogen.map_zmod_smul GroupIso.W9Cogen.admMap_of_cover GroupIso.W9Cogen.jointKer_inv
  GroupIso.W9Cogen.jointKerSpanned_of_cover

-- `Cogen/W9/Env`: the embedding of `Q` into a power of the dual of the enveloping algebra.
#assert_proved GroupIso.W9Cogen.repL GroupIso.W9Cogen.repL_apply GroupIso.W9Cogen.envAlg
  GroupIso.W9Cogen.envOf GroupIso.W9Cogen.envOf_apply GroupIso.W9Cogen.envOf_one
  GroupIso.W9Cogen.envOf_mul GroupIso.W9Cogen.σA GroupIso.W9Cogen.σA_apply
  GroupIso.W9Cogen.EnvCover GroupIso.W9Cogen.piRep GroupIso.W9Cogen.envAlg_preserves_P
  GroupIso.W9Cogen.twoCover_of_envCover

-- `twoTarget_alg` and its consumers rest only on the sub-step `twoEnvCover_alg`.
#assert_proved_modulo GroupIso.W8Cogen.twoTarget_alg [GroupIso.W9Cogen.twoEnvCover_alg]
#assert_proved_modulo GroupIso.W7Cogen.twoModel_core [GroupIso.W9Cogen.twoEnvCover_alg]
#assert_proved_modulo GroupIso.Classical.W3Cogen.twoModel_of_fieldData
  [GroupIso.W9Cogen.twoEnvCover_alg]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.W9Cogen.twoEnvCover_alg]

end GroupIso.Verification
