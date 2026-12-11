import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Classical.Alg.Cogen.W11.SumMain
import GroupIso.Classical.Alg.Cogen.W11.SumPoly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 11, key `Cogen`: step 1 of `family:representation-reduction` in
characteristic two for an ambient module of degree two (`family:representation-reduction`).
`W9Cogen.twoEnvCover_alg_sq` is proved (`Classical/Alg/Cogen/W11/`) for the semisimple shapes,
whose components have at most one factor or two factors of distinct indices: the products of
distinct factors with their identity maps (`H^1 = 0` by `family:product-cocycles`, `family:representation-reduction`) and the degree-one modules mapped to zero (`family:representation-reduction`), with `D(A_ρ)` a
direct summand of `M^{dim M}` since `M` is semisimple (`family:binary-images`). It rests on the
remaining algorithmic sub-step `W11Cogen.twoEnvCover_alg_same` (the shapes with a component of two
factors of one index). Also proved: direct sums of characteristic-two target answers
(`W11Cogen.sumOut`, `family:representation-reduction`) and the split of a tensor module along a partition of
its components. No new cited axiom.
-/

namespace GroupIso.Verification

-- `Cogen/W11/SumBase`, `SumModels`: direct sums of subquotients and of target models.
#assert_proved GroupIso.W11Cogen.BiData GroupIso.W11Cogen.BiData.sub_sup
  GroupIso.W11Cogen.BiData.isInv GroupIso.W11Cogen.BiData.h1 GroupIso.W11Cogen.BiData.mapsAdd
  GroupIso.W11Cogen.BiData.isoVia GroupIso.W11Cogen.BiData.isoAdd GroupIso.W11Cogen.vecBi
  GroupIso.W11Cogen.prodBi GroupIso.W11Cogen.famBi GroupIso.W11Cogen.famBi_sub_pi
  GroupIso.W11Cogen.binSum GroupIso.W11Cogen.isoAdd_binaryTargetModel_sum

-- `Cogen/W11/SumList`, `SumModelOK`, `SumMain`, `SumPoly`: direct sums of answers.
#assert_proved GroupIso.W11Cogen.sumQ GroupIso.W11Cogen.sumModel GroupIso.W11Cogen.sumOut
  GroupIso.W11Cogen.numOf_sumQ GroupIso.W11Cogen.denOf_sumQ GroupIso.W11Cogen.presRep_sumQ
  GroupIso.W11Cogen.diagGL_isRep GroupIso.W11Cogen.modelBi GroupIso.W11Cogen.get_unflat
  GroupIso.W11Cogen.modelBi_relSub GroupIso.W11Cogen.modelBi_isRep GroupIso.W11Cogen.modelOK_sum
  GroupIso.W11Cogen.twoTargetFacts_sumOut GroupIso.W11Cogen.sumOut_polyTime

-- `Cogen/W11/Split`: the split of a tensor module along a predicate on its components.
#assert_proved GroupIso.W11Cogen.BiData.assocL_isRep GroupIso.W11Cogen.BiData.assocR_isRep
  GroupIso.W11Cogen.shSplit_filter

-- `Cogen/W11/ShapeOut`, `BasicOf`, `CrossFacts`, `CrossMain`: products of distinct factors.
#assert_proved GroupIso.W11Cogen.shapeOut GroupIso.W11Cogen.shapeOut_facts
  GroupIso.W11Cogen.isBasicOf_natGL GroupIso.W11Cogen.isBasicOf_facRep
  GroupIso.W11Cogen.isBasicOf_mapGL GroupIso.W11Cogen.crossB_iff
  GroupIso.W11Cogen.isoAdd_twoSided_of_isoVia GroupIso.W11Cogen.isoAdd_binOfTwoSided
  GroupIso.W11Cogen.twoTargetFacts_of_shapeFacts GroupIso.W11Cogen.twoTargetFacts_shapeOut

-- `Cogen/W11/SemiEnv`, `SemiMain`, `SemiPoly`: the semisimple shapes.
#assert_proved GroupIso.W11Cogen.sumSimple_piRep GroupIso.W11Cogen.homSum_sumSimple
  GroupIso.W11Cogen.repM_sumSimple GroupIso.W11Cogen.exists_section
  GroupIso.W11Cogen.crossInst_valid GroupIso.W11Cogen.twoTargetFacts_semisimple
  GroupIso.W11Cogen.envCover_semisimple GroupIso.W11Cogen.semiB_iff
  GroupIso.W11Cogen.semiB_polyTime GroupIso.W11Cogen.crossOut_polyTime

-- `Cogen/W11/Same`: the case distinction.
#assert_proved GroupIso.W11Cogen.exists_length_two GroupIso.W11Cogen.two_le_t_of_semi
  GroupIso.W11Cogen.exists_same_of_not_semi

-- `twoEnvCover_alg_sq` and its consumers rest only on the sub-step `twoEnvCover_alg_same`.
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg_sq [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W8Cogen.twoTarget_alg [GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
