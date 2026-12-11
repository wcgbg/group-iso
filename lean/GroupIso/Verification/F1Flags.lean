import GroupIso.GroupIsoSec.FlagFactors
import GroupIso.GroupIsoSec.CochainAction
import GroupIso.GroupIsoSec.CallDims
import GroupIso.GroupIsoSec.SeriesFlag
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `Flags`: the missing parts of `struct:flag-translations`
(`struct:flag-translations`), the action of compatible
pairs on cochains (`group:problem-and-main-results`), the call-bound and supplied-series clauses of
`group:h1-transport` and `group:h2-transport`, and the
degree-one flag from a supplied characteristic series (`group:degree-one`). All proved; no new
axiom.

* `struct:flag-translations`, composition factors in the paper's form (factors among those of
  `⊕_a ⊕_{i<j} Hom(X_{a,j}, X_{a,i})`): `GroupIsoSec.struct_flag_translations_factors` and the case
  `R = ker λ_gr`, `GroupIsoSec.struct_flag_translations_factors_kerGr`.
* The cochain action commutes with the differential in every degree: `GroupIsoSec.cochAct_cobdry`,
  `GroupIsoSec.cochAct_cocycle_coboundary` (restating `CohomAlg2.cobdry_equivariant`).
* Argument dimensions of the cubic calls: `GroupIsoSec.h1_call_dims`,
  `GroupIsoSec.h1_call_dims_reductions`, `GroupIsoSec.h2_call_dims`.
* The flag from a supplied series: `GroupIsoSec.restrFlag_*`, `GroupIsoSec.series_flag_length`.
-/

namespace GroupIso.Verification

-- `F1Flags/FlagBlocks.lean`: composition factors of the flag algebra.
#assert_proved GroupIso.F1Flags.exists_layer_le GroupIso.F1Flags.flag_translations_loc
  GroupIso.F1Flags.stage3 GroupIso.F1Flags.stage2 GroupIso.F1Flags.Ifilt_eq_bot
  GroupIso.F1Flags.block_of_Ifilt

-- `GroupIsoSec/FlagFactors.lean`: `struct:flag-translations`, composition factors.
#assert_proved GroupIso.GroupIsoSec.struct_flag_translations_factors
  GroupIso.GroupIsoSec.struct_flag_translations_factors_kerGr
  GroupIso.GroupIsoSec.kerGr_normal GroupIso.GroupIsoSec.mem_kerGr_iff

-- `GroupIsoSec/CochainAction.lean`: the cochain action commutes with the differential.
#assert_proved GroupIso.GroupIsoSec.cochAct_cobdry GroupIso.GroupIsoSec.cochAct_cocycle_coboundary

-- `GroupIsoSec/CallDims.lean`: argument dimensions of the cubic calls.
#assert_proved GroupIso.GroupIsoSec.h1_call_dims GroupIso.GroupIsoSec.h1_call_dims_reductions
  GroupIso.GroupIsoSec.h2_call_dims

-- `GroupIsoSec/SeriesFlag.lean`: the degree-one flag from a supplied series.
#assert_proved GroupIso.GroupIsoSec.evDual_surjective GroupIso.GroupIsoSec.pow_finrank_homFp_le
  GroupIso.GroupIsoSec.finrank_homFp_le_log GroupIso.GroupIsoSec.restrFlag_antitone
  GroupIso.GroupIsoSec.restrFlag_bot GroupIso.GroupIsoSec.restrFlag_top
  GroupIso.GroupIsoSec.restrFlag_act GroupIso.GroupIsoSec.restrFlag_eq_of_eq
  GroupIso.GroupIsoSec.series_flag_length

end GroupIso.Verification
