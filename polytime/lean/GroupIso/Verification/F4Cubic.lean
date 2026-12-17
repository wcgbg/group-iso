import GroupIso.ThreeTensor.F4Cubic.DetectMain
import GroupIso.ThreeTensor.F4Cubic.GLowMain
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 4, key `Cubic`:

* `cubic:detection`, in the setting of the head where it is used:
  `ThreeTensor.cubic_detection_types` states every clause of `cubic_detection_L2` and adds
  * "Every simple type outside `𝓛₂` occurring in the given degree-three tensor modules embeds in
    at least one `C_j`" (`cubic:detection`): for every nonzero simple subquotient `W/W'` of the
    tensor module `Z` with a type outside `𝓛₂` (`¬ F2Tens.HeadL2`), some computed target has a
    nonzero simple submodule `S/J(T_j)` of `C_j` isomorphic to `W/W'` (`F4Cubic.detect_type`, from
    `F4Cubic.detect_sq`, the argument of `W4Cubic.cubic_targets_detect` for an arbitrary simple
    subquotient, `F4Cubic.exists_ann_of_not_headL2` and `F4Cubic.sqIso_of_emb`);
  * `H¹(D, C_j) = 0` for every cocycle of `D` (inflated to `Ĥ`), not only for the cocycles that
    occur (`cubic:detection`; `W5Cubic.tgt_h1`).
  The bridge between "outside `𝓛₂`" and annihilators of `W₂` is `F4Cubic.headL2_of_ann`: a simple
  module killed by the annihilator of a degree-≤2 tensor module is one of its composition factors
  (`F4Cubic.sq_of_ann`, `cubic:low-presentation`), hence of a component (`F4Cubic.comp_headL2`).
* `cubic:low-presentation` (`tensor:cubic-targets-semisimple-comparison`), the general polynomial-time construction
  outside the head setting: `ThreeTensor.cubic_low_presentation_general`, for an explicitly given
  degree-≤2 tensor module `W₂` and an explicit semisimple `M` whose simple types are composition
  factors of `W₂` (the paper's hypothesis, turned into the annihilator condition by
  `F4Cubic.gsum_eq_zero_of_factors`, `cubic:low-presentation`); output `F4Cubic.GLowOK`.
* No new cited axiom; no statement of the paper changed.
-/

namespace GroupIso.Verification

-- `cubic:detection`: the type-wise embedding clause and `H¹ = 0` for every cocycle.
#assert_proved GroupIso.ThreeTensor.cubic_detection_types GroupIso.F4Cubic.detect_type
  GroupIso.F4Cubic.detect_sq GroupIso.F4Cubic.sqIso_of_emb
  GroupIso.F4Cubic.exists_ann_of_not_headL2 GroupIso.F4Cubic.headL2_of_ann
  GroupIso.F4Cubic.comp_headL2 GroupIso.F4Cubic.sq_of_ann GroupIso.F4Cubic.sq_cols_of_ann
  GroupIso.F4Cubic.sq_pi GroupIso.F4Cubic.sqIso_ne

-- `cubic:low-presentation`: the general construction.
#assert_proved GroupIso.ThreeTensor.cubic_low_presentation_general GroupIso.F4Cubic.gAlg_polyTime
  GroupIso.F4Cubic.gPr_spec GroupIso.F4Cubic.gsum_eq_zero_of_factors
  GroupIso.F4Cubic.gsum_mapDomain_mul GroupIso.F4Cubic.gψ_eq_zero_of_gι
  GroupIso.F4Cubic.phiG_mem_adjoin GroupIso.F4Cubic.decMat_gGen GroupIso.F4Cubic.facOK_rdGenG
  GroupIso.F4Cubic.spanVecs_gP GroupIso.F4Cubic.spanVecs_gN GroupIso.F4Cubic.gψ_gσ

end GroupIso.Verification
