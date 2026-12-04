import GroupIso.ThreeTensor.F2Tens.LowFull
import GroupIso.ThreeTensor.F2Tens.LowAbs
import GroupIso.ThreeTensor.F2Tens.DetectL2
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 2, key `Tens`:

* `cubic:low-presentation` (`tensor:cubic-targets-semisimple-comparison`):
  * the construction (`Alg4.lowAlg`, the algorithm of `Alg3.cubic_low_presentation_alg`) satisfies
    the full specification `Alg3.PresFullOK`: besides `PresOK`, `N' = Θ(N₂) + P'` (so `Θ` induces
    an `Ĥ`-equivariant isomorphism `N₂/P ≅ N'/P'`, `Alg3.PresFullOK.quotEquiv`,
    `Alg3.PresFullOK.quotEquiv_equivariant`), `W' = W₂^{⊕k}` with `k = dim N₂ · dim W₂ ≤
    dim Z · dim W₂`, and the transfer of quotient-valued affine actions (`Alg3.PresOK.transfer`):
    `ThreeTensor.cubic_low_presentation_alg_full` (`ThreeTensor/F2Tens/LowFull.lean`);
  * the mathematical statement with the paper's construction and `k = dim M · dim W`, from the
    hypothesis that `M` is semisimple with all simple types among the composition factors of `W`:
    `ThreeTensor.cubic_low_presentation_full`, with `F2Tens.ann_le_of_factors` (`cubic:low-presentation`), `F2Tens.low_presentation_of_ann` and `F2Tens.low_presentation_transfer`
    (`ThreeTensor/F2Tens/LowAbs.lean`).
* `cubic:detection`: the clause "no type in `𝓛₂` embeds in any `C_j`"
  for the computed targets in the setting of the head, `ThreeTensor.F2Tens.tgt_no_L2` (with
  `𝓛₂` = `F2Tens.HeadL2`: trivial, constituents of the natural or dual modules and of tensor
  products of two of them), and the statement `ThreeTensor.cubic_detection_L2` (that of
  `cubic_detection_full` with this clause added). The cover-level core
  `F2Tens.cover_socle_all` extends `W19KerR.fp_socle` (the prime-field socle assertion of
  `tensor:insertion-support` (ii)) to types over factors outside the three positions, by the
  complement argument `F2Tens.le_of_trivial` (`ThreeTensor/F2Tens/{Semi,CoverL2,DetectL2}.lean`).
* No new cited axiom; no statement of the paper changed.
-/

namespace GroupIso.Verification

-- `cubic:low-presentation`, the construction: full specification.
#assert_proved GroupIso.ThreeTensor.cubic_low_presentation_alg_full
  GroupIso.ThreeTensor.F2Tens.lowPres_full GroupIso.ThreeTensor.F2Tens.lowPres_onto
  GroupIso.ThreeTensor.F2Tens.lowψ_mem GroupIso.ThreeTensor.F2Tens.botM_mem_NUsp
  GroupIso.ThreeTensor.F2Tens.finrank_NUsp_lowU GroupIso.ThreeTensor.F2Tens.quotMap_surjective
  GroupIso.ThreeTensor.F2Tens.quotMap_ker GroupIso.ThreeTensor.F2Tens.quotEquivOf_mk
  GroupIso.ThreeTensor.Alg3.PresFullOK.quotEquiv_mk
  GroupIso.ThreeTensor.Alg3.PresFullOK.quotEquiv_equivariant
  GroupIso.ThreeTensor.Alg3.PresOK.transfer

-- `cubic:low-presentation`, the mathematical statement with `k = dim M · dim W`.
#assert_proved GroupIso.ThreeTensor.cubic_low_presentation_full
  GroupIso.ThreeTensor.F2Tens.ann_le_of_factors GroupIso.ThreeTensor.F2Tens.low_presentation_of_ann
  GroupIso.ThreeTensor.F2Tens.psiL_surjective GroupIso.ThreeTensor.F2Tens.ker_phiL_le
  GroupIso.ThreeTensor.F2Tens.low_presentation_transfer

-- `cubic:detection`, the clause "no type in `𝓛₂` embeds in any `C_j`".
#assert_proved GroupIso.ThreeTensor.cubic_detection_L2 GroupIso.ThreeTensor.F2Tens.tgt_no_L2
  GroupIso.ThreeTensor.F2Tens.cover_socle_all GroupIso.ThreeTensor.F2Tens.irred_of_isNatFp
  GroupIso.ThreeTensor.F2Tens.irred_single GroupIso.ThreeTensor.F2Tens.cube_single_trivial
  GroupIso.ThreeTensor.F2Tens.le_of_trivial GroupIso.ThreeTensor.F2Tens.tmul_left_le_of_trivial
  GroupIso.ThreeTensor.F2Tens.tmul_right_le_of_trivial

end GroupIso.Verification
