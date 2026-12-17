import GroupIso.Classical.F1ClCoh.DetSum
import GroupIso.Classical.F1ClCoh.CubicFull
import GroupIso.Classical.F1ClCoh.ParabolicAdd
import GroupIso.Classical.F1ClCoh.FiniteGlDual
import GroupIso.Classical.F1ClCoh.InsertionDescent
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `ClCoh` (Appendix C cohomology statements). The parts of
the paper's statements that the existing Lean forms left out are stated and proved:

* `family:determinant-transfer`, "and for finite direct sums of the listed
  modules": `family_determinant_transfer_full`, for direct sums mixing tensor products and twisted
  symmetric squares and their duals (`Classical/F1ClCoh/DetSum.lean`);
* `tensor:cubic-cohomology`, "The assertions hold after prime-field descent,
  with fixed multiplicities, and for a central-product image given with its quotient map":
  `tensor_cubic_cohomology_sum` (defining field, direct sums) and `tensor_cubic_cohomology_fp`
  (prime field, direct sums, any image of the cover of an explicit central product)
  (`Classical/F1ClCoh/CubicFull.lean`);
* `family:parabolic-hom`, "These statements also determine all additive
  prime-field maps from matrix parameter spaces": `family_parabolic_hom_additive`
  (`Classical/F1ClCoh/ParabolicAdd.lean`);
* `family:finite-gl`, (iii) "and their Hom analogues with dual factors":
  `family_finite_gl_hom_dual`, the dimension of the Hom space between tensor products with dual
  factors of total length at most four, for every intermediate group and `n ≥ 10`
  (`Classical/F1ClCoh/FiniteGlDual.lean`);
* `tensor:insertion-support`, the prime-field descent of the closing sentences:
  `tensor_insertion_support_descent` (`Classical/F1ClCoh/InsertionDescent.lean`). The algorithmic
  clause of (iii) (bases, pairing maps, images, kernels in time `p^{O(d)} poly(L, log p)`) and the
  descent for positions of different dimensions were added in wave 2 (`Verification/F2ClCoh.lean`).

No new cited axiom; `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

-- `family:determinant-transfer`, finite direct sums of the listed modules.
#assert_proved GroupIso.Classical.family_determinant_transfer_full
  GroupIso.Classical.DTListed GroupIso.Classical.conjCoh_listed
  GroupIso.Classical.conjCoh_eq_id_of_equiv'
  GroupIso.F1ClCoh.sumRep GroupIso.F1ClCoh.groupCohomology_map_add
  GroupIso.F1ClCoh.groupCohomology_map_sum GroupIso.F1ClCoh.cohMap
  GroupIso.F1ClCoh.conjCoh_comm_map GroupIso.F1ClCoh.cohMap_comp
  GroupIso.F1ClCoh.conjCoh_eq_id_of_retracts GroupIso.F1ClCoh.conjCoh_sumRep_eq_id

-- `tensor:cubic-cohomology`: multiplicities, prime-field descent, central-product images.
#assert_proved GroupIso.Classical.tensor_cubic_cohomology_sum
  GroupIso.Classical.tensor_cubic_cohomology_fp
  GroupIso.F1ClCoh.h0QuotZero_sumRep GroupIso.F1ClCoh.h1QuotZero_sumRep
  GroupIso.F1ClCoh.unique_primitive

-- `family:parabolic-hom`, additive prime-field maps.
#assert_proved GroupIso.Classical.family_parabolic_hom_additive
  GroupIso.Classical.paramSpace_closed
  GroupIso.F1ClCoh.frobP GroupIso.F1ClCoh.conjP GroupIso.F1ClCoh.frobP_frobP
  GroupIso.F1ClCoh.frobP_log GroupIso.F1ClCoh.frobP_smul GroupIso.F1ClCoh.frobP_conjP
  GroupIso.F1ClCoh.semilinear_untwist GroupIso.F1ClCoh.eq_zero_of_components
  GroupIso.F1ClCoh.eq_smul_frob_of_components GroupIso.F1ClCoh.gammaSq_frob
  GroupIso.F1ClCoh.antiSub_frob

-- `family:finite-gl` (iii), Hom analogues with dual factors.
#assert_proved GroupIso.Classical.family_finite_gl_hom_dual GroupIso.Classical.glHomG
  GroupIso.Classical.covHomG GroupIso.Classical.compMat_split
  GroupIso.F1ClCoh.pairReindex GroupIso.F1ClCoh.conj_transport GroupIso.F1ClCoh.comm_iff_conj
  GroupIso.F1ClCoh.splitArrow GroupIso.F1ClCoh.splitWords GroupIso.F1ClCoh.shapeDim_single
  GroupIso.F1ClCoh.wordsC GroupIso.F1ClCoh.toMatrix'_glTensorRep
  GroupIso.F1ClCoh.toMatrix_twistTensorAct

-- `tensor:insertion-support`, prime-field descent of the pairing submodule.
#assert_proved GroupIso.Classical.tensor_insertion_support_descent

end GroupIso.Verification
