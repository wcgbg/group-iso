import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Kern
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Glue

/-!
# The patterns with at least two pairs: the bad-tuple family and the remaining field-value maps

The remaining cases of the self-dual and mixed general-linear patterns of
`tensor:affine-reduction`: the inputs whose source and target both lie
outside the explicitly tested domain `Ω = ⋂_{B_i ≠ 0} Ω_i` of `TTI2/Deep/W18Paired/Main.lean`,
have the same result of the projected tuple tests (`W18Paired.tupM`,
`TTI2/Deep/W18Paired/TupAlg.lean`) and at which no orientation has the exit of the marks with a
scalar (`W18Paired.kerB`, `TTI2/Deep/W18Paired/Kern.lean`).

* `paired_core`: the bad-tuple family (`tensor:field-quotient-alternative`(ii),
  `tensor:g7-centralizer-progress`), and the injective field-value maps
  (`tensor:compatible-field-quotients`, `tensor:projected-pairing-contractions`, the second case of
  `tensor:g7-field-value-exits`). Reduced (`TTI2/Deep/W19Paired/`): the dispatch by the projected
  tuple test of the source (`W19Paired.pairedCore`), the bad-tuple family `W19Paired.paired_bad`
  and `W19Paired.paired_noFail` for the inputs without a failing triple. The latter uses
  `W20PNoFail.paired_noFail_gl` for the mixed general-linear pattern (`TTI2/Deep/W21PGL/`).
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB)

/-- **The bad-tuple family and the injective field-value maps of the patterns with at least two
pairs** (`tensor:affine-reduction` for the self-dual and mixed general-linear
patterns of `tensor:pairing-coordinate-formulas`(i), (ii) `tensor:pairing-coordinate-formulas`, with the projected operators of
`tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and the second
case of `tensor:g7-field-value-exits`, proof of `tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and
`tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algR` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, at least two pairs of arguments
are paired (`manyB`), and

* neither the source nor the target lies in the explicitly tested domain `Ω` (`inOmM = false`:
  for some `i` with `B_i ≠ 0` some mark `ξ` of the argument `i` has no scalar
  `c ∈ 𝕂 = End_D(V_j)` with `3 defect(T(ξ) - c N₀) < d_j`, the defect measuring the operator
  modulo the insertions of the other pairs, `W18Paired.Good2`),
* the projected tuple tests of the source and the target agree (`tupM` tests whether some
  orientation `i` with `B_i ≠ 0` has a triple of admissible marks `v = (ξ, η)` whose projected
  algebra `alg(𝕂, P_v, P_v M(ξ_v) P_v)` has no field quotient with annihilator of dimension at
  least `f (a - ⌊a/32⌋)`, `W18Paired.TFailP`), and
* no orientation has the exit of the marks with a scalar (`kerB = false` for `i = 0, 1, 2`: for
  every `i` with `B_i ≠ 0`, the marks of `V_i` with a scalar (`W18Paired.zSet2`) span subspaces of
  the same dimension for the source and the target, and that span is zero or all of `V_i^*`),

then `algR g` meets `W16Pair.ExtOK`.

This is the statement of `W16Pair.paired_alt` restricted to these inputs (the rest is proved in
`TTI2/Deep/W18Paired/`: the source in `Ω` gives the target test and the scalar pairing
parameters, `W18Paired.extM_ok`; the target alone in `Ω` gives emptiness, `W18Paired.emptyM_ok`;
unequal tuple tests give emptiness, `W18Paired.tupMEmpty_ok`; spans of the marks with a scalar of
different dimensions give emptiness, and a proper nonzero span gives one coset of a proper
subgroup, `W18Paired.kerO_ok`); the full alternative `ExtOK` is kept, so the statement is true
whenever `paired_alt` is.

The Lean test `tupM` is on admissible marks. A triple with a nonadmissible mark passes by
definition (`W18Paired.TPassP`). In the self-dual case, `W20PNoFail.sd_marks` supplies the
admissible marks needed to construct the field-value system. For that system,
`W20PNoFail.lam_of_good2` and `W20PNoFail.good2_of_lam` identify the scalar marks with the
kernel modulo `𝕂`. `W20PNoFail.sd_cands` uses the full-span and proper-span tests to obtain
injectivity in the case that reaches the field-value comparison.

Proved using `Deg2.transport_degree_two_evaluation`. The algorithm is
`W19Paired.pairedCore` (`TTI2/Deep/W19Paired/Glue.lean`): if the source has a failing triple of
admissible marks (`tupM = true`), the bad-tuple family `W19Paired.paired_bad` (the candidate cosets
of one degree-2 comparison of the marks and of the projected observations modulo `𝕂 P_v N₀` per
candidate image, computed as the union of exact comparisons over the scalar triples, with the
progress `W19Paired.paired_natSmall`); otherwise `W19Paired.paired_noFail`. In the mixed
general-linear pattern no mark with a nonzero vector is admissible in the Lean test, so `tupM` is
false there and the whole pattern is in `paired_noFail`, where it is `W20PNoFail.paired_noFail_gl`
with the paper's marks `(x, φ)` and their own tuple test, bad-tuple family `W21PGL.gl_bad` and
field-value maps (see its docstring). -/
theorem paired_core : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algR : CallSt → ExtOut,
    ComputableInPolyTime algR encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
      kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
      kerB C (tCall C f).1 2 = false →
      ExtOK R C f (algR (tCall C f)) := by
  obtain ⟨CB, hB⟩ := GroupIso.W19Paired.paired_bad
  obtain ⟨CV, hV⟩ := GroupIso.W19Paired.paired_noFail
  refine ⟨max GroupIso.W9Deep.lcC1 (max CB CV), fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algB, hBp, hBs⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨algV, hVp, hVs⟩ := hV C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨GroupIso.W19Paired.pairedCore C algB algV,
    GroupIso.W19Paired.pairedCore_polyTime hC1 hBp hVp,
    fun R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 => ?_⟩
  exact GroupIso.W19Paired.pairedCore_ok
    (fun ht => hBs R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 ht)
    (fun ht => hVs R f hf hz hx h1 hm hox hoy hte hk0 hk1 hk2 ht)

end GroupIso.W18Paired
