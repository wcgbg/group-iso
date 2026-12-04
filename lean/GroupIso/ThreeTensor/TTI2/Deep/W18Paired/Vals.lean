import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Core
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.KernPoly

/-!
# The patterns with at least two pairs: the bad-tuple family and the field-value maps

The self-dual and mixed general-linear patterns of `tensor:affine-reduction` on the inputs whose source and target both lie outside the explicitly tested domain
`Ω = ⋂_{B_i ≠ 0} Ω_i` of `TTI2/Deep/W18Paired/Main.lean` and have the same result of the projected
tuple tests (`W18Paired.tupM`, `TTI2/Deep/W18Paired/TupAlg.lean`).

* `paired_vals`: proved using `W18Paired.paired_core` (the bad-tuple family
  and the injective field-value maps) with the exit of the marks with a scalar
  (`W18Paired.kerWith`, `W18Paired.kerWith_ok`, `TTI2/Deep/W18Paired/Kern.lean`: the first case of
  `tensor:g7-field-value-exits`), the algorithm of `transport:frames` being
  obtained from `Deg2.transport_frames`.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (lcC1 tCall zeroC)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB)

/-- **The bad-tuple family and the field-value maps of the patterns with at least two pairs**
(`tensor:affine-reduction` for the self-dual and mixed general-linear patterns of
`tensor:pairing-coordinate-formulas`(i), (ii) `tensor:pairing-coordinate-formulas`, with the projected operators of
`tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and
`tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algR` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, at least two pairs of arguments
are paired (`manyB`), neither the source nor the target lies in the explicitly tested domain `Ω`
(`inOmM = false`), and the projected tuple tests of the source and the target agree (`tupM`), then
`algR g` meets `W16Pair.ExtOK`. This is the statement of `W16Pair.paired_alt` restricted to these
inputs.

The algorithm uses `W18Paired.paired_core`. For each orientation `i` with `B_i ≠ 0`, it lists
the source and target marks of `V_i` that admit a scalar by the defect test `W18Paired.Good2`.
The exit uses the spans of these sets (`W18Paired.zSet2`); a span of different
dimensions gives emptiness, and a proper nonzero span of the source gives the subspace transporter
of the complements, one coset of a proper subgroup (`tensor:g7-field-value-exits`, `W18Paired.kerO_ok`).
`paired_core` treats the remaining inputs; its docstring explains how the case split by the Lean
tests relates to the paper's. -/
theorem paired_vals : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algR : CallSt → ExtOut,
    ComputableInPolyTime algR encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
      ExtOK R C f (algR (tCall C f)) := by
  obtain ⟨C₀, hfr0⟩ := GroupIso.Deg2.transport_frames 2 0 0 1
  obtain ⟨fr, hfrP, hfr⟩ := hfr0 C₀ le_rfl
  obtain ⟨CK, hK⟩ := paired_core
  refine ⟨max lcC1 CK, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algK, hKp, hKs⟩ := hK C (le_trans (le_max_right _ _) hC)
  exact ⟨kerWith fr C algK, kerWith_polyTime hC1 hfrP hKp,
    fun R f hf hz hx h1 hm hox hoy he => kerWith_ok hfr hC1 hf
      (fun k0 k1 k2 => hKs R f hf hz hx h1 hm hox hoy he k0 k1 k2)⟩

end GroupIso.W18Paired
