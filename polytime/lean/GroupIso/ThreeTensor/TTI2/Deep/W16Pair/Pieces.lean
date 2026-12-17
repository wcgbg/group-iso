import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Poly
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Outside
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Rest

/-!
# Step G7: the pairing alternatives, one sub-step per pairing pattern

The case analysis of `tensor:affine-reduction` (proof of `tensor:affine-reduction`) between the
direct tests and the parameter comparison (`tensor:affine-reduction`) starts by computing the pairing
spaces and selecting the pattern from them (`tensor:affine-reduction`, `tensor:what-failed-scalar-test-returns`). The algorithmic
sub-steps of the three patterns that reach this point:

* `unbalanced_alt`: one paired pair and a larger unpaired argument,
  `tensor:g7-unbalanced-pairing` (`tensor:paired-pair-larger-unpaired-argument`; used at `tensor:affine-reduction`);
* `balanced_alt`: one paired pair and a smaller or equal unpaired argument (`tensor:affine-reduction`, with `tensor:balanced-pairing-contractions`, `tensor:G7-proof`), up to the target test;
* `paired_alt`: at least two paired pairs, the self-dual and mixed general-linear patterns
  (`tensor:affine-reduction`, with `tensor:projected-pairing-contractions`, `tensor:G7-proof`, and
  `tensor:scalar-pairing-extraction`, `tensor:G7-proof`), up to the target test; reduced to the
  algorithmic sub-step `W18Paired.paired_core` (`TTI2/Deep/W18Paired/`).

The pattern without pairing does not occur after the direct tests (`W16Pair.noPairB_false`), and
the target test is proved (`W16Pair.extFin_ok`), in `TTI2/Deep/W16Pair/Glue.lean`.
-/

namespace GroupIso.W16Pair

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)

/-- **The unbalanced one-pair pattern** (algorithmic sub-step: `tensor:g7-unbalanced-pairing`, statement of `tensor:g7-unbalanced-pairing`, proof of `tensor:g7-unbalanced-pairing`, used at `tensor:affine-reduction`; with
`tensor:g7-offdiagonal-progress`, `tensor:g7-canonical-boundary`,
`transport:frames` and `transport:degree-two-evaluation`; the charges `tensor:affine-reduction` and
`tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algU` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f` produced by Step G6, if the listed
translations are not all zero, both direct tests of `tensor:affine-direct-exits` fail
(`W12G7.exitC g = none`, `W15Alt.exitIB C g.1 = false`), and exactly one pair of arguments is
paired with the unpaired argument of greater prime-field dimension than both paired ones
(`unbalB`), then `algU g` is a correct outcome (`W14G7P.AltOK`) and, in the format of exits (a),
(b), has the charge of the paper (`W14G7P.G7Charge`): emptiness, a complete degree-`2` answer
(`tensor:g7-unbalanced-pairing`), a single proper-subgroup coset (`tensor:g7-unbalanced-pairing`), or the high-rank marked family of at most
`p^{2b}` cosets of one proper subgroup with the loss of `ν` of
`tensor:g7-offdiagonal-progress` (`tensor:g7-unbalanced-pairing`; `W14G7P.NuCharge`). -/
theorem unbalanced_alt : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algU : CallSt → AltOut,
    ComputableInPolyTime algU encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → unbalB C (tCall C f).1 = true →
      AltOK R (tCall C f) (algU (tCall C f)) ∧
        ((algU (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algU (tCall C f)).2)) :=
  GroupIso.W17Unbal.unbalanced_alt_main

/-- **The balanced one-pair pattern, up to the target test** (`tensor:affine-reduction` for one pair with a smaller or equal unpaired argument, with
`tensor:balanced-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients`,
`tensor:g7-field-value-exits` and the one-pair version of
`tensor:scalar-pairing-extraction`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algB` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, and exactly one pair of
arguments is paired with the unpaired argument not of greater prime-field dimension than both
paired ones (`balB`), then `algB g` is correct before the target test (`ExtOK`): an outcome of the
tuple tests (emptiness or the bad-tuple family, `tensor:affine-reduction`) or of the field-value maps
(emptiness for unequal field degrees, a proper-subgroup coset or a complete answer, `tensor:affine-reduction`),
correct and with its charge; or, when every quotient-value map is zero, the result of the test
`y ∈ Ω` of the target for the explicitly tested domain `Ω ∋ x` with its separating map, and the
scalar pairing parameters when that test succeeds (`tensor:affine-reduction`).

Reduced to the algorithmic sub-step `W17Bal.bal_vals` (`TTI2/Deep/W17Bal/`): the explicitly
tested domain of `tensor:balanced-pairing-contractions` (`tensor:mixed-general-linear-pattern`) is proved, in the
form `Ω = {t : every mark ξ has a scalar c ∈ 𝕂 with 3 rank(t(ξ) - c N₀) < d_j}`
(`𝕂 = End_D(V_j) ⊇ 𝔽`), which contains the paper's domain, with `π(t)` the tensor of the scalars
`c_t(e_k) N₀` (`W17Bal.extI_ok`), and emptiness when only the target lies in `Ω`
(`W17Bal.emptyExt_ok`); for the inputs with source and target outside `Ω` (`W17Bal.bal_outside`)
the tuple tests of every triple of marks are computed and give emptiness when exactly one tensor
has a failing triple (`W17Bal.tupEmpty_ok`, `tensor:affine-reduction`); on the remaining inputs
(`W17Bal.bal_rest`) the source and the target each have a mark with a nonzero quotient-value map
(`W17Bal.nzA_of`, `tensor:affine-reduction`), and these inputs (the bad-tuple family and the
field-value maps, `tensor:affine-reduction`) are `W17Bal.bal_vals`. -/
theorem balanced_alt : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algB : CallSt → ExtOut,
    ComputableInPolyTime algB encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      ExtOK R C f (algB (tCall C f)) := by
  obtain ⟨CO, hO⟩ := GroupIso.W17Bal.bal_outside
  refine ⟨max GroupIso.W9Deep.lcC1 CO, fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algO, hOp, hOs⟩ := hO C (le_trans (le_max_right _ _) hC)
  exact ⟨GroupIso.W17Bal.balWith C algO, GroupIso.W17Bal.balWith_polyTime hC1 hOp,
    fun R f hf hz hx h1 hb => GroupIso.W17Bal.balWith_ok hC1 hf hb (hOs R f hf hz hx h1 hb)⟩

/-- **The patterns with at least two paired pairs, up to the target test** (`tensor:affine-reduction` for the self-dual and mixed general-linear patterns of
`tensor:pairing-coordinate-formulas`(i), (ii) `tensor:pairing-coordinate-formulas`, with `tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative`, `tensor:g7-centralizer-progress`,
`tensor:compatible-field-quotients`, `tensor:g7-field-value-exits`,
`tensor:scalar-pairing-extraction` and `tensor:g7-canonical-boundary`; the charges
`tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algM` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, and at least two pairs of
arguments are paired (`manyB`), then `algM g` is correct before the target test (`ExtOK`): an
outcome of the tuple tests with the projected operators (emptiness or the bad-tuple family,
`tensor:affine-reduction`) or of the field-value maps (emptiness for unequal field degrees, a proper-subgroup
coset or a complete answer, `tensor:affine-reduction`), correct and with its charge; or, when every
quotient-value map is zero, the result of the test `y ∈ Ω` of the target for the explicitly
tested domain `Ω ∋ x` of `tensor:scalar-pairing-extraction` (or its mixed general-linear version)
with its separating map, and the scalar pairing parameters when that test succeeds
(`tensor:affine-reduction`).

Reduced to the algorithmic sub-step `W18Paired.paired_core` (`TTI2/Deep/W18Paired/`): the
explicitly tested domain is proved, in the form `Ω = ⋂_{B_i ≠ 0} Ω_i`, where `Ω_i` (slices along
`i`, operators of the marks `ξ` of the argument `i` measured modulo the insertions of the other
pairs, as the projections of `tensor:projected-pairing-contractions` do, `tensor:removing-pairing-terms-from-marked-contractions`, `tensor:projected-pairing-contractions`) is
the set of tensors for which every mark has a scalar `c ∈ 𝕂 = End_D(V_j)` with
`3 defect(T(ξ) - c N₀) < d_j`, with `π = Σ_{B_i ≠ 0} π_i`, `π_i(t)` the tensor of the scalars
`c_t(e_k) N₀` (the three orientations of `tensor:scalar-pairing-extraction`; `W18Paired.extM_ok`), and emptiness when only the target lies in `Ω`
(`W18Paired.emptyM_ok`); for the inputs with source and target outside `Ω`
(`W18Paired.paired_rest`) the projected tuple tests of every triple of admissible marks
`v = (ξ, η)` (`P_v` the projection onto `N₀(W_ξ ∩ W_η)` along `U_ξ + U_η`, `tensor:removing-pairing-terms-from-marked-contractions`)
are computed in every orientation with `B_i ≠ 0` and give emptiness when exactly one tensor has a
failing triple (`W18Paired.tupMEmpty_ok`, `tensor:affine-reduction`); for the inputs with equal tests
(`W18Paired.paired_vals`) the marks with a scalar are listed in every orientation with `B_i ≠ 0`,
and spans of different dimensions give emptiness and a proper nonzero span gives one coset of a
proper subgroup (`W18Paired.kerO_ok`, the first case of `tensor:g7-field-value-exits`); the remaining inputs (the bad-tuple family and the injective field-value maps,
`tensor:affine-reduction`) are `W18Paired.paired_core`. The subspace transporter of that exit uses
`Deg2.transport_frames`, which rests on the §6 sub-step `W11Cogen.twoEnvCover_alg_same`, as Step
T4 does. -/
theorem paired_alt : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algM : CallSt → ExtOut,
    ComputableInPolyTime algM encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      ExtOK R C f (algM (tCall C f)) := by
  obtain ⟨CR, hR⟩ := GroupIso.W18Paired.paired_rest
  refine ⟨max GroupIso.W9Deep.lcC1 CR, fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algR, hRp, hRs⟩ := hR C (le_trans (le_max_right _ _) hC)
  exact ⟨GroupIso.W18Paired.pairedWith C algR, GroupIso.W18Paired.pairedWith_polyTime hC1 hRp,
    fun R f hf hz hx h1 hm => GroupIso.W18Paired.pairedWith_ok hC1 hf
      (fun hx' hy' => hRs R f hf hz hx h1 hm hx' hy')⟩

end GroupIso.W16Pair
