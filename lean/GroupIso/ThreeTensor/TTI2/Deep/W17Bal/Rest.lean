import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Vals

/-!
# The balanced one-pair pattern after the emptiness exit of the tuple tests

The balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`): the inputs whose source and target both lie outside the explicitly
tested domain of `TTI2/Deep/W17Bal/Main.lean` and have the same result of the tuple tests
(`W17Bal.tupA`, `TTI2/Deep/W17Bal/TupAlg.lean`).

* `bal_rest`: proved from the algorithmic sub-step `W17Bal.bal_vals` (the bad-tuple family when both
  tensors have a failing triple, and the field-value maps when neither has one), since the source
  and the target each have a mark with a nonzero quotient-value map (`W17Bal.nzA_of`, `tensor:affine-reduction`).
-/

namespace GroupIso.W17Bal

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK balB)

/-- **The balanced one-pair pattern after the emptiness exit of the tuple tests** (`tensor:affine-reduction` for one pair with a smaller or equal unpaired argument, with
`tensor:balanced-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and
`tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algR` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, if neither the source nor the target lies in the explicitly tested domain
(`inOmA = false`: some mark `ξ` of the unpaired argument has no scalar `c ∈ 𝕂 = End_D(V_j)` with
`3 rank(T(ξ) - c N₀) < d_j`) and the tuple tests of the source and the target agree (`tupA` tests
whether some triple of marks `S` has a tuple algebra `⟨𝕂, T(ξ) N₀^{-1} : ξ ∈ S⟩` without a field
quotient whose annihilator has dimension at least `f (a - ⌊a/32⌋)`; so either both tensors have
such a failing triple or neither has one), then `algR g` meets `W16Pair.ExtOK`.

This is the statement of `W16Pair.balanced_alt` restricted to these inputs (the rest is proved in
`TTI2/Deep/W17Bal/`).

Reduced to the algorithmic sub-step `W17Bal.bal_vals` (the bad-tuple family, `tensor:affine-reduction`, and the field-value maps, `tensor:affine-reduction`): the case of zero quotient-value maps does
not occur here (`tensor:affine-reduction`). If every singleton quotient value of the source lay in
`𝕂`, then every `T(ξ) N₀^{-1}` would be a scalar of `𝕂` up to rank at most `f ⌊a/32⌋ < d_j/3`
(`a` the `𝔽`-dimension and `d_j = f a` the prime-field dimension of `V_j`, `f = dim 𝕂` dividing
`d_j`), and the source would lie in the explicitly tested domain; the same holds for the target
(`W17Bal.nzA_of`). -/
theorem bal_rest : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algR : CallSt → ExtOut,
    ComputableInPolyTime algR encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      tupA C (tCall C f).1 (tCall C f).1.x = tupA C (tCall C f).1 (tCall C f).1.y →
      ExtOK R C f (algR (tCall C f)) := by
  obtain ⟨CV, hV⟩ := bal_vals
  refine ⟨max GroupIso.W9Deep.lcC1 CV, fun C hC => ?_⟩
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algR, hRp, hRs⟩ := hV C (le_trans (le_max_right _ _) hC)
  exact ⟨algR, hRp, fun R f hf hz hx h1 hb hox hoy he =>
    hRs R f hf hz hx h1 hb hox hoy he (nzA_of hC1 hf hb hox) (nzA_of hC1 hf hb hoy)⟩

end GroupIso.W17Bal
