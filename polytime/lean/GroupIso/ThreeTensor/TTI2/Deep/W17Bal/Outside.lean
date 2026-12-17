import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Rest
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupExit
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupPoly

/-!
# The balanced one-pair pattern outside the explicitly tested domain

The balanced one-pair pattern of `tensor:affine-reduction` on the inputs
whose source and target both lie outside the explicitly tested domain of
`TTI2/Deep/W17Bal/Main.lean`:

* `outWith C algR`: the tuple tests of the source and the target (`W17Bal.tupA`); emptiness when
  they differ (`tensor:affine-reduction`), and `algR` otherwise;
* `outWith_polyTime`: it is polynomial-time when `algR` is;
* `bal_outside`: proved from `W17Bal.bal_rest` (the inputs with the same result of the tuple tests,
  in turn reduced to the algorithmic sub-step `W17Bal.bal_vals`: the bad-tuple family and the
  field-value maps, `tensor:affine-reduction`), with the emptiness exit `W17Bal.tupEmpty_ok`.
-/

namespace GroupIso.W17Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (lcC1 tCall zeroC qx_polyTime)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK balB)

/-- **The tuple tests, then `algR`** (`tensor:affine-reduction`: "If precisely one tensor has such a
tuple, return emptiness"). -/
noncomputable def outWith (C : ℕ) (algR : CallSt → ExtOut) (g : CallSt) : ExtOut :=
  if (tupA C g.1 g.1.x == tupA C g.1 g.1.y) then algR g else emptyExt

/-- **`outWith C algR` is computed in polynomial time** when `algR` is. -/
theorem outWith_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algR : CallSt → ExtOut}
    (hR : ComputableInPolyTime algR encCallSt encExtOut) :
    ComputableInPolyTime (outWith C algR) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hx := (tupA_polyTime hC).comp (g := fun g : CallSt => (g.1, g.1.x))
    (hI.prod (qx_polyTime.comp hI))
  have hy := (tupA_polyTime hC).comp (g := fun g : CallSt => (g.1, g.1.y))
    (hI.prod (GroupIso.W15Alt.qy_polyTime.comp hI))
  simp only [Function.comp_def] at hx hy
  have he : ComputableInPolyTime (fun g : CallSt => tupA C g.1 g.1.x == tupA C g.1 g.1.y)
      encCallSt encBool := by
    clear hI hR
    polytime
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  unfold outWith
  exact ComputableInPolyTime.ite he hR h0

/-- **The balanced one-pair pattern outside the explicitly tested domain** (`tensor:affine-reduction`
for one pair with a smaller or equal unpaired argument, with
`tensor:balanced-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and
`tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algO` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, if neither the source nor the target lies in the explicitly tested domain
(`inOmA = false`: some mark `ξ` of the unpaired argument has no scalar `c ∈ 𝕂 = End_D(V_j)` with
`3 rank(T(ξ) - c N₀) < d_j`), then `algO g` meets `W16Pair.ExtOK`.

This is the statement of `W16Pair.balanced_alt` restricted to these inputs (the rest of
`balanced_alt` is proved, `TTI2/Deep/W17Bal/`).

Reduced to `W17Bal.bal_rest` (itself reduced to the algorithmic sub-step `W17Bal.bal_vals`): the
tuple tests of every triple of marks for both tensors are computed (`W17Bal.tupA`,
`W17Bal.tupB_iff`), and when exactly one tensor has a failing triple the transporter is empty
(`W17Bal.tupEmpty_ok`; `tensor:affine-reduction`); the inputs with the same result of the tuple tests
(the bad-tuple family and the field-value maps, `tensor:affine-reduction`) are `W17Bal.bal_rest`. -/
theorem bal_outside : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algO : CallSt → ExtOut,
    ComputableInPolyTime algO encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      inOmA C (tCall C f).1 (tCall C f).1.x = false →
      inOmA C (tCall C f).1 (tCall C f).1.y = false →
      ExtOK R C f (algO (tCall C f)) := by
  obtain ⟨CR, hR⟩ := bal_rest
  refine ⟨max lcC1 CR, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algR, hRp, hRs⟩ := hR C (le_trans (le_max_right _ _) hC)
  refine ⟨outWith C algR, outWith_polyTime hC1 hRp, fun R f hf hz hx h1 hb hox hoy => ?_⟩
  unfold outWith
  by_cases he : tupA C (tCall C f).1 (tCall C f).1.x = tupA C (tCall C f).1 (tCall C f).1.y
  · rw [ite_eq_left (by simp [he])]
    exact hRs R f hf hz hx h1 hb hox hoy he
  · rw [ite_eq_right (by simpa using he)]
    obtain ⟨i, hi, hpi, hpo, -, -⟩ := balB_unique hb
    refine tupEmpty_ok hC1 hf hi hpi hpo ?_
    rwa [← tupA_eq hi hpi hpo, ← tupA_eq hi hpi hpo]

end GroupIso.W17Bal
