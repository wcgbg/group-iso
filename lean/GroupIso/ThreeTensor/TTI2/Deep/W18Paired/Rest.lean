import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Vals
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupExit
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Glue

/-!
# The patterns with at least two pairs outside the explicitly tested domain

The self-dual and mixed general-linear patterns of `tensor:affine-reduction` on the inputs whose source and target both lie outside the explicitly tested domain
`Ω = ⋂_{B_i ≠ 0} Ω_i` of `TTI2/Deep/W18Paired/Main.lean`:

* `outWithM C algV`: the projected tuple tests of the source and the target (`W18Paired.tupM`);
  emptiness when they differ (`tensor:affine-reduction`), and `algV` otherwise;
* `outWithM_polyTime`: it is polynomial-time when `algV` is;
* `paired_rest`: proved from `W18Paired.paired_vals` (the bad-tuple family and the field-value
  maps, `tensor:affine-reduction`; itself proved modulo the algorithmic sub-step
  `W18Paired.paired_core`), with the emptiness exit `W18Paired.tupMEmpty_ok`.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (lcC1 tCall zeroC qx_polyTime)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK manyB)
open GroupIso.W17Bal (emptyExt)

/-- **The projected tuple tests, then `algV`** (`tensor:affine-reduction`: "If precisely one tensor
has such a tuple, return emptiness"). -/
noncomputable def outWithM (C : ℕ) (algV : CallSt → ExtOut) (g : CallSt) : ExtOut :=
  if (tupM C g.1 g.1.x == tupM C g.1 g.1.y) then algV g else emptyExt

/-- **`outWithM C algV` is computed in polynomial time** when `algV` is. -/
theorem outWithM_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algV : CallSt → ExtOut}
    (hV : ComputableInPolyTime algV encCallSt encExtOut) :
    ComputableInPolyTime (outWithM C algV) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hx : ComputableInPolyTime (fun g : CallSt => tupM C g.1 g.1.x) encCallSt encBool :=
    (tupM_polyTime hC).comp (g := fun g : CallSt => (g.1, g.1.x)) (hI.prod (qx_polyTime.comp hI))
  have hy : ComputableInPolyTime (fun g : CallSt => tupM C g.1 g.1.y) encCallSt encBool :=
    (tupM_polyTime hC).comp (g := fun g : CallSt => (g.1, g.1.y))
      (hI.prod (GroupIso.W15Alt.qy_polyTime.comp hI))
  have hb : ComputableInPolyTime (fun q : Bool × Bool => q.1 == q.2) (encPair encBool encBool)
      encBool := by polytime
  have he : ComputableInPolyTime (fun g : CallSt => tupM C g.1 g.1.x == tupM C g.1 g.1.y)
      encCallSt encBool := hb.comp (g := fun g : CallSt => (tupM C g.1 g.1.x, tupM C g.1 g.1.y))
    (hx.prod hy)
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  unfold outWithM
  exact ComputableInPolyTime.ite he hV h0

/-- **The patterns with at least two pairs outside the explicitly tested domain** (`tensor:affine-reduction` for the self-dual and mixed general-linear patterns of
`tensor:pairing-coordinate-formulas`(i), (ii) `tensor:pairing-coordinate-formulas`, with the projected operators of
`tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients` and
`tensor:g7-field-value-exits`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algR` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f`, if the listed translations are not
all zero, both direct tests of `tensor:affine-direct-exits` fail, at least two pairs of arguments
are paired (`manyB`), and neither the source nor the target lies in the explicitly tested domain
`Ω` (`inOmM = false`: for some `i` with `B_i ≠ 0` some mark `ξ` of the argument `i` has no scalar
`c ∈ 𝕂 = End_D(V_j)` with `3 defect(T(ξ) - c N₀) < d_j`, the defect measuring the operator modulo
the insertions of the other pairs, `W18Paired.Good2`), then `algR g` meets `W16Pair.ExtOK`.

This is the statement of `W16Pair.paired_alt` restricted to these inputs (the rest is proved in
`TTI2/Deep/W18Paired/`: the source in `Ω` gives the target test and the scalar pairing
parameters, `W18Paired.extM_ok`, and the target alone in `Ω` gives emptiness,
`W18Paired.emptyM_ok`); the full alternative `ExtOK` is kept.

Proved from `W18Paired.paired_vals` (proved modulo the algorithmic sub-step
`W18Paired.paired_core`): the projected tuple tests of every
triple of admissible marks in every orientation with `B_i ≠ 0` are computed for both tensors
(`W18Paired.tupM`, `W18Paired.tupM_iff`), and when exactly one tensor has a failing triple the
transporter is empty (`W18Paired.tupMEmpty_ok`; the projected algebras are unchanged by `J(Z)` and
conjugated by the action, `W18Paired.tAlgP_addJ`, `W18Paired.tAlgP_act`). In the paper these
inputs are handled as follows:

* the tuple tests (`tensor:affine-reduction`): if precisely one tensor has a tuple of at most three
  marks without a field quotient whose annihilator has `𝔽`-dimension at least `a - ⌊a/32⌋`,
  emptiness;
* if both have one (`tensor:affine-reduction`): fix a failing source tuple, compute its mark
  transporter `r H₀` and, for each of the at most `p^{6s}` target tuples, the degree-`2`
  comparison of the observations `ε(x)`, `ε(α_{r^{-1}}(y))` of the projected operators; the
  nonempty answers are the bad-tuple family, with the charge `W14G7P.TupleCharge`;
* if neither has one (`tensor:affine-reduction`): the compatible field-value maps; unequal common
  field degrees give emptiness, and a nonzero map gives, by `tensor:g7-field-value-exits`, one
  proper-subgroup coset or a complete degree-`2` answer;
* if every orientation has zero quotient-value map (`tensor:affine-reduction`), the source lies in the
  paper's explicitly tested domain; see the remark in `W18Paired.paired_core`. -/
theorem paired_rest : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algR : CallSt → ExtOut,
    ComputableInPolyTime algR encCallSt encExtOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
      inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false →
      ExtOK R C f (algR (tCall C f)) := by
  obtain ⟨CV, hV⟩ := paired_vals
  refine ⟨max lcC1 CV, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algV, hVp, hVs⟩ := hV C (le_trans (le_max_right _ _) hC)
  refine ⟨outWithM C algV, outWithM_polyTime hC1 hVp, fun R f hf hz hx h1 hm hox hoy => ?_⟩
  unfold outWithM
  by_cases he : tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y
  · rw [ite_eq_left (by simp [he])]
    exact hVs R f hf hz hx h1 hm hox hoy he
  · rw [ite_eq_right (by simpa using he)]
    exact tupMEmpty_ok hC1 hf he

end GroupIso.W18Paired
