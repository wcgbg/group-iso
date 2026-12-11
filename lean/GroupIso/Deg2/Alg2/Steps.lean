import GroupIso.Deg2.Alg2.Flag
import GroupIso.Deg2.Alg2.Split
import GroupIso.Deg2.Alg3.Steps

/-!
# Steps R1 and R3 of the recursive transporter

`rewrite:step-flag` (step R1 of `rewrite:common-algorithm`) and `rewrite:common-algorithm` (step R3). The
statements of `step_flag` and `step_split` (used by `recursion_template`, `Deg2/Alg/Main.lean`),
with the definitions of `Deg2/Alg/Steps.lean`. They are proved from the sub-steps of
`Deg2/Alg2/Flag.lean` (`flag_find`, `fibre_call`) and `Deg2/Alg2/Split.lean` (`sel_stab`,
`sel_children`, proved in `Deg2/Alg3/`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- **Step R1 of `rewrite:common-algorithm`** (algorithmic sub-step: `rewrite:step-flag`, with the
flags of `thm:group-1`(1) and the quotient coordinates of `transport:current-filtration`, `transport:selected-coordinates-splitting-parameter`, `transport:current-filtration`). Compute composition flags of the active factors and the induced flag
`0 = Q_0 < ⋯ < Q_ℓ = Q` of the current quotient. If `ℓ ≥ 2`, return the split plan with the single
coset `H` (`H' = H`): the quotient call on `Q/Q_{ℓ-1}` with source and target `x + Q_{ℓ-1}`,
`y + Q_{ℓ-1}`, and the fibre call on `Q_{ℓ-1}` with group `K`, source `0`, target `α_{a⁻¹}(y) - x`
and action `β_k(z) = L_k z + α_k(x) - x`. Both dimensions are positive and add to `m`. If `ℓ = 1`,
return the call expressed in its single grade, with the active factors replaced by their
composition factors. -/
theorem step_flag (r : ℕ) (hr : 2 ≤ r) : ∃ (flag : CallSt → Option Plan × CallSt) (q : QAlg)
    (fa : FAlg),
    ComputableInPolyTime flag encCallSt (encPair (encOption encPlan) encCallSt) ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 1 ≤ mOf f →
      (∀ pl, (flag f).1 = some pl → SplitOK R f pl q fa ∧ SplitW R f pl q fa 1 1 ∧
        pl.1.length = 1 ∧ 1 ≤ mOf (q (f, pl, 0)) ∧ mOf (q (f, pl, 0)) < mOf f) ∧
      ((flag f).1 = none → FlagSingle R f (flag f).2) :=
  GroupIso.Deg2.Alg2.step_flag' r hr

/-- **Step R3 of `rewrite:common-algorithm`** (algorithmic sub-step: `rewrite:common-algorithm`, with
`transport:balanced`, the selected-coordinate presentation of `transport:reset`, and the set stabilizer and transversal by the permutation-group operations of
`struct:permutation-operations`). For `b ≥ 3r`: choose `i` with maximal `b_i` and
`A ⊆ I_i` with `|A| = ⌊b_i/2⌋`, compute `H_A` and a left transversal `r_1, …, r_k` (`k ≤ 2^b`),
and for each coset the quotient call on `Q_A = pr_A(N)/pr_A(P)` with source `q_A(x)` and target
`q_A(α_{r_j⁻¹}(y))`, and after its answer `a_j K_j` the fibre call on
`ker q_A ≅ (N ∩ ker pr_A)/(P ∩ ker pr_A)`. In both children `3r b' ≤ (3r - 1) b`. -/
theorem step_split (r : ℕ) (hr : 2 ≤ r) : ∃ (split : CallSt → Plan) (q : QAlg) (fa : FAlg),
    ComputableInPolyTime split encCallSt encPlan ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 3 * r ≤ bnum f → 1 ≤ mOf f →
      SplitOK R f (split f) q fa ∧ SplitW R f (split f) q fa (3 * r - 1) (3 * r) ∧
        (split f).1.length ≤ 2 ^ bnum f :=
  GroupIso.Deg2.Alg2.step_split' r hr

end GroupIso.Deg2.Alg
