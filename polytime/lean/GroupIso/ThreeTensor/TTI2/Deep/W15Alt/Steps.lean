import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Main
import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Glue

/-!
# Step G7: the two sub-steps of the case analysis of `tensor:affine-reduction`

The proof of `W14G7P.g7_alt_paper` (`tensor:affine-reduction`, proof of `tensor:affine-reduction`) rests on two algorithmic sub-steps, the first of which is proved
(`TTI2/Deep/W16Jz/`):

* `jz_presentation`: the comparisons inside the pairing submodule `J(Z)` have a controlled
  degree-`2` presentation: that of `𝒮` from `tensor:affine-normalization`,
  passed to the quotient `𝒮/ker 𝒥 ≅ J(Z)`. With `transport:degree-two-evaluation`
  it solves them (`jz_transporter`, `TTI2/Deep/W15Alt/Jz.lean`); the paper uses this for the
  completion of exit (i) of `tensor:affine-direct-exits` and for the
  parameter comparison of `tensor:affine-parameter-separation`.
* `pairing_alternatives`: the alternatives of the case analysis between the direct tests and the
  parameter comparison (`tensor:affine-reduction`): the pairing spaces in coordinates, the unbalanced
  single pair (`tensor:g7-unbalanced-pairing`), the tuple tests with the bad-tuple family
  (`tensor:field-quotient-alternative`, `tensor:g7-centralizer-progress`), the field-value maps
  (`tensor:compatible-field-quotients`, `tensor:g7-field-value-exits`), and the extraction of the
  scalar pairing parameters (`tensor:scalar-pairing-extraction`, `tensor:g7-canonical-boundary`)
  with the target test. It is reduced to one sub-step per pairing pattern
  (`TTI2/Deep/W16Pair/`).

The rest of the case analysis (exit (i) of `tensor:affine-direct-exits` and the parameter
comparison with its single proper-subgroup coset) is proved in `TTI2/Deep/W15Alt/Glue.lean`.
-/

namespace GroupIso.W15Alt

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf grp tr)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall zeroC)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12G7 (withPts G7Hyp exitC)
open GroupIso.W14G7P (AltOK G7Charge)

/-- **The comparison inside `J(Z)`** at `tCall C f`: the comparison produced by Step G6 with
translations `t`, source `a` and target `b`. -/
noncomputable def jzC (C : ℕ) (f : CallSt) (t : List FVec) (a b : FVec) : CallSt :=
  withPts (tCall C f) (tCall C f).1.N t a b

/-- **The comparisons inside the pairing submodule have a controlled degree-`2` presentation**
(algorithmic sub-step: `tensor:affine-normalization`, statement of `tensor:affine-normalization`:
"`𝒮` has a controlled degree-`2` presentation as in Definition `quadratic:evaluation-problem`",
with its use at `tensor:affine-direct-exits`, `tensor:affine-parameter-separation`: the comparison inside `J(Z)`, pulled back
through `J̄ : 𝒮/ker 𝒥 ≅ J(Z)`, uses its controlled quotient; "the quotient `𝒮/ker 𝒥` inherits the controlled degree-`2` presentation of `𝒮`, including
its actual `H`-action and the translations").

There are constants `r`, `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁` there
are `C₂` and a polynomial-time map `pres` such that, for every root parameter `R` and every call
`f` on which Step G7 runs (`W12G7.G7Hyp R C f`), and for every comparison `g' = jzC C f t a b`
(the comparison `W9Deep.tCall C f` produced by Step G6 with translations `t`, source `a` and target
`b`) satisfying the invariant of the calls whose translation lifts, source and target lie in the
pairing submodule `J(Z)` (`W10Deep.jSpan C f`):

* `pres g'` is a valid instance of `quadratic:evaluation-problem` with `r` positions, constants
  `κ`, `β` and every threshold constant `C' ≥ C₂` (`Deg2.EvalQTMTInst.Valid`);
* every complete answer of `pres g'` (`QTMTInst.SpecFp`) is the complete transporter of `g'` in
  its group (`TransOutSpec`).

Proved in `TTI2/Deep/W16Jz/` (`W16Jz.jz_presentation_main`, with `r = 2`, `κ = 3`, `β = 2`,
`C₁ = W9Deep.lcC1`, `C₂ = 6`): the presentation `W16Jz.jzPres C` lists `𝒮 = ⊕_i B_i ⊗ V_i`
(`tensor:pairing-map-its-parameters`) with the invariant pairings `B_i = (V_j ⊗ V_l)^D` as catalogue modules of one
summand each, `P = ker 𝒥`, `N = 𝒮` and preimages under `𝒥` of the translations and points; the
catalogue bounds of `evaluation:controlled-catalogue` follow from `tensor:pairing-map-its-parameters` (`B_i` is one-dimensional over the field `End_D(V_j^*)`, so the image of `H` on it has
at most `|B_i|²` elements and `dim B_i ≤ dim V_j`). The paper presents `B_i` as a semilinear line;
the weaker conditions of a catalogue module suffice. From it, `jz_transporter`
(`TTI2/Deep/W15Alt/Jz.lean`) solves these comparisons with `transport:degree-two-evaluation`. -/
theorem jz_presentation : ∃ r κ β C₁ : ℕ, ∀ C ≥ C₁, ∃ (C₂ : ℕ)
    (pres : CallSt → GroupIso.Deg2.EvalQTMTInst),
    ComputableInPolyTime pres encCallSt GroupIso.Deg2.EvalQTMTInst.enc ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f → ∀ (t : List FVec) (a b : FVec),
      TInv R (jzC C f t a b) →
      (∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ ch,
        (jzC C f t a b).1.CocycleOK (decFp (pOf f)) ρ ch → ∀ h, ch h ∈ jSpan C f) →
      decVec (decFp (pOf f)) f.1.D a ∈ jSpan C f →
      decVec (decFp (pOf f)) f.1.D b ∈ jSpan C f →
      (∀ C' ≥ C₂, (pres (jzC C f t a b)).Valid r κ β C') ∧
      ∀ out, (pres (jzC C f t a b)).base.SpecFp out →
        GroupIso.TransOutSpec (grp (jzC C f t a b) R.m) (tr (jzC C f t a b) R.m) out :=
  GroupIso.W16Jz.jz_presentation_main

/-- **The pairing alternatives of `tensor:affine-reduction`, up to the scalar pairing
parameters** (algorithmic sub-step: `tensor:affine-reduction`, with `tensor:pairing-coordinate-formulas`, `tensor:g7-unbalanced-pairing`, `tensor:balanced-pairing-contractions`,
`tensor:projected-pairing-contractions`, `tensor:field-quotient-alternative`,
`tensor:g7-centralizer-progress`, `tensor:compatible-field-quotients`,
`tensor:g7-field-value-exits`, `tensor:scalar-pairing-extraction` and
`tensor:g7-canonical-boundary`; the charges `tensor:affine-reduction` and `tensor:g7-image-budget`, with
`tensor:g7-offdiagonal-progress` and the measure `ν` of `tensor:tensor-details`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `alg2` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f` produced by Step G6, if the
listed translations are not all zero, the direct test (ii) of `tensor:affine-direct-exits`
fails (`W12G7.exitC g = none`) and so does its test (i) (some `δ_s = ρ_s(x) + c_s - x` lies
outside `J(Z)`, `exitIB C g.1 = false`), then

* if `alg2 g` returns an outcome `o` of `W14G7P.AltOut`, it is correct (`W14G7P.AltOK`) and, in
  the format of exits (a), (b), has the charge of the paper (`W14G7P.G7Charge`): these are the
  outcomes of the pairing cases (`tensor:affine-reduction`: the unbalanced single pair, the tuple tests
  with emptiness or the bad-tuple family, the field-value exits) and the emptiness given by the
  target test (`tensor:affine-reduction`);
* otherwise `alg2 g` returns the scalar pairing parameters `J̄(s(x))`, `J̄(s(y))` of a map `s` on
  a domain `Ω ∋ x, y` with the laws `(tensor:parameter-separation-laws)` (`ParamOK`; `tensor:affine-reduction`: "every field value lies in the original defining field ... The source belongs to
  the explicitly tested domain `Ω` ... Test the target as well ... Otherwise compute `s(x)` and
  `s(y)`").

The parameter comparison that follows (`tensor:affine-reduction`) is proved in
`TTI2/Deep/W15Alt/Glue.lean`.

Reduced (`W16Pair.pairing_from_pieces`, `TTI2/Deep/W16Pair/`): the pattern is selected from the
computed pairing spaces (`tensor:affine-reduction`); the pattern without pairing does not occur after
the direct test (ii) (`W16Pair.noPairB_false`), and the target test is proved
(`W16Pair.extFin_ok`); the three patterns are the algorithmic sub-steps `W16Pair.unbalanced_alt`
(`tensor:g7-unbalanced-pairing`), `W16Pair.balanced_alt` (one pair, smaller or equal unpaired
argument) and `W16Pair.paired_alt` (the self-dual and mixed general-linear patterns). -/
theorem pairing_alternatives : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ alg2 : CallSt → PairOut,
    ComputableInPolyTime alg2 encCallSt encPairOut ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false →
      (∀ o, (alg2 (tCall C f)).1 = some o →
        AltOK R (tCall C f) o ∧
        (o.1 = none → G7Charge C (tCall C f) (GroupIso.W11DeepT.locOf (tCall C f) o.2))) ∧
      ((alg2 (tCall C f)).1 = none →
        ParamOK C f (alg2 (tCall C f)).2.1 (alg2 (tCall C f)).2.2) :=
  GroupIso.W16Pair.pairing_from_pieces

end GroupIso.W15Alt
