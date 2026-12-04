import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Jz

/-!
# Step G7: the remaining alternatives of the paper with their charges

`tensor:affine-reduction` (statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`) and the exits
(a), (b), (c) of Step G7 (`tensor:G7`), with the charges of its outputs used by
`tensor:g7-image-budget` (proof of `tensor:g7-image-budget`) and the measure `ν` of `tensor:tensor-details` (`TTI2/Deep/G7P/Charge.lean`).

* `g7_alt_paper` (reduced, wave 15): the case analysis of the proof of `tensor:affine-reduction`
  as one polynomial-time algorithm `alt` on the comparisons produced by Step G6, with outcomes in
  the format of the tensor reductions (`AltOut`, `TTI2/Deep/G7P/Alt.lean`), correct (`AltOK`) and
  with the charges of the paper (`G7Charge`). Proved as `W15Alt.altOf` (`TTI2/Deep/W15Alt/`):
  exit (i) of `tensor:affine-direct-exits` and the parameter comparison of
  `tensor:affine-parameter-separation` are proved, from the algorithmic sub-steps
  `W15Alt.jz_presentation` (the controlled degree-`2` presentation of the comparisons inside
  `J(Z)`, solved by `transport:degree-two-evaluation`) and `W15Alt.pairing_alternatives` (the
  pairing alternatives of `tensor:affine-reduction`, up to the scalar pairing parameters).
* `g7_core_paper` (proved from `g7_alt_paper`): the remaining alternatives of Step G7 in the
  format of `W12G7.g7With` (`core`, `fibC`), polynomial-time, returning correct outcomes
  (`W12G7.CoreOK7`) whose children carry the original spaces (`W12Glue.OrigKids`) and preserve the
  invariant `W13Glue.KerI` (`W13Glue.KerOut`), and with the charges `G7Charge`.

## Interface

`g7_core_paper` gives, for `C ≥ C₁`, algorithms `core`, `fibC` with exactly the local conclusions
that `W3Deep.g7_core_run` (`TTI2/Deep/Steps.lean`) asserts about its `core`, `fibC`, on the
calls `f` with `W12G7.G7Hyp R C f` at the comparison `g = W9Deep.tCall C f` when
`W9Deep.zeroC g.1 = false` and `W12G7.exitC g = none`:

* `W12G7.CoreOK7 R fibC g (core g)`;
* if `(core g).1 = none`: `W12Glue.OrigKids R (fun g => (core g).2) fibC g`, and
  `W13Glue.KerI g → W13Glue.KerOut R fibC g (core g).2`;

and in addition, if `(core g).1 = none`, the charge `G7Charge C g (core g).2` of every plan
(`tensor:affine-reduction`, `tensor:g7-image-budget`): at most one candidate coset; or a bad-tuple family
(`TupleCharge`: at most `p^{6c}` cosets, `c = W12G7.minDim g`, and an argument `k < 3` on which
every child `plQ g pl j` has `NatSmall C g (plQ g pl j) k`: all its large natural constituents on
`V_k` have prime-field dimension at most `63/64 · dim V_k`); or a high-rank marked family
(`NuCharge`: at most `p^{2c}` cosets, and `2c + 256 ν(child) ≤ 256 ν(g)` for every child, with
`ν = nuSel C`). When `(core g).1 = some g'`, the output passed on is the ordinary comparison `g'`
of exit (c), with the group, argument spaces and transporter of `g` (`W12G7.OrdOK`), and no
candidate list of Step G7 itself. The fibre builder is `W11DeepT.fibT` (trivial fibres).
-/

namespace GroupIso.W14G7P

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot TLoc FibIn encFibIn)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12G7 (G7Hyp CoreOK7 exitC encCore)
open GroupIso.W9Deep (tCall zeroC)

/-- **The case analysis of `tensor:affine-reduction`, with the charges of its outputs**
(`tensor:affine-reduction`, statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`; the charges
`tensor:affine-reduction` and `tensor:g7-image-budget`, with the measure `ν` of `tensor:tensor-details`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `alt` such that, for every root parameter `R` and every call `f` on which Step G7 runs
(`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f` produced by Step G6, if the
listed translations of `g` are not all zero and the direct test (ii) of
`tensor:affine-direct-exits` fails (`W12G7.exitC g = none`), then

* the outcome `alt g` is correct (`AltOK`): an ordinary comparison with the group, the argument
  spaces and the transporter of `g` (exit (c)), or emptiness, a complete answer (exit (a)), or
  candidate cosets `u ⟨gs⟩` covering the transporter with `|⟨gs⟩| ≤ |H|/2` on the original spaces
  (exit (b), each continued by `(tensor:restricted-call)`);
* in the second case, the local output `W11DeepT.locOf g (alt g).2` has the charge of the paper
  (`G7Charge`): at most one candidate coset, or a bad-tuple family (at most `p^{6c}` cosets and
  an argument on which the children have only large natural constituents of dimension at most
  `63/64` of it), or a high-rank marked family (at most `p^{2c}` cosets, each child with
  `ν` smaller by at least `2c/256`), `c` the least current argument dimension.

The algorithm follows the proof of `tensor:affine-reduction`: compute the
pairing spaces in the coordinate form of `tensor:pairing-coordinate-formulas`; a single
pair with a larger unpaired argument is handled by `tensor:g7-unbalanced-pairing` (a degree-2 completion, one proper-subspace restriction, or the high-rank marked family, with
`tensor:g7-offdiagonal-progress`, for its `ν` charge); otherwise every tuple of at most
three marks is tested for a large field quotient (`tensor:field-quotient-alternative`,
proved as `W19NatSmall.qpass_of_simple`): emptiness if exactly one tensor has a
bad tuple, the bad-tuple family if the source has one (marks in arguments of least dimension,
the observation matched by the degree-2 algorithm in the stabilizer of the source marks; its
children bounded by `tensor:g7-centralizer-progress`); otherwise the field values are put
in one field (`tensor:compatible-field-quotients`, proved as
`ThreeTensor.tensor_compatible_field_quotients`) and a nonzero field-value map gives one
proper-subgroup coset or a complete answer (`tensor:g7-field-value-exits`); otherwise the
scalar pairing parameters are extracted (`tensor:scalar-pairing-extraction`, with
`tensor:g7-canonical-boundary`, proved as `ThreeTensor.tensor_g7_canonical_boundary`) and
`tensor:affine-parameter-separation` (proved as
`ThreeTensor.tensor_affine_parameter_separation`) gives emptiness or one coset of a proper subgroup. The child continues the original affine comparison under the restricted action (`tensor:affine-parameter-separation`). The proper subgroups have at most half the
order on the original spaces because the actions on the arguments and the translations factor
through them (`G7Hyp.args`, `G7Hyp.trans`).

Proved (wave 15) by `W15Alt.altOf C algJ alg2` (`TTI2/Deep/W15Alt/Defs.lean`; correctness
`W15Alt.altOf_spec`, polynomial time `W15Alt.altOf_polyTime`), which also carries out the direct
test (i) of `tensor:affine-direct-exits` (this test is not part of
`W12G7.g7With`): exit (i) and the parameter comparison are proved (`TTI2/Deep/W15Alt/ExitI.lean`,
`Param.lean`; the equality `K = H` is impossible after the direct test (ii) has failed,
since a fixed source parameter `a` gives the solution `-a` of its system, `W15Alt.param_half`),
from two algorithmic sub-steps: `W15Alt.jz_presentation` (the controlled degree-`2` presentation of
the comparisons inside `J(Z)` from `tensor:affine-normalization`, solved by
`transport:degree-two-evaluation` in `W15Alt.jz_transporter`) and `W15Alt.pairing_alternatives`
(the pairing alternatives of `tensor:affine-reduction` with their charges, up to the scalar pairing
parameters). -/
theorem g7_alt_paper : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ alt : CallSt → AltOut,
    ComputableInPolyTime alt encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      AltOK R (tCall C f) (alt (tCall C f)) ∧
      ((alt (tCall C f)).1 = none →
        G7Charge C (tCall C f) (GroupIso.W11DeepT.locOf (tCall C f) (alt (tCall C f)).2)) := by
  obtain ⟨C₁, hJ⟩ := GroupIso.W15Alt.jz_transporter
  obtain ⟨C₂, h2⟩ := GroupIso.W15Alt.pairing_alternatives
  refine ⟨max (max C₁ C₂) GroupIso.W9Deep.lcC1, fun C hC => ?_⟩
  obtain ⟨algJ, hJpt, hJspec⟩ := hJ C (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC)
  obtain ⟨alg2, h2pt, h2spec⟩ := h2 C (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC)
  exact ⟨GroupIso.W15Alt.altOf C algJ alg2,
    GroupIso.W15Alt.altOf_polyTime (le_trans (le_max_right _ _) hC) hJpt h2pt,
    fun R f hf hz hx => GroupIso.W15Alt.altOf_spec hJspec h2spec hf hz hx⟩

/-- **The remaining alternatives of Step G7, with the charges of the paper**
(`tensor:affine-reduction`, statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`; the exits
(a), (b), (c) of Step G7, `tensor:G7`; the charges of `tensor:g7-image-budget`, `tensor:affine-reduction`, `tensor:g7-image-budget`, with the measure `ν` of `tensor:tensor-details`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there are polynomial-time
algorithms `core`, `fibC` such that, for every root parameter `R` and every call `f` on which
Step G7 runs (`W12G7.G7Hyp R C f`), at the comparison `g = W9Deep.tCall C f` produced by Step G6,
if the listed translations of `g` are not all zero and the direct test (ii) of
`tensor:affine-direct-exits` fails:

* `core g` is a correct outcome (`W12G7.CoreOK7`): an equivalent ordinary comparison under the same
  group (exit (c)), or a local output meeting `W12G7.LocSpec` for `fibC` with at most `p^{6c}`
  candidate cosets (exits (a), (b));
* in the second case its children carry the original spaces with the bookkeeping of the call, or
  are fibres with `N = 0` (`W12Glue.OrigKids`), they preserve the invariant `W13Glue.KerI`
  (`W13Glue.KerOut`), and the output has the charge of the paper (`G7Charge`).

Proved from the sub-step `g7_alt_paper` by `coreOfAlt` (`TTI2/Deep/G7P/Alt.lean`): the restricted
comparisons of a family carry the original spaces and the invariant, the trivial fibres have
`N = 0`, and the charge bounds a family by `p^{6c}` (`countOut_of_charge`). -/
theorem g7_core_paper : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ (core : CallSt → Option CallSt × TLoc)
    (fibC : FibIn → CallSt),
    ComputableInPolyTime core encCallSt encCore ∧
    ComputableInPolyTime fibC encFibIn encCallSt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      CoreOK7 R fibC (tCall C f) (core (tCall C f)) ∧
      ((core (tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (core g).2) fibC (tCall C f) ∧
        (GroupIso.W13Glue.KerI (tCall C f) →
          GroupIso.W13Glue.KerOut R fibC (tCall C f) (core (tCall C f)).2) ∧
        G7Charge C (tCall C f) (core (tCall C f)).2) := by
  obtain ⟨C₁, h⟩ := g7_alt_paper
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨alt, halt, hspec⟩ := h C hC
  refine ⟨coreOfAlt alt, GroupIso.W11DeepT.fibT, coreOfAlt_polyTime halt,
    GroupIso.W11DeepT.fibT_polyTime, fun R f hf hz hx => ?_⟩
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hi : Initialized (tCall C f) := hf.init
  obtain ⟨ho, hch⟩ := hspec R f hf hz hx
  have hp : 0 < GroupIso.Deg2.Alg.pOf (tCall C f) := hg.ok.1.1.pos
  refine ⟨coreOK7_of_alt hg hi ho fun hn => countOut_of_charge hp (hch hn), fun hn => ?_⟩
  exact ⟨origKids_of_alt hg ho hn, kerOut_of_alt hg ho hn, hch hn⟩

end GroupIso.W14G7P
