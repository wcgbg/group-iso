import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1
import GroupIso.Deg2.Ctrl.Main

/-!
# The tensor reductions of Algorithm `tensor:algorithm`: what is constructed

The tensor reductions (`tensor:tensor-reductions`, Steps T0–T4; `tensor:tensor-reduction`, proof of `tensor:tensor-details`) start on the ordinary comparison produced by
Step G7 (`tensor:G7`). The files of `TTI2/Deep/T/` construct and prove:

* **the local step from an outcome of Steps T0–T4** (`TTI2/Deep/T/Step.lean`, `tStep core`,
  `fibT`): the answer for zero tensors (`tensor:tensor-reductions`, `zeroT`), and otherwise the local output
  of an outcome of Steps T0–T4 computed by `core`: a complete answer, or candidate cosets `u_j K`
  in each of which the tensor equation is retained by `(tensor:restricted-call)` (the restricted
  comparison with the original spaces listed, `qT`) and completed by a trivial fibre
  (`(tensor:union-return)`). `tStep_spec`: if the outcome is correct (`CoreOK`), the local output is
  correct (`LocCorrect`), its children keep the bookkeeping and the prime (`G5Keep`) and make the
  progress of `G5Shape`; `tStep_polyTime`: polynomial time when `core` is;
* **Step T1** (`TTI2/Deep/T/T1.lean`, `t1_exists` below): the rank test of the contractions, the
  rejection when exactly one tensor passes, and the candidate cosets of a marked contraction
  computed with `transport:degree-two-evaluation`, as a correct outcome (`CoreOK`), or `none` with
  the low-rank hypothesis of Step T4;
* **a proper subgroup has at most half the order** on the original spaces
  (`TTI2/Deep/T/Index.lean`, `two_mul_imgCard_le`), and the hypotheses of Step T1 from the
  irreducibility of the first argument (`noFixed_of_irred`) and for calls listing only their
  arguments (`argFactor_of_three`).

Constructed in other files of `TTI2/Deep/T/`: Step T4 (`T4.lean`, `T4Poly.lean`,
`T4Exists.lean`: the canonical subspace of `tensor:g7-canonical-boundary`, computed through
[IQS18, Theorem 1.5 and Corollary 1.7(2)], `tensor:g7-canonical-boundary`, matched by `transport:frames`),
the permutation of the positions of Step T0 (`Rot*.lean`, `reord_ok`), the route of Steps T0, T1
and T4 meeting `W12Glue.TSpec` (`T0.lean`, `tspec_route`), and the type comparison of Step T0
(`T0Type.lean`). Steps T2 and T3 and the assembled Step T0 are in `T23*.lean`, `T3*.lean` and
`T0Full.lean` (wave 14, `W14T23.t0_exists`, with the charges of `tensor:g7-image-budget`), modulo
the test of Step T2 (`W14T23.t2_test`) and Step T3(b) (`W14T23.t3b_step`).
-/

namespace GroupIso.W11DeepT

open Turing.MultiTapeTM
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2

/-- **Step T1 of Algorithm `tensor:algorithm`** (`tensor:T1`, `tensor:ordinary-contraction`,
`tensor:T1-proof`): there is a polynomial-time algorithm `t1` such that on every ordinary comparison
(`Ordinary`, `tensor:G7`) satisfying the invariant, whose first argument `A₁ = V₁^*` is
nonzero without nonzero `H`-fixed vector (`NoFixed`; `noFixed_of_irred`) and whose action on `A₁`
is determined by the action on the original spaces (`ArgFactor`; `argFactor_of_three`):

* an outcome `t1 f = some o` is correct (`CoreOK`): emptiness when exactly one tensor has a
  contraction of rank at least `dim A₁ / 64`, otherwise candidate cosets `u_j K` covering the
  transporter, with `K = Stab_H(v, C_v(T)) ≤ H_v` for a mark `v` of `T`, generators in `H`, at most
  `L²` of them, and `|K| ≤ |H|/2` on the original spaces;
* if `t1 f = none`, every contraction of either tensor has rank below `dim A₁ / 64` (the
  hypothesis of Step T4, `tensor:T1`).

Proved from `t1_spec` and `t1With_polyTime` with an algorithm of
`transport:degree-two-evaluation` (`Deg2.transport_degree_two_evaluation`, `r = 2`, `κ = β = 0`). -/
theorem t1_exists : ∃ t1 : CallSt → Option TCore,
    ComputableInPolyTime t1 encCallSt (encOption encTCore) ∧
    ∀ (R : TRoot) (f : CallSt), TInv R f → Ordinary f → 0 < f.1.d 0 → NoFixed f →
      ArgFactor R f →
      (∀ o, t1 f = some o → CoreOK R f o) ∧
      (t1 f = none → ∀ a : Fin (f.1.d 0) → ZMod (pOf f),
        64 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
          f.1.d 0 ∧
        64 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y)).rank <
          f.1.d 0) := by
  obtain ⟨C₀, hC⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, hpt, hspec⟩ := hC C₀ le_rfl
  exact ⟨t1With alg2, t1With_polyTime hpt, fun R f hf hord hd0 hnf hfac =>
    t1_spec C₀ hspec hf hord hd0 hnf hfac⟩

end GroupIso.W11DeepT
