import GroupIso.ThreeTensor.TTI2.PolyTime
import GroupIso.ThreeTensor.TTI2.Size
import GroupIso.ThreeTensor.TTI2.G2Solve
import GroupIso.ThreeTensor.TTI2.LocCorrect
import GroupIso.ThreeTensor.TTI2.Deep.Main

/-!
# The local reductions of the recursive tensor comparison, assembled

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (Algorithm `tensor:algorithm`, Steps G1–G7 and T0–T4) and `tensor:cost-recursion` (its
cost). The named sub-step `TTI.tensor_local_reductions` used by the engine of `TTI/` (a local
step, a fibre builder, an exponent, an invariant and a potential meeting `TTI.LocOK`) is proved
here from the steps of `TTI2/Steps.lean` and `TTI2.tensor_deep` (`TTI2/Deep/Main.lean`):

* the local step is the dispatcher `Algs.loc` (the order of `tensor:algorithm`), and the fibre
  builder is `Algs.fib`;
* the invariant is `TInv` (`TTI2/Defs.lean`) for the calls of a run (`Reach`, `TTI2/Tree.lean`):
  initial calls satisfy it (`tinv_root`), and it gives the uniform size bound (`tinv_size`);
* the potential is `tpot`, the work of the subtree of a call (`TTI2/Tree.lean`); it pays for
  every plan (`splitPot_of_treeBd`) and is at most `(L + 1)^K` on the calls of a run, by
  `tensor_deep` for the initial calls and `treeBd_of_reach`;
* the local step is correct on the calls of a run (`loc_correct`, `TTI2/LocCorrect.lean`): by
  the specifications of Steps G1, G4 and G2 (solving part), by `tensor_deep` for G2
  (presentation), G5–G7 and T0–T4, and by the proofs of `TTI2/Basic.lean` for the initial
  bookkeeping, `N = 0` and Step G3.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI2

/-- **The local reductions of Algorithm `tensor:algorithm`, with their cost** (reduced: `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`, Steps G1–G7 and T0–T4, with `tensor:group-reduction` (proof of `tensor:group-reduction-proof`),
`tensor:tensor-reduction` (proof of `tensor:tensor-reduction-proof`) and `tensor:recursive-call-bounds` (proof of `app:tensor`, with `tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`, and `tensor:group-local-bounds`,
`tensor:group-reduction-proof`)).

There are a polynomial-time local step `loc` and fibre builder `fib`, an exponent `K`, and, for
the root parameters `R` of a run, an invariant `Inv R` and a potential `pot R` (the work of the
subtree of a call), such that:

* every initial call `(tensor:initial-call)` satisfies the invariant;
* calls satisfying the invariant are valid degree-3 instances over `F_p` with the root's
  permutation degree, their encodings have length at most `(L + 1)^K` (the uniform input-size
  bound of `tensor:recursive-call-bounds`, and of
  `tensor:group-local-bounds`(iv)), and their potential is at most `(L + 1)^K`;
* on every call satisfying the invariant, the local step is correct (`LocOK`): it returns the
  complete transporter, or a plan whose quotient and fibre calls satisfy the invariant, recover
  the transporter (`(tensor:restricted-call)`, `transport:fiber`, `(tensor:union-return)`), and
  are paid for by the potential (`(tensor:cost-recurrences)`).

Proof (`TTI2/`): `loc` is the dispatcher `TTI2.Algs.loc` of the steps (the order of `tensor:algorithm`), `Inv` is `TTI2.TInv` on the calls of a run (`TTI2.Reach`), `pot` is `TTI2.tpot`. The
solving part of G2 (`TTI2.step_G2_solve`, by `transport:degree-two-evaluation`), the initial
bookkeeping, `N = 0`, G3 and the uniform size bound (`TTI2.tinv_size`) are proved
(`TTI2/G2Solve.lean`, `TTI2/Basic.lean`, `TTI2/Size.lean`); Steps G1 and G4 (meeting
`TTI2.G1Spec`, `TTI2.G4Spec`), the presentation of G2, Steps G5–G7, T0–T4 and the bound on the
potential are `TTI2.tensor_deep` (see `TTI2/Steps.lean` for why the steps are not separated),
which is proved from the steps with their cost bounds for fixed reference dimensions
(`W3Deep.deep_steps`) by the argument of `tensor:algorithm-running-time`
(`TTI2/Deep/Main.lean`). -/
theorem tensor_local_reductions : ∃ (loc : CallSt → TLoc) (fib : FibIn → CallSt) (K : ℕ)
    (Inv : TRoot → CallSt → Prop) (pot : TRoot → CallSt → ℕ),
    ComputableInPolyTime loc encCallSt encTLoc ∧ ComputableInPolyTime fib encFibIn encCallSt ∧
    ∀ R : TRoot,
      (∀ f, IsRoot R f → Inv R f) ∧
      (∀ f, Inv R f → CallOK R f ∧ (encCallSt f).length ≤ (R.L + 1) ^ K ∧
        pot R f ≤ (R.L + 1) ^ K) ∧
      (∀ f, Inv R f → LocOK R (Inv R) (pot R) fib f (loc f)) := by
  obtain ⟨κ, β, C₁, hdeep⟩ := tensor_deep
  obtain ⟨C₀, hsolve⟩ := step_G2_solve κ β
  obtain ⟨g2s, h2s⟩ := hsolve (max C₀ C₁) (le_max_left _ _)
  obtain ⟨g1, fib1, g4, fib4, g2p, g5, fib5, K, h1, h4, hg2p, hg5, hfib5, hdeep⟩ :=
    hdeep (max C₀ C₁) (le_max_right _ _) g2s h2s
  let A : Algs := ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩
  have hPT : AlgsPT A := ⟨h1.1, h1.2.1, hg2p, h2s.1, h4.1, h4.2.1, hg5, hfib5⟩
  refine ⟨A.loc, A.fib, K + 37, fun R f => TInv R f ∧ Reach R A.loc A.fib f,
    fun R => tpot R A.loc A.fib, loc_polyTime hPT, fib_polyTime hPT,
    fun R => ⟨fun f hf => ⟨tinv_root hf, Reach.root hf⟩, fun f hf => ⟨hf.1.ok, ?_, ?_⟩,
      fun f hf => ?_⟩⟩
  · exact (tinv_size hf.1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨-, -, ht⟩ := hdeep R
    exact (tpot_spec (treeBd_of_reach ht hf.2)).2.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨h2p, h5, ht⟩ := hdeep R
    have hc := loc_correct A (Reach R A.loc A.fib) h1 h4 h2s h2p h5 hf.1 hf.2
    exact ⟨hc.1, fun pl hpl => ⟨splitOK_reach (hc.2 pl hpl) hf.2 hpl,
      splitPot_of_treeBd (treeBd_of_reach ht hf.2) hpl⟩⟩

end GroupIso.ThreeTensor.TTI
