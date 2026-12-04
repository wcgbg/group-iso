import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.G2.Final

/-!
# The exit property of Step G2 on the calls of a run

Step G2 of Algorithm `tensor:algorithm` (`tensor:G2`) with the exit property of
`tensor:degree-two-exit` (its last assertion `tensor:degree-two-exit`, proved at
`tensor:degree-two-exit`), in the form used by Step G6 (`W3Deep.deep_steps_g8`).

* `G2ExitOK R C A`: on the calls of a run of the dispatcher `A` satisfying the invariant,
  initialized, with `N ≠ 0`, **listing their original spaces** (`W11DeepG2.OrigListed`), with
  irreducible arguments without permuted decomposition, if the presentation step of `A` returns
  `none`, all three arguments have a large classical component (`G2Exit`).
* `g2_exit`: Step G2 (presentation) with this exit property, proved from
  `W11DeepG2.step_G2_pres` (`TTI2/Deep/G2/Final.lean`).

**Why `OrigListed` is a hypothesis.** The threshold `T_cl = p^{C d₀}` of `tensor:degree-two-exit`
is in the stored original dimension `d₀`, while the order test of Step G2 is in the dimension of
the listed modules; the exit property fails on calls with small listed modules and a large stored
`d₀` (see the module docstring of `TTI2/Deep/G2/Final.lean`). In the paper every call lists its
original spaces, or carries "the original group representation needed for lifts" (`tensor:state`, `tensor:G1-proof`, `tensor:degree-two-exit`). On the calls of a run of the dispatcher of
`W3Deep.deep_steps_g8` this is proved from the invariant `W12Glue.OrigInv`
(`TTI2/Deep/W12Glue/Orig.lean`; `W3Deep.reach_tinv_origInv`).

Moved here from `TTI2/Deep/G6/Exit.lean` in wave 12 (the definition of `G2ExitOK` gained the
hypothesis `OrigListed`).
-/

namespace GroupIso.W11Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2

/-- **The exit property of Step G2** for the dispatcher `A` (`tensor:degree-two-exit`): on every call
of a run satisfying the invariant, initialized, with `N ≠ 0`, listing its original spaces
(`W11DeepG2.OrigListed`, `tensor:state`, `tensor:degree-two-exit`) and with irreducible arguments without
permuted decomposition (the outcomes of Steps G1 and G4 that do not split), if the presentation
step of `A` returns `none`, then all three arguments have a large classical component
(`G2Exit`). -/
def G2ExitOK (R : TRoot) (C : ℕ) (A : Algs) : Prop :=
  ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    GroupIso.W11DeepG2.OrigListed f →
    (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) → A.g2p f = none → G2Exit C f

/-- **Step G2, the presentation part, with the exit property of `tensor:degree-two-exit`**
(`tensor:G2` (Step G2), `tensor:degree-two-exit` (proof of `tensor:degree-two-exit`)). There
are catalogue constants `κ`, `β` and a constant `C₁` such that for every threshold constant
`C ≥ C₁` there is a polynomial-time algorithm `g2p` such that for every root parameter `R` and
every dispatcher `A` whose presentation step is `g2p`:

* on every call of a run after Step G1 (satisfying the invariant, initialized, with `N ≠ 0` and
  irreducible arguments), a presentation returned by `g2p` is a degree-2 presentation with
  evaluation arguments (`G2Pres κ β C`; the field `g2p` of `W3Deep.DeepOK9`);
* if moreover the call lists its original spaces, the arguments have no permuted decomposition
  and `g2p` returns `none`, all three arguments have a large classical component (`G2ExitOK`).

Proved from `W11DeepG2.step_G2_pres` (`TTI2/Deep/G2/Final.lean`), whose exit property is stated
for every call with `OrigListed`; `G2Large` and `LargeCl` are the same predicate. -/
theorem g2_exit : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁, ∃ g2p : CallSt → Option EvalQTMTInst,
    ComputableInPolyTime g2p encCallSt (encOption EvalQTMTInst.enc) ∧
    ∀ (R : TRoot) (A : Algs), A.g2p = g2p →
      (∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
        (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J) ∧
      G2ExitOK R C A := by
  obtain ⟨κ, β, C₁, h⟩ := GroupIso.W11DeepG2.step_G2_pres
  refine ⟨κ, β, C₁, fun C hC => ?_⟩
  obtain ⟨g2p, hp, hcorr, hex⟩ := h C hC
  refine ⟨g2p, hp, fun R A hA => ⟨hcorr R A hA, ?_⟩⟩
  intro f hf _ _ hz horig hirr hprim hn k hk
  rw [hA] at hn
  exact hex R f hf hz hirr horig hn k hk (hprim k hk)

end GroupIso.W11Deep
