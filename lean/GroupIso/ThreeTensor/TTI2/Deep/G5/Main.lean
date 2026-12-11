import GroupIso.ThreeTensor.TTI2.Deep.G5.PolyStep

/-!
# Step G5 of Algorithm `tensor:algorithm`

`tensor:G5` (Step G5), with the orbit procedure at `tensor:G5`, `tensor:balanced-subspace`
(`tensor:G4-proof`), `thm:large-component` (the large classical components of `tensor:the-group-reductions`), `(tensor:restricted-call)` (`tensor:the-tensor-reductions`), `tensor:flag-comparison` and
`transport:fiber`.

* `g5_spec`: for every threshold constant `C`, the algorithm `g5A C` with the fibre builder
  `fib5A C` is polynomial-time, and on every initialized call satisfying the invariant its plans
  are correct and have the shape `G5Layers` (`g5_correct`).
* `g5_children_smaller`: every child of a plan of Step G5 meets `(tensor:smaller-call)` for the
  reference dimensions of the call (`tensor:balanced-subspace`: the new argument has dimension at
  most `2 dim A_k / 3`), as the cost argument of `tensor:recursive-call-bounds` uses (`tensor:recursive-call-bounds-proof`).

The construction (in `TTI2/Deep/G5/`): the local data of an argument from the sub-algorithms of
`thm:large-component` (`Find.lean`); `L` the sum of the first `⌊m/2⌋` copies of the large natural
module; the orbit `H · L` by breadth-first search over the right cosets of `K = Stab_H(L)`, the
Schreier generators of `K` and a succinct subset of them (`Orbit.lean`, with `Bfs.lean`); in each
coset `uK` the restricted comparison, split along `L` as in Step G4 (`Step.lean`); polynomial
time (`PolyFind.lean`, `PolyOrbit.lean`, `PolyStep.lean`). `Faithful.lean` proves that on the
calls reaching Step G5 the test is the paper's, up to the length of the orbit search
(`W6Deep.test5_iff`).
-/

namespace GroupIso.W6Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot PostT plQ SplitOK TLoc encTLoc encFibIn)
open GroupIso.ThreeTensor.TTI2

/-- **Step G5 meets its specification** (`tensor:G5`): polynomial time, and correct plans
of the shape `G5Layers` on the initialized calls satisfying the invariant. -/
theorem g5_spec (C : ℕ) :
    ComputableInPolyTime (g5A C) encCallSt (encOption encTLoc) ∧
      ComputableInPolyTime (fib5A C) encFibIn encCallSt ∧
      ∀ (R : TRoot) (f : CallSt), TInv R f → Initialized f →
        ∀ o, g5A C f = some o → LocCorrect R (TInv R) (fib5A C) f o ∧ G5Layers R (fib5A C) f o :=
  ⟨g5A_polyTime C, fib5A_polyTime C, g5_correct C⟩

/-- **The children of Step G5 meet `(tensor:smaller-call)`** (`tensor:balanced-subspace`, `tensor:G4-proof`; used in the proof of `tensor:recursive-call-bounds`, `tensor:recursive-call-bounds-proof`): on every
initialized call satisfying the invariant, every quotient call of a plan of `g5A C`, and every
fibre call after a complete answer, meets the reset test of Step G3. -/
theorem g5_children_smaller {C : ℕ} {R : TRoot} {f : CallSt} (hf : TInv R f) (hi : Initialized f)
    {o : TLoc} (ho : g5A C f = some o) : ∀ pl, o.1 = some pl → ∀ j < pl.1.length,
      SmallerNow (plQ f pl j) ∧ ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        SmallerNow (fib5A C (f, j, (a, gs))) := by
  intro pl hpl j hj
  obtain ⟨⟨-, hsplit⟩, hshape⟩ := g5_correct C R f hf hi o ho
  have hS : SplitOK R (TInv R) (fib5A C) f pl := hsplit pl hpl
  obtain ⟨k, -, hd, hch⟩ := hshape pl hpl
  obtain ⟨⟨hqL, hq3, -⟩, hfib⟩ := hch j hj
  refine ⟨GroupIso.W5Deep.smallerNow_of_layer hf hi (hS.quot j hj).1 hqL hq3 hd,
    fun a gs hpost => ?_⟩
  obtain ⟨hφL, hφ3, -⟩ := hfib a gs hpost
  exact GroupIso.W5Deep.smallerNow_of_layer hf hi (hS.fib j hj a gs hpost).1 hφL.1 hφ3 hd

end GroupIso.W6Deep
