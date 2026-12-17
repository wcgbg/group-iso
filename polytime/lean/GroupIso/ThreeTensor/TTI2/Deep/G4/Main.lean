import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyStep

/-!
# Step G4 of Algorithm `tensor:algorithm`

`tensor:G4` (Step G4), with the orbit procedure at `tensor:G5`, `tensor:balanced-subspace`
(`tensor:G4-proof`), `thm:group-1`(2) (`thm:group-1`), `(tensor:restricted-call)` (`tensor:the-tensor-reductions`),
`tensor:flag-comparison` and `transport:fiber`.

`g4_spec`: the algorithm `g4A` with the fibre builder `fib4A` meets the specification
`TTI2.G4Spec` of Step G4: it is polynomial-time, passes exactly when no argument has a
decomposition permuted by `H`, and otherwise returns a correct plan of the shape `TTI2.G4Shape`.

`g4_children_smaller`: every child of a plan of Step G4 meets `(tensor:smaller-call)` for the
reference dimensions of the call (`tensor:balanced-subspace`: the new argument has dimension at
most `2 dim A_k / 3`), as the cost argument of `tensor:recursive-call-bounds` uses (`tensor:recursive-call-bounds-proof`).

The construction (in `TTI2/Deep/G4/`): the blocks of an irreducible argument `V_k` from
`thm:group-1`(2) (`Find.lean`); `L` the sum of the first `⌊s/2⌋` blocks, of dimension at most
`2 dim V_k / 3`, as is `V_k/L` (`Half.lean`); the orbit `H · L` by breadth-first search over the
right cosets of `K = Stab_H(L)`, with at most `2^s` cosets, the Schreier generators of `K` and a
succinct subset of them (`Orbit.lean`); in each coset `uK` the restricted comparison
(`Restrict.lean`), split along `L` as in Step G1 (`Split.lean`); correctness (`Step.lean`) and
polynomial time (`PolyFind.lean`, `PolyOrbit.lean`, `PolyStep.lean`).
-/

namespace GroupIso.W5Deep

open GroupIso.ThreeTensor.TTI2

/-- **Step G4 meets its specification** (`tensor:group-reductions`). -/
theorem g4_spec : G4Spec g4A fib4A :=
  ⟨g4A_polyTime, fib4A_polyTime, g4_correct⟩

open GroupIso.ThreeTensor.TTI (TRoot PostT plQ SplitOK TLoc)

/-- A layer comparison of a call with at most `2/3` of its dimension in the split argument meets
`(tensor:smaller-call)` for the reference dimensions of the call. -/
theorem smallerNow_of_layer {R : TRoot} {f q : GroupIso.Deg2.Alg.CallSt} {k : ℕ} (hf : TInv R f)
    (hi : Initialized f) (hq : TInv R q) (hl : QLayer f q k) (h3 : 3 * q.1.d k ≤ 2 * f.1.d k)
    (hd : 0 < f.1.d k) : SmallerNow q := by
  have hbf := bookOK_of_init hf hi
  have hiq : Initialized q := by unfold Initialized; rw [hl.book]; exact hi
  have hbq := bookOK_of_init hq hiq
  have href : ∀ i, refDim q i = refDim f i := fun i => by simp [refDim, hl.book]
  refine ⟨fun i => hbq.dim_le i i.2, ⟨k, hl.k_lt⟩, ?_, ?_⟩
  · show 0 < refDim q k
    rw [href]; have := hbf.dim_le k hl.k_lt; omega
  · show 128 * q.1.d k ≤ 127 * refDim q k
    rw [href]; have := hbf.dim_le k hl.k_lt; omega

/-- **The children of Step G4 meet `(tensor:smaller-call)`** (`tensor:balanced-subspace`, `tensor:G4-proof`; used in the proof of `tensor:recursive-call-bounds`, `tensor:recursive-call-bounds-proof`): on every
initialized call with `N ≠ 0` and irreducible arguments, every quotient call of a plan of `g4A`,
and every fibre call after a complete answer, meets the reset test of Step G3. -/
theorem g4_children_smaller {R : TRoot} {f : GroupIso.Deg2.Alg.CallSt} (hf : TInv R f)
    (hi : Initialized f) (hz : ¬ ZeroN f) (hirr : ∀ k < 3, IrredArg f k) {o : TLoc}
    (ho : g4A f = some o) : ∀ pl, o.1 = some pl → ∀ j < pl.1.length,
      SmallerNow (plQ f pl j) ∧ ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        SmallerNow (fib4A (f, j, (a, gs))) := by
  intro pl hpl j hj
  obtain ⟨⟨-, hsplit⟩, hshape⟩ := (g4_correct R f hf hi hz hirr).2 o ho
  have hS : SplitOK R (TInv R) fib4A f pl := hsplit pl hpl
  obtain ⟨k, s, hs2, hsd, -, hch⟩ := hshape pl hpl
  obtain ⟨⟨hqL, hq3, -⟩, hfib⟩ := hch j hj
  have hd : 0 < f.1.d k := by omega
  refine ⟨smallerNow_of_layer hf hi (hS.quot j hj).1 hqL hq3 hd, fun a gs hpost => ?_⟩
  obtain ⟨hφL, hφ3, -⟩ := hfib a gs hpost
  exact smallerNow_of_layer hf hi (hS.fib j hj a gs hpost).1 hφL.1 hφ3 hd

end GroupIso.W5Deep
