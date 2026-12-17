import GroupIso.ThreeTensor.TTI2.Basic

/-!
# The cost of the recursion: paths, prunings and segments

`tensor:cost-recursion` (`tensor:recursive-call-bounds`) and `tensor:algorithm-running-time` (the proof of
`tensor:algorithm-running-time`). The vocabulary in which the cost bounds of Algorithm
`tensor:algorithm` are stated, for a local step `loc` and a fibre builder `fib`:

* `Path f h π`: `h` is reached from `f` by following one child at each step (a quotient call of a
  coset, or the fibre call after a complete answer of that quotient call), and `π` is the product
  of the numbers of cosets of the plans passed (`tensor:algorithm-running-time`: "each edge into a child of a
  candidate list contributes the size of that list"; successive comparisons and updated
  comparisons are plans with one coset).
* `tlen loc f`: the number of cosets of the plan of `f` (`1` if the local step answers).
* `PruneBd f M`: the computation below `f` is finite, and a *pruning* of it (one coset retained at
  each plan, with its quotient call and all its fibre calls) has at most `M` calls
  (`tensor:algorithm-running-time`).
* *Segments* (`tensor:cost-recursion`): the calls with fixed reference dimensions. A segment starts
  at the comparison called by the first step of an initial call (`initChild`) or by a reset at
  Step G3 (`resetChild`); its calls are those reached from the start through calls with the same
  bookkeeping (`SegPath`). `SegPrune b f M` bounds a pruning of the part of the computation below
  `f` inside the segment with bookkeeping `b`, a call outside it (a reset call, or a trivial
  fibre) counting once (`tensor:recursive-call-bounds`: "count that call once and exclude its internal
  work").

The cost bounds of the paper for a segment are then `SegWork` (parts (i) and (iii) of
`tensor:recursive-call-bounds`: a pruning of a segment has polynomially many calls, proved in
`TTI2/Deep/Count.lean`) and `SegLists` (part (ii): the products of the candidate-list sizes along
a path in a segment).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot)
open GroupIso.ThreeTensor.TTI2

section Tree

variable (R : TRoot) (loc : CallSt → TLoc) (fib : FibIn → CallSt)

/-- The number of cosets of the plan of a call (`1` if its local step answers, and at least `1`). -/
def tlen (f : CallSt) : ℕ := (loc f).1.elim 1 fun pl => max 1 pl.1.length

/-- **A path** from `f` to `h` in the computation of the local step `loc` and the fibre builder
`fib`, following one child at each step; `π` is the product of the numbers of cosets of the plans
passed (`tensor:algorithm-running-time`). -/
inductive Path : CallSt → CallSt → ℕ → Prop
  | refl (f : CallSt) : Path f f 1
  | quot {f h : CallSt} {pl : TPlan} {j π : ℕ} : (loc f).1 = some pl → j < pl.1.length →
      Path (plQ f pl j) h π → Path f h (pl.1.length * π)
  | fibre {f h : CallSt} {pl : TPlan} {j π : ℕ} {a : List ℕ} {gs : List (List ℕ)} :
      (loc f).1 = some pl → j < pl.1.length → PostT R (plQ f pl j) (some (a, gs)) →
      Path (fib (f, j, (a, gs))) h π → Path f h (pl.1.length * π)

/-- **A bounded pruning** (`tensor:algorithm-running-time`): the computation below `f` is finite, and retaining
one coset at each plan (with its quotient call and the fibre calls after all complete answers of
that quotient call) leaves at most `M` calls. -/
inductive PruneBd : CallSt → ℕ → Prop
  | leaf {f : CallSt} {M : ℕ} : (loc f).1 = none → 1 ≤ M → PruneBd f M
  | node {f : CallSt} {M : ℕ} (pl : TPlan) (Mq Mf : ℕ) : (loc f).1 = some pl →
      (∀ j < pl.1.length, PruneBd (plQ f pl j) Mq) →
      (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        PruneBd (fib (f, j, (a, gs))) Mf) →
      Mq + Mf + 1 ≤ M → PruneBd f M

/-- **A path inside a segment** (`tensor:recursive-call-bounds`): from the call `f₀` to `g`,
through calls with the bookkeeping of `f₀` (its reference dimensions and `d`); `π` is the product
of the numbers of cosets of the plans passed. -/
inductive SegPath (f₀ : CallSt) : CallSt → ℕ → Prop
  | start : SegPath f₀ f₀ 1
  | quot {g : CallSt} {pl : TPlan} {j π : ℕ} : SegPath f₀ g π → (loc g).1 = some pl →
      j < pl.1.length → (plQ g pl j).2 = f₀.2 → SegPath f₀ (plQ g pl j) (π * pl.1.length)
  | fibre {g : CallSt} {pl : TPlan} {j π : ℕ} {a : List ℕ} {gs : List (List ℕ)} :
      SegPath f₀ g π → (loc g).1 = some pl → j < pl.1.length →
      PostT R (plQ g pl j) (some (a, gs)) → (fib (g, j, (a, gs))).2 = f₀.2 →
      SegPath f₀ (fib (g, j, (a, gs))) (π * pl.1.length)

/-- **A bounded pruning inside a segment** (`tensor:recursive-call-bounds`): the computation
below `f` inside the segment with bookkeeping `b` is finite, and a pruning of it has at most `M`
calls; a call with another bookkeeping (a call made at Step G3, or a trivial fibre) counts once,
without its internal work. -/
inductive SegPrune (b : Book) : CallSt → ℕ → Prop
  | out {f : CallSt} {M : ℕ} : f.2 ≠ b → 1 ≤ M → SegPrune b f M
  | leaf {f : CallSt} {M : ℕ} : (loc f).1 = none → 1 ≤ M → SegPrune b f M
  | node {f : CallSt} {M : ℕ} (pl : TPlan) (Mq Mf : ℕ) : f.2 = b → (loc f).1 = some pl →
      (∀ j < pl.1.length, SegPrune b (plQ f pl j) Mq) →
      (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        SegPrune b (fib (f, j, (a, gs))) Mf) →
      Mq + Mf + 1 ≤ M → SegPrune b f M

end Tree

/-! ### Segments -/

/-- The comparison called by the first step of an initial call (`initLoc`, `tensor:the-tensor-reductions`): the same
comparison, with reference dimensions `a_i = dim A_i` and `d = 2 Σ_i dim A_i`. -/
def initChild (f : CallSt) : CallSt := (f.1, bookWith f.1 (2 * (f.1.d 0 + f.1.d 1 + f.1.d 2)))

/-- The comparison called at a reset (`resetLoc`, Step G3, `tensor:G6`): the same
comparison, with the current dimensions as reference dimensions, and the same `d`. -/
def resetChild (f : CallSt) : CallSt := (f.1, bookWith f.1 (origDim f))

/-- The sum `Σ_i a_i` of the reference dimensions of a call. -/
def refSum (f : CallSt) : ℕ := refDim f 0 + refDim f 1 + refDim f 2

/-- The calls reaching Steps G5–G7 and T0–T4 in the dispatcher (`Algs.loc`): initialized, `N ≠ 0`,
irreducible arguments, no degree-2 presentation found by `g2p`, the reset test fails, and no
argument has a permuted decomposition. -/
def G5Stage (A : Algs) (f : CallSt) : Prop :=
  Initialized f ∧ ¬ ZeroN f ∧ (∀ k < 3, IrredArg f k) ∧ A.g2p f = none ∧ ¬ SmallerNow f ∧
    ∀ k < 3, PrimArg f k

/-- **The children of a plan of Steps G5–G7 and T0–T4 keep the reference dimensions and the
prime** (`tensor:the-tensor-reductions`: "Recursive calls on resulting comparisons start at Step G1 and use
the same reference dimensions unless Step G3 specifies new values for that child call"; the
simultaneous permutation of Step T0 only reindexes them, `tensor:recursive-call-bounds`, so the children can
be listed in the order of the parent; all comparisons are over the same `F_p`). -/
def G5Keep (R : TRoot) (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (f : CallSt) : Prop :=
  ∀ pl, (g5 f).1 = some pl →
    (∀ j < pl.1.length, (plQ f pl j).2 = f.2 ∧ pOf (plQ f pl j) = pOf f) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      (fib5 (f, j, (a, gs))).2 = f.2 ∧ pOf (fib5 (f, j, (a, gs))) = pOf f

/-- **Parts (i) and (iii) of `tensor:recursive-call-bounds`** for the
segment starting at `f₀`, with the polynomial `c (log₂ L + 1)^k`: a pruning of the computation
with the reference dimensions of `f₀` has at most `c (log₂ L + 1)^k` calls, counting each call
made at Step G3 once. (The paper's bound `poly(d, log p)` is of this form, since `p^d ≤ L⁴` and
`p ≤ L`.) -/
def SegWork (R : TRoot) (A : Algs) (c k : ℕ) (f₀ : CallSt) : Prop :=
  SegPrune R A.loc A.fib f₀.2 f₀ (c * (Nat.log 2 R.L + 1) ^ k)

/-- **Part (ii) of `tensor:recursive-call-bounds`** (with
`tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`) for the segment starting at `f₀`, with the constant `C`: for
a path in the segment from `f₀` to `g`, the product of the candidate-list sizes passed, times
that of `g`, is at most `p^{C Σ_i a_i}`; and if `g` makes a call at Step G3, the product of the
sizes passed is at most `p^{C Σ_i (a_i - a_i')}`, where `a_i' = dim A_i(g)` are the reference
dimensions of that call. -/
def SegLists (R : TRoot) (A : Algs) (C : ℕ) (f₀ : CallSt) : Prop :=
  ∀ g π, SegPath R A.loc A.fib f₀ g π →
    π * tlen A.loc g ≤ pOf f₀ ^ (C * refSum f₀) ∧
    (A.loc g = resetLoc g →
      π ≤ pOf f₀ ^ (C * ((refDim f₀ 0 - g.1.d 0) + (refDim f₀ 1 - g.1.d 1) +
        (refDim f₀ 2 - g.1.d 2))))

end GroupIso.ThreeTensor.W3Deep
