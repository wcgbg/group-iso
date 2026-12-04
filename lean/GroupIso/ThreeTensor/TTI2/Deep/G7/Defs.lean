import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.T.Step

/-!
# Step G7: the local step and its specification

Step G7 of Algorithm `tensor:algorithm` (`tensor:group-reductions`), on the comparison produced by Step
G6 (`W9Deep.tCall`, `(tensor:origin-update)`):

> The input is the comparison produced by Step G6, with its argument modules, pairing map `𝒥`,
> reference dimensions `a_i`, and `c_h ∈ J(Z)` (`h ∈ H`). If it is ordinary, enter the tensor
> reductions below. Otherwise use one of the following three exits: (a) complete the comparison
> [by the degree-2 algorithm]; (b) make recursive comparisons [under proper subgroups, or
> satisfying `(tensor:smaller-call)`]; (c) obtain an ordinary comparison
> `C(g'H; A; Z, ρ; Z; 0; T, T')` keeping `H` and the argument spaces,
> and enter the tensor reductions with this input.

The proof of `tensor:affine-reduction` carries out the case analysis: "An
ordinary input is passed on immediately. The direct tests of Lemma `tensor:affine-direct-exits`
give the stated answers when they apply. We now cover every remaining input."

This file defines the local step of Step G7 from two given algorithms:

* `tred`, the tensor reductions (Steps T0–T4, `tensor:tensor-reductions`) on an ordinary comparison,
  with its fibre builder `fibR`;
* `core`, the remaining alternatives of `tensor:affine-reduction` after the ordinary test and the
  direct test (ii) of `tensor:affine-direct-exits`, with its fibre builder
  `fibC`. `core g = (some g', _)` is an equivalent ordinary comparison under the same group
  (the ordinary-comparison format of exit (c)), to be
  passed to the tensor reductions; `core g = (none, o)` is a complete answer or a plan (exits
  (a) and (b)).

The step (`g7With tred core`, fibre builder `fib7With fibR fibC core`):

1. if every listed translation is zero (`W9Deep.zeroC`), the input is ordinary: run `tred` on it;
2. otherwise, if the linear system `(ρ_s - I_Z) b = c_s` on the listed generators `s`
   (`sysMatC`, `W9Deep.sysRhs`) has a solution `b` (`solC`), run `tred` on the ordinary
   comparison `W9Deep.tInst I b`, with source `x + b`, target `y + b` and translations
   `c_s + b - ρ_s(b) = 0` (exit (c) by `tensor:affine-direct-exits`(ii));
3. otherwise run `core`.

The specification of the outcomes: `OrdOK R g g'` (an equivalent ordinary comparison: the call
`g` with new `N`, translations and points, satisfying the invariant, ordinary, with the
transporter of `g`); `LocSpec R fib f o` (a correct local output whose children keep the
bookkeeping and the prime and make the progress of `W3Deep.G5Shape`; `KeepOut`, `ShapeOut` are
the bodies of `W3Deep.G5Keep` and `W3Deep.G5Shape` for the output `o`); `CountOut` (a plan has at
most `p^{6c}` candidate cosets, `c` the least current argument dimension, `tensor:affine-reduction`);
`CoreOK7` (the specification of `core`).
-/

namespace GroupIso.W12G7

open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard)
open GroupIso.W9Deep (sysRow lZ sysRhs tInst zeroC)

/-! ### The direct test (ii) of `tensor:affine-direct-exits` -/

/-- **The matrix of the linear system `(ρ_s - I_Z) b = c_s`** on the listed generators `s`
(`tensor:affine-direct-exits`(ii)): the rows `(s, z)` of the system of
Step G6 (`W9Deep.sysRow`) with no pairing vectors. -/
noncomputable def sysMatC (I : QTMTInst) : FMat :=
  (List.range I.gens.length).flatMap fun s =>
    (List.range I.x.length).map fun z =>
      sysRow I.field.p I.x.length 0 I.gens.length (lZ I s) [] s z

/-- A solution of `(ρ_s - I_Z) b = c_s` on the listed generators, if there is one. -/
noncomputable def solC (I : QTMTInst) : Option FVec :=
  FpLA.solve I.field.p (I.gens.length * I.x.length) (I.x.length + I.gens.length * 0) (sysMatC I)
    (sysRhs I)

/-- **Exit (c) by the direct test** (`tensor:affine-direct-exits`(ii)):
for a solution `b` of `(ρ_s - I_Z) b = c_s`, the ordinary comparison `C(gH; A; Z, ρ; Z; 0; x + b,
y + b)` (`W9Deep.tInst`). -/
noncomputable def exitC (g : CallSt) : Option CallSt :=
  (solC g.1).map fun u => (tInst g.1 (u.take g.1.x.length), g.2)

/-! ### The local step -/

/-- **The ordinary comparison passed to the tensor reductions** by Step G7, if any: the input
itself when every listed translation is zero; the comparison of the direct test (ii); otherwise the
ordinary comparison of `core`. -/
noncomputable def ordOf (core : CallSt → Option CallSt × TLoc) (g : CallSt) : Option CallSt :=
  if zeroC g.1 then some g else (exitC g).elim (core g).1 some

/-- **Step G7 with the tensor reductions** (`tensor:group-reductions`): the tensor reductions `tred` on
the ordinary comparison of `ordOf core`, or the output of `core` (exits (a) and (b)). -/
noncomputable def g7With (tred : CallSt → TLoc) (core : CallSt → Option CallSt × TLoc)
    (g : CallSt) : TLoc :=
  (ordOf core g).elim (core g).2 tred

/-- The fibre builder of `g7With tred core`: that of the tensor reductions at the ordinary
comparison, or that of `core`. -/
noncomputable def fib7With (fibR fibC : FibIn → CallSt) (core : CallSt → Option CallSt × TLoc)
    (x : FibIn) : CallSt :=
  (ordOf core x.1).elim (fibC x) fun g' => fibR (g', x.2)

/-! ### Specifications -/

/-- The call `g` with the subspace `N`, the translations and the two points replaced. -/
def withPts (g : CallSt) (N c : List FVec) (x y : FVec) : CallSt :=
  ({ g.1 with N := N, c := c, x := x, y := y }, g.2)

/-- **An ordinary comparison equivalent to the call `g`** (`tensor:G7`,
`tensor:affine-direct-exits`(ii)): the call `g` with new `N`, translations and
points (so the same group, argument spaces, tensor module and bookkeeping), satisfying the
invariant, with zero translations (`W11DeepT.Ordinary`) and the transporter of `g`. -/
structure OrdOK (R : TRoot) (g g' : CallSt) : Prop where
  pts : ∃ N c x y, g' = withPts g N c x y
  inv : TInv R g'
  ord : GroupIso.W11DeepT.Ordinary g'
  tr_eq : tr g' R.m = tr g R.m

/-- The children of a plan of the output `o` at `f` keep the reference dimensions and the prime:
the body of `W3Deep.G5Keep` (`tensor:the-tensor-reductions`) for the output `o`. -/
def KeepOut (R : TRoot) (fib : FibIn → CallSt) (f : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl →
    (∀ j < pl.1.length, (plQ f pl j).2 = f.2 ∧ pOf (plQ f pl j) = pOf f) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      (fib (f, j, (a, gs))).2 = f.2 ∧ pOf (fib (f, j, (a, gs))) = pOf f

/-- The children of a plan of the output `o` at `f` make progress: the body of `W3Deep.G5Shape`
(the outcomes (ii) of `tensor:group-reduction` and `tensor:tensor-reduction`, `tensor:group-reduction`, `tensor:tensor-reduction`) for the output `o`. -/
def ShapeOut (R : TRoot) (fib : FibIn → CallSt) (f : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl →
    (∀ j < pl.1.length, SmallerNow (plQ f pl j) ∨
      ((∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧ CarriesOrig R f (plQ f pl j) ∧
        2 * imgCard R f (grp (plQ f pl j) R.m) ≤ origCard R f)) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      SmallerNow (fib (f, j, (a, gs))) ∨ ZeroN (fib (f, j, (a, gs)))

/-- **What the steps after Step G6 prove about their output `o` at `f`**: it is correct
(`LocCorrect`), and the children of its plans keep the bookkeeping and the prime (`KeepOut`) and
make progress (`ShapeOut`). -/
def LocSpec (R : TRoot) (fib : FibIn → CallSt) (f : CallSt) (o : TLoc) : Prop :=
  LocCorrect R (TInv R) fib f o ∧ KeepOut R fib f o ∧ ShapeOut R fib f o

/-- The least current argument dimension `c = min_i dim A_i` of the call `g` (`tensor:g7-image-budget`, `tensor:affine-reduction`: "arguments of minimum current dimension"). This is the current minimum at the
contraction comparison, not the minimum `c_0 = min_i a_i` of the reference dimensions that starts
an image budget (`tensor:g7-image-budget`; `c ≤ c_0`, `tensor:g7-image-budget`). -/
def minDim (g : CallSt) : ℕ := min (g.1.d 0) (min (g.1.d 1) (g.1.d 2))

/-- **The number of candidate cosets of a local output of the remaining alternatives**
(`tensor:affine-reduction`: "Only the marked contraction alternatives
produce a family of recursive candidate cosets: each uses at most six marks in arguments of
minimum current dimension. The other exits produce at most one recursive coset or complete all
their cases locally."): a plan of the output `o` at `g` has at most `p^{6c}` cosets, `c` the
least current argument dimension (`minDim`), since the target images of at most six marks in
arguments of `F_p`-dimension `c` form a list of at most `(p^c)^6` tuples, and at most one coset
is at most `p^{6c}` (a same-type tuple uses "at most three marks in a smallest argument, or six
marks on paired arguments of that dimension", `tensor:g7-image-budget`). -/
def CountOut (g : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl → pl.1.length ≤ pOf g ^ (6 * minDim g)

/-- **A correct outcome of the remaining alternatives of Step G7** at the call `g`
(`tensor:affine-reduction`): an equivalent ordinary comparison under the
same group (`OrdOK`), or a local output meeting `LocSpec` for the fibre builder `fibC` whose plans
have at most `p^{6c}` candidate cosets (`CountOut`, `tensor:affine-reduction`).

This is the local content of the lemma. It does not contain the progress in the measure `ν`
(`tensor:tensor-details`; `tensor:g7-offdiagonal-progress`) and the finality of the tuple
charges (`tensor:g7-image-budget`) on which the path bound of `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`)
rests; those are properties of the paths through the dispatcher, not of one local output. -/
structure CoreOK7 (R : TRoot) (fibC : FibIn → CallSt) (g : CallSt) (o : Option CallSt × TLoc) :
    Prop where
  ord : ∀ g', o.1 = some g' → OrdOK R g g'
  loc : o.1 = none → LocSpec R fibC g o.2
  count : o.1 = none → CountOut g o.2

end GroupIso.W12G7
