import GroupIso.ThreeTensor.TTI2.Tree
import GroupIso.Deg2.Controlled

/-!
# The local steps of Algorithm `tensor:algorithm`

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (Steps G1–G7 and T0–T4), with `tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`) and
`tensor:recursive-call-bounds` (proof of `app:tensor`).

## The dispatcher

The local step of a call (`Algs.loc`) follows the order of Algorithm `tensor:algorithm`
(`tensor:algorithm`):

1. an initial call records its reference dimensions and `d` (`initLoc`, `tensor:the-tensor-reductions`);
2. if `N = 0`, return `gH` (`zeroLoc`, `tensor:the-tensor-reductions`);
3. **G1**: if an argument is reducible, split it along an invariant subspace (`g1`);
4. **G2**: if a degree-2 presentation with evaluation arguments is found (`g2p`), solve it by
   `transport:degree-two-evaluation` (`g2s`);
5. **G3**: if `(tensor:smaller-call)` holds, reset the reference dimensions (`resetLoc`);
6. **G4**: if an argument has a permuted decomposition, split it by the orbit of a balanced
   subspace (`g4`);
7. **G5–G7 and T0–T4** (`g5`).

The fibre builder (`Algs.fib`) uses the fibre builder of the step that made the plan.

## The sub-steps

* `step_G2_solve` (`TTI2/G2Solve.lean`, proved from `transport:degree-two-evaluation`): the
  solving part of Step G2 (`G2SolveSpec`).
* `tensor_deep` (`TTI2/Deep/Main.lean`): Steps G1 and G4 meeting their specifications (`G1Spec`,
  `G4Spec`), the presentation of Step G2, Steps G5–G7 and T0–T4, and the cost bound of the whole
  recursion, for every implementation of the G2 solve. It is proved, by the argument of
  `tensor:algorithm-running-time` (`tensor:cost-recursion`), from the algorithmic sub-step
  `W3Deep.deep_steps` (`TTI2/Deep/Steps.lean`, reduced to Steps G1, G4 and G5, `W4Deep.g1_spec`,
  `W5Deep.g4_spec` and `W6Deep.g5_spec`, the orbit bound of Step G5 and the payment of the subspace
  orbits of Steps G4 and G5 (`W7Deep.orbL5_le_pow`, `W7Deep.segLists_of_six`), the origin update
  of Step G6 (`W9Deep.tCall`, `TTI2/Deep/G6/`), the input condition of Step G7
  (`W10Deep.g7Input_of`), and the sub-step `W3Deep.deep_steps_g8`): the same
  steps
  with their correctness, the progress made by the children of Steps G5–G7 and T0–T4
  (`W3Deep.G5Shape`), and part (ii) of `tensor:recursive-call-bounds` for every segment of calls
  with fixed reference dimensions;
  parts (i) and (iii) are proved from the shapes of the steps (`W3Deep.segWork`).

The initial bookkeeping, the case `N = 0` and Step G3 need no structure theory; they are proved
in `TTI2/Basic.lean`.

## Why the steps and their cost bounds form one sub-step

The candidate lists of Steps G4, G5, G7(b), T1 and T2 are paid for, in the proofs of
`tensor:recursive-call-bounds` (`app:tensor`) and `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), by a path argument: along a path with fixed reference dimensions the charges of
high-rank contractions telescope in the measure `ν` of the distinct selected natural types
(`tensor:tensor-details`), which only merge, and the remaining charges are paid by the dimension loss
at the next reset. These steps read the selected classical product `D` of `thm:large-component`:
the degree-2 presentation of G2 exists unless all three arguments carry large classical components
(`tensor:degree-two-exit`), G5 splits multiplicities of large natural modules, G6 and G7 use the
pairing maps of the natural modules, and T0–T4 compare the types of the arguments under `D`. A
specification of a single step that bounds the running time therefore needs `ν`, defined from
the selected classical product by `W14G7P.nuSel`. `TTI2/Deep/Steps.lean` proves the path bounds
for the assembled steps.

Steps G1 and G4 have specifications by dimensions and transporters (`G1Shape`, `G4Shape`: the
layer weights `∏_i dim A_i` of G1 add up, `tensor:group-local-bounds`; the orbit of G4 has at most
`2^s ≤ p^{dim A_k}` members whose layers meet the reset test, `tensor:balanced-subspace`), but
these do not pin down the content of the layer comparisons they construct: that the new arguments
are subquotients of the old ones with the induced action, and that the new tensors, subspaces and
translations are the induced ones. The later steps rely on that content (types under `D`, and the
translations coming from the original flags, `struct:flag-translations`, used at `tensor:restriction-c-r`). A sub-step quantified over all implementations of G1 and G4 meeting `G1Spec` and
`G4Spec` would therefore not follow from the paper; separating them needs specifications that fix
the layer comparisons in the coordinates of `Z` (the Kronecker coordinates of
`V₁ ⊗ V₂ ⊗ V₃`). So G1 and G4 are provided by the same sub-step, which must meet their
specifications. Steps G1 and G4 are now constructed and proved (`W4Deep.g1_spec`, `TTI2/Deep/G1/`;
`W5Deep.g4_spec`, `TTI2/Deep/G4/`), and so is Step G5 (`W6Deep.g5_spec`, `TTI2/Deep/G5/`): the
sub-step `W3Deep.deep_steps_g6` provides the other steps for the dispatcher with these Steps G1,
G4 and G5, whose layer comparisons are thereby fixed in the Kronecker coordinates of `Z`. It is
reduced to the construction of Step G6 (`TTI2/Deep/G6/`) and the remaining sub-step
`W3Deep.deep_steps_g8` (the solvability of the system of Step G6, and Steps G2 (presentation), G7
and T0–T4 on the comparison after the origin update of Step G6, under the input condition of Step
G7, which is proved from that solvability, `W10Deep.g7Input_of`).
The solving
part of G2 only returns an answer, which its specification determines, so `tensor_deep` holds for
every implementation of it.
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn encTLoc encFibIn plQ plR
  SplitOK IsRoot)

/-! ### The dispatcher -/

/-- The step algorithms of the dispatcher. -/
structure Algs where
  /-- Step G1: a split along an invariant subspace, or `none` if all arguments are irreducible. -/
  g1 : CallSt → Option TLoc
  /-- The fibre builder of Step G1. -/
  fib1 : FibIn → CallSt
  /-- Step G2, structural part: a degree-2 presentation of the comparison with evaluation
  arguments, if one is found. -/
  g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst
  /-- Step G2, solving part: the answer from a degree-2 presentation. -/
  g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut
  /-- Step G4: a split by the orbit of a balanced subspace, or `none`. -/
  g4 : CallSt → Option TLoc
  /-- The fibre builder of Step G4. -/
  fib4 : FibIn → CallSt
  /-- Steps G5–G7 and T0–T4. -/
  g5 : CallSt → TLoc
  /-- The fibre builder of Steps G5–G7 and T0–T4. -/
  fib5 : FibIn → CallSt

namespace Algs

variable (A : Algs)

/-- After Step G2: Step G3, then Step G4, then Steps G5–G7 and T0–T4. -/
def afterG2 (f : CallSt) : TLoc := if smallerB f then resetLoc f else (A.g4 f).elim (A.g5 f) id

/-- After Step G1: Step G2, then the rest. -/
def afterG1 (f : CallSt) : TLoc := (A.g2p f).elim (A.afterG2 f) fun J => (none, A.g2s (f, J))

/-- After the case `N = 0`: Step G1, then the rest. -/
def afterZero (f : CallSt) : TLoc := (A.g1 f).elim (A.afterG1 f) id

/-- **The local step of Algorithm `tensor:algorithm`** (`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`). -/
def loc (f : CallSt) : TLoc :=
  if initB f then (if zeroB f then zeroLoc f else A.afterZero f) else initLoc f

/-- The fibre builder after Step G2. -/
def fibG2 (x : FibIn) : CallSt :=
  if smallerB x.1 then trivFib x else (A.g4 x.1).elim (A.fib5 x) fun _ => A.fib4 x

/-- The fibre builder after Step G1. -/
def fibG1 (x : FibIn) : CallSt := (A.g2p x.1).elim (A.fibG2 x) fun _ => trivFib x

/-- The fibre builder after the case `N = 0`. -/
def fibZero (x : FibIn) : CallSt := (A.g1 x.1).elim (A.fibG1 x) fun _ => A.fib1 x

/-- **The fibre builder** (`transport:fiber`): that of the step which made the plan
of the call. -/
def fib (x : FibIn) : CallSt :=
  if initB x.1 then (if zeroB x.1 then trivFib x else A.fibZero x) else trivFib x

end Algs

/-! ### Specifications -/

/-- **The specification of Step G1** (`tensor:G1`; `tensor:flag-comparison`,
`tensor:flag-layer-inputs`, `tensor:G1-proof`). Polynomial time, and on every initialized call with
`N ≠ 0`: the step passes exactly when every argument is irreducible; otherwise it returns a
correct answer or a correct plan of the shape `G1Shape` (successive comparisons on the two layers
of a split of a reducible argument along an invariant subspace). This specification fixes the
dimensions and the transporters of the children, not the layer comparisons themselves (see the
module docstring). -/
def G1Spec (g1 : CallSt → Option TLoc) (fib1 : FibIn → CallSt) : Prop :=
  ComputableInPolyTime g1 encCallSt (encOption encTLoc) ∧
    ComputableInPolyTime fib1 encFibIn encCallSt ∧
    ∀ R f, TInv R f → Initialized f → ¬ ZeroN f →
      (g1 f = none ↔ ∀ k < 3, IrredArg f k) ∧
      ∀ o, g1 f = some o → LocCorrect R (TInv R) fib1 f o ∧ G1Shape R fib1 f o

/-- **The specification of Step G4** (`tensor:group-reductions`; `tensor:balanced-subspace`,
`tensor:G4-proof`). Polynomial time, and on every initialized call with `N ≠ 0` whose arguments are
irreducible: the step passes exactly when no argument has a decomposition permuted by `H`;
otherwise it returns a correct answer or a correct plan of the shape `G4Shape` (the cosets of the
stabilizer of a balanced subspace `L`, each split along `L`). -/
def G4Spec (g4 : CallSt → Option TLoc) (fib4 : FibIn → CallSt) : Prop :=
  ComputableInPolyTime g4 encCallSt (encOption encTLoc) ∧
    ComputableInPolyTime fib4 encFibIn encCallSt ∧
    ∀ R f, TInv R f → Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
      (g4 f = none ↔ ∀ k < 3, PrimArg f k) ∧
      ∀ o, g4 f = some o → LocCorrect R (TInv R) fib4 f o ∧ G4Shape R fib4 f o

/-- **A degree-2 presentation with evaluation arguments** `J` of the call `f` (Step G2, `tensor:G2`, and `tensor:degree-two-exit`, `tensor:G2-proof`), for the catalogue constants `κ`, `β` and
the threshold constant `C`: a valid instance of `quadratic:evaluation-problem` with three positions
(`GroupIso.Deg2.EvalQTMTInst.Valid 3 κ β C`, at most two active factors in each summand and a
controlled catalogue) on the same permutation group (the same field, degree and generators), whose
transporter is that of `f`. In the paper `J` is the comparison of source `0` and target `φ(w)` on
`N'/P'` under the action `φ ρ_h φ⁻¹ + φ(δ_h)`, for an explicit equivariant bijection
`φ : N → N'/P'`; its transporter is `{h ∈ H : δ_h = w} = Trans_{H,α}(x, y)`. -/
def G2Pres (κ β C : ℕ) (f : CallSt) (J : GroupIso.Deg2.EvalQTMTInst) : Prop :=
  J.Valid 3 κ β C ∧ J.base.field = f.1.field ∧ J.base.m = f.1.m ∧ J.base.gens = f.1.gens ∧
    tr (J.base, f.2) f.1.m = tr f f.1.m

/-- **The specification of the solving part of Step G2** (`tensor:group-reductions`), for the constants
`κ`, `β`, `C`: polynomial time, and from a degree-2 presentation of a call it returns the complete
transporter of the call, with at most `L²` generators. -/
def G2SolveSpec (κ β C : ℕ) (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut) : Prop :=
  ComputableInPolyTime g2s (encPair encCallSt GroupIso.Deg2.EvalQTMTInst.enc) QTMTInst.encOut ∧
    ∀ R f J, TInv R f → G2Pres κ β C f J → PostT R f (g2s (f, J))

end GroupIso.ThreeTensor.TTI2
