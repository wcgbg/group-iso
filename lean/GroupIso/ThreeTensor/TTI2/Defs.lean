import GroupIso.ThreeTensor.TTI.Local
import GroupIso.ThreeTensor.State

/-!
# The local reductions of the recursive tensor comparison: call states and invariant

`tensor:state`, `tensor:the-group-reductions` (the reference dimensions and the reset condition
`(tensor:smaller-call)`), `tensor:the-tensor-reductions` (the initial reference dimensions and the case `N = 0`),
`tensor:algorithm` (`(tensor:restricted-call)`, `transport:fiber`, `(tensor:union-return)`).

The local step of Algorithm `tensor:algorithm` is assembled in `TTI2/Assembly.lean` from the steps
stated in `TTI2/Steps.lean`. This file fixes the data they share.

* **Bookkeeping.** A call is a `GroupIso.Deg2.Alg.CallSt`: a `QTMTInst` over `F_p` with three
  listed argument spaces `V_i = A_i^*` and `Z = V₁ ⊗ V₂ ⊗ V₃ = Hom(A₁ ⊗ A₂ ⊗ A₃, F_p)`
  (`TTI.rootShape`), and a bookkeeping `Book`. The bookkeeping of an initial call is empty
  (`TTI.rootBook`); the first local step records (`bookWith`) the reference dimensions
  `a_i = dim A_i` (`tensor:the-group-reductions`) in its first list and the original dimension
  `d = Σ_i (dim U_i + dim U_i^*) = 2 Σ_i dim A_i` (`tensor:the-group-reductions`) in its last entry
  (`GroupIso.Deg2.Alg.origDim`, as in §7). The threshold `T_cl = p^{C_* d}` of every step is
  computed from this stored `d`. A reset (Step G3) replaces the reference dimensions by the
  current dimensions and keeps `d`.
* **The original spaces.** In `tensor:state` the group `H ≤ Γ = ∏ GL(U_i)` is a matrix group
  acting on the original spaces `U_i^*`, and the arguments are presented as subquotients of them;
  Steps G1 and G6 use the action on all the original flag quotients, including those outside the
  current arguments (`tensor:G1-proof`, `tensor:restriction-c-r`). A call lists the current arguments as
  modules `0, 1, 2`; until an argument is first replaced by a subquotient they are the original
  spaces, and from then on the call also lists the original spaces, with the action of its group,
  as modules `3, 4, 5`, which the tensor module does not use (`origIdx`, `CarriesOrig`).
* **The invariant** `TInv`: the call is a valid degree-3 instance over `F_p` with the root's
  permutation degree, in the form of `tensor:state` (three arguments, `Z = V₁ ⊗ V₂ ⊗ V₃`,
  `P = 0`, possibly the three original spaces as further modules), with the uniform size bounds of
  `tensor:group-local-bounds`(iv) (`tensor:group-local-bounds`) measured by the length `L` of the
  initial call, and either the empty bookkeeping of an initial call or consistent reference
  dimensions: `dim A_i ≤ a_i`, `2 Σ a_i ≤ d` and `p^d ≤ L⁴`. The local step is correct on every
  call satisfying `TInv`; the steps that need the history of a call (that it arises from an
  initial call, `tensor:group-details`) are stated for the calls reachable from an initial call
  (`TTI2.Reach`).
* **The structural predicates** read by the steps: `ZeroN` (`N = 0`), `IrredArg` (an irreducible
  argument, after Step G1), `PrimArg` (no permuted decomposition, after Step G4), and
  `SmallerNow` (the reset test of Step G3, `(tensor:smaller-call)` for the current dimensions).
* **The local constructions** that need no structure theory: the initial bookkeeping
  (`initLoc`), the answer for `N = 0` (`zeroLoc`), the reset of Step G3 (`resetLoc`), and the
  trivial fibre (`trivFib`) of a plan with one updated comparison.
* **The shapes of the flag splits** of Steps G1 and G4 (`G1Shape`, `G4Shape`): the progress
  the cost argument needs from them, and that the children carry the original spaces.

## Why the selected natural types and `ν` are not recorded

The cost argument of the paper (`tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`) follows the
selected natural types along a path and charges the candidate lists to the decrease of `ν`
(`tensor:tensor-details`) and of the reference dimensions. The bound it proves for the work below
a call, `p^{C Σ_i a_i} (1 + P)^{R+1}` (`tensor:cost-recursion`), depends only on the reference
dimensions `a_i`, the stored `d` and the input length, not on the history of the call. So the
potential of a call (`TTI2.tpot`) is the work of its own subtree, and the invariant records only
what this bound reads. The types and `ν` are mathematical objects of the proof of that bound,
derived from the selected classical product (`W9Deep.dG` and `W14G7P.nuSel`).
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn encTLoc encFibIn plQ plR
  SplitOK IsRoot rootShape rootBook)

/-! ### Bookkeeping -/

/-- The reference dimension `a_i` (`tensor:the-group-reductions`): the entry `i` of the first list of the
bookkeeping. -/
def refDim (f : CallSt) (i : ℕ) : ℕ := f.2.1.getD i 0

/-- The bookkeeping records the three reference dimensions (after the first local step). -/
def Initialized (f : CallSt) : Prop := f.2.1.length = 3

/-- The current argument dimensions `dim A_i = dim V_i`, as a list. -/
def dimsL (I : QTMTInst) : List ℕ := [I.d 0, I.d 1, I.d 2]

/-- The bookkeeping with reference dimensions the current argument dimensions of `I` and stored
original dimension `d` (`tensor:the-group-reductions` at the initial call, `tensor:G6` at a reset). -/
def bookWith (I : QTMTInst) (d : ℕ) : Book := (dimsL I, [], [], [], 0, d)

/-- **Consistent bookkeeping** of an initialized call, for the root parameters `R`: three
reference dimensions with `dim A_i ≤ a_i` (`tensor:the-group-reductions`), the other components empty, the
stored original dimension `d ≥ 2 Σ a_i` (`tensor:the-group-reductions`: `d = 2 Σ_i dim A_i` at the initial
call, and the reference dimensions only decrease), and `p^d ≤ L⁴`, which makes the bounds
`p^{O(d)}` of the paper polynomial in the input length (at the initial call
`p^{d/2} ≤ budget ≤ L`, `QTMTInst.ValidOver.budget`). -/
structure BookOK (R : TRoot) (f : CallSt) : Prop where
  len : f.2.1.length = 3
  rest : f.2.2.1 = [] ∧ f.2.2.2.1 = [] ∧ f.2.2.2.2.1 = [] ∧ f.2.2.2.2.2.1 = 0
  dim_le : ∀ i < 3, f.1.d i ≤ refDim f i
  ref_le : 2 * (refDim f 0 + refDim f 1 + refDim f 2) ≤ origDim f
  pd_le : pOf f ^ origDim f ≤ (R.L * R.L) * (R.L * R.L)

/-- **The invariant of the calls** of Algorithm `tensor:algorithm` for the root parameters `R`
(`tensor:state`, with the uniform size bounds of `tensor:group-local-bounds`(iv)): a valid degree-3 instance over `F_p` with the root's permutation degree
(`TTI.CallOK`), with three argument spaces (and possibly the three original spaces as further
modules), `Z = V₁ ⊗ V₂ ⊗ V₃` and `P = 0` (the form of `tensor:state`); the prime and the
permutation degree at most `L`; the budget at most `L` with three modules and at most `L²` with
six (listing the original spaces doubles the dimensions counted by the budget,
`QTMTInst.ValidOver.budget`, so the budget is squared then); at most `L²` generators and
translations (succinct generating sets, `tensor:group-local-bounds`); at most `dim Z + L` spanning
vectors of `N`; and the empty bookkeeping of an initial call or a consistent one (`BookOK`). -/
structure TInv (R : TRoot) (f : CallSt) : Prop where
  ok : CallOK R f
  mods : (f.1.dims.length = 3 ∧ f.1.budget ≤ R.L) ∨ (f.1.dims.length = 6 ∧ f.1.budget ≤ R.L * R.L)
  shape : f.1.shape = rootShape
  P_nil : f.1.P = []
  m_le : R.m ≤ R.L
  p_le : pOf f ≤ R.L
  gens_le : f.1.gens.length ≤ R.L * R.L
  c_le : f.1.c.length ≤ R.L * R.L
  N_le : f.1.N.length ≤ f.1.D + R.L
  book : f.2 = rootBook ∨ BookOK R f

/-! ### Structural predicates -/

/-- `N = 0` (`tensor:the-tensor-reductions`: "If `N = 0`, return `gH`"). -/
def ZeroN (f : CallSt) : Prop := f.1.Nsp (decFp (pOf f)) = ⊥

/-- **The argument `k` is irreducible** (the outcome of Step G1 with a single layer, `tensor:G1`, `tensor:G1-proof`): the listed space `V_k = A_k^*` is an irreducible `F_p H`-module for the
representation given by the listed matrices. (`A_k` is irreducible if and only if its dual is.) -/
def IrredArg (f : CallSt) (k : ℕ) : Prop :=
  ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ →
    ∀ W : Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f)),
      (∀ h : f.1.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤

/-- **The argument `k` has no permuted decomposition** (the outcome of Step G4 that does not
split, `tensor:G7`, `tensor:degree-two-exit`): `V_k` has no decomposition into `s ≥ 2` nonzero
subspaces permuted by `H`. (A decomposition `A_k = D_1 ⊕ ⋯ ⊕ D_s` permuted by `H` dualizes to
one of `V_k = A_k^*`, and conversely.) -/
def PrimArg (f : CallSt) (k : ℕ) : Prop :=
  ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ →
    ∀ (s : ℕ) (W : Fin s → Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f))),
      2 ≤ s → (∀ i, W i ≠ ⊥) → iSupIndep W → ⨆ i, W i = ⊤ →
      (∀ (h : f.1.H) i, ∃ j, (W i).map (Matrix.toLin' (ρ k h)) = W j) → False

/-- **The reset test** of Step G3 (`tensor:G6`): the current dimensions satisfy
`(tensor:smaller-call)` relative to the reference dimensions. -/
def SmallerNow (f : CallSt) : Prop :=
  SmallerCall (fun i : Fin 3 => refDim f i) (fun i : Fin 3 => f.1.d i)

/-! ### Tests -/

/-- The bookkeeping is initialized. -/
def initB (f : CallSt) : Bool := f.2.1.length == 3

/-- The listed spanning vectors of `N` are zero modulo `p`. -/
def zeroB (f : CallSt) : Bool := f.1.N.all fun v => v.all fun e => e.headD 0 % f.1.field.p == 0

/-- The reset test, as a Boolean. -/
def smallerB (f : CallSt) : Bool :=
  (decide (f.1.d 0 ≤ refDim f 0) && decide (f.1.d 1 ≤ refDim f 1) &&
      decide (f.1.d 2 ≤ refDim f 2)) &&
    ((decide (0 < refDim f 0) && decide (128 * f.1.d 0 ≤ 127 * refDim f 0)) ||
      (decide (0 < refDim f 1) && decide (128 * f.1.d 1 ≤ 127 * refDim f 1)) ||
      (decide (0 < refDim f 2) && decide (128 * f.1.d 2 ≤ 127 * refDim f 2)))

/-! ### Local constructions -/

/-- The trivial comparison with group `⟨gs⟩`: zero argument spaces, so `Z = N = 0` and its
transporter is the whole group (budget `1 = p^0`). -/
def trivInst (I : QTMTInst) (gs : List (List ℕ)) : QTMTInst where
  field := I.field
  m := I.m
  gens := gs
  dims := [0, 0, 0]
  reps := gs.map fun _ => [[], [], []]
  shape := rootShape
  P := []
  N := []
  c := gs.map fun _ => []
  x := []
  y := []
  budget := 1

/-- The bookkeeping of a trivial fibre: initialized, with reference dimensions `0` and stored
original dimension `0`. It is never read: the local step answers a call with `N = 0` at once. -/
def trivBook : Book := ([0, 0, 0], [], [], [], 0, 0)

/-- **The trivial fibre** of a plan with one updated comparison (`tensor:cost-recursion`): after the
quotient answer `a ⟨gs⟩` of the updated comparison, which has the same transporter, nothing is
left to compare; the fibre call has group `⟨gs⟩` and `N = 0`. Its bookkeeping is initialized
(`trivBook`), so that its local step is the answer for `N = 0` (`zeroLoc`). (With the
bookkeeping of the parent, the trivial fibre of the first step of an initial call would be
uninitialized, its local step would be `initLoc` again, and the tree below every initial call
with a nonempty transporter would be infinite.) -/
def trivFib (x : FibIn) : CallSt := (trivInst x.1.1 x.2.2.2, trivBook)

/-- A plan with one coset `r = 1` and one updated comparison `g` (`tensor:cost-recursion`). -/
def oneLoc (f g : CallSt) : TLoc := (some ([idL f.1.m], [g]), none)

/-- **The first local step of an initial call** (`tensor:the-tensor-reductions`): record the reference
dimensions `a_i = dim A_i` and the original dimension `d = 2 Σ_i dim A_i`, and continue with the
same comparison. -/
def initLoc (f : CallSt) : TLoc := oneLoc f (f.1, bookWith f.1 (2 * (f.1.d 0 + f.1.d 1 + f.1.d 2)))

/-- **The answer for `N = 0`** (`tensor:the-tensor-reductions`): `gH`, as the witness `1` and the generators of
`H`. -/
def zeroLoc (f : CallSt) : TLoc := (none, some (idL f.1.m, f.1.gens))

/-- **Step G3** (`tensor:G6`): the recursive call on the same comparison with the current
dimensions as reference dimensions; the original dimension `d` is kept. -/
def resetLoc (f : CallSt) : TLoc := oneLoc f (f.1, bookWith f.1 (origDim f))

/-! ### Specifications of the local steps -/

/-- **A correct local output** at the call `f` for the invariant `Inv` and the fibre builder
`fib`: the complete answer, or a correct plan (`TTI.SplitOK`). This is `TTI.LocOK` without the
cost part `TTI.SplitPot`, which is the business of the potential. -/
def LocCorrect (R : TRoot) (Inv : CallSt → Prop) (fib : FibIn → CallSt) (f : CallSt)
    (o : TLoc) : Prop :=
  (o.1 = none → PostT R f o.2) ∧ ∀ pl, o.1 = some pl → SplitOK R Inv fib f pl

/-- The call `q` is a layer of a split of the argument `k` of `f` (`tensor:splitting-argument-along-invariant-subspace`, `tensor:G1-proof`): the same bookkeeping (reference dimensions and `d`), the other arguments unchanged,
and the argument `k` replaced by a proper subquotient. -/
structure QLayer (f q : CallSt) (k : ℕ) : Prop where
  book : q.2 = f.2
  k_lt : k < 3
  other : ∀ i < 3, i ≠ k → q.1.d i = f.1.d i
  lt : q.1.d k < f.1.d k

/-- The calls `q` and `φ` are the two layers of the split of the argument `k` of `f` along a
subspace `L` (`tensor:splitting-argument-along-invariant-subspace`): the comparisons on `L` and on `A_k/L`, of complementary
dimensions. -/
def FLayer (f q φ : CallSt) (k : ℕ) : Prop := QLayer f φ k ∧ q.1.d k + φ.1.d k = f.1.d k

/-- The index of the module carrying the original space `i` in the call `f`: the current argument
`i` while no argument has been replaced (three listed modules), otherwise the module `3 + i`. -/
def origIdx (f : CallSt) (i : ℕ) : ℕ := if f.1.dims.length = 6 then 3 + i else i

/-- **The call `g` carries the original spaces of `f`** (`tensor:state`, `tensor:G1-proof`): `g`
lists six modules, over the same field; its modules `3, 4, 5` have the dimensions of the original
spaces of `f`, its group is a subgroup of that of `f`, and the listed matrices of its generators on
these modules are those of the original action of `f` (decoded with the prime of `f`, as matrices
of the dimension of the original space). -/
structure CarriesOrig (R : TRoot) (f g : CallSt) : Prop where
  len : g.1.dims.length = 6
  field : g.1.field = f.1.field
  dim : ∀ i < 3, g.1.d (3 + i) = f.1.d (origIdx f i)
  le : grp g R.m ≤ grp f R.m
  act : ∀ ρ, (GroupIso.Deg2.Alg.instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ i < 3,
    ∀ j < g.1.gens.length, ∀ σ, PermRep R.m (g.1.gens.getD j []) σ → ∀ hσ : σ ∈ grp f R.m,
      decMat (decFp (pOf f)) (f.1.d (origIdx f i)) (f.1.d (origIdx f i))
          ((g.1.reps.getD j []).getD (3 + i) []) = ρ (origIdx f i) ⟨σ, hσ⟩

/-- **The shape of a plan of Step G1** (`tensor:G1`, `tensor:flag-comparison`,
`tensor:flag-layer-inputs`): successive comparisons, with one coset `r = 1`; the quotient call
has group `H` and is the comparison on the top layer of the split of an argument `A_k` along an
`H`-invariant subspace `L`, and every fibre call is the comparison on the complementary layer.
In the multilinear arguments the first comparison restricts to `F ≤ A_k`, and the fibre uses `A_k/F`. On the dual coefficient space the corresponding pieces are the quotient by the annihilator of `F` and the annihilator itself. The children carry the original spaces (`CarriesOrig`). -/
def G1Shape (R : TRoot) (fib : FibIn → CallSt) (f : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl → pl.1.length = 1 ∧ PermRep R.m (plR pl 0) 1 ∧
    grp (plQ f pl 0) R.m = grp f R.m ∧ ∃ k, (QLayer f (plQ f pl 0) k ∧
      CarriesOrig R f (plQ f pl 0)) ∧
      ∀ a gs, PostT R (plQ f pl 0) (some (a, gs)) →
        FLayer f (plQ f pl 0) (fib (f, 0, (a, gs))) k ∧ CarriesOrig R f (fib (f, 0, (a, gs)))

/-- **The shape of a plan of Step G4** (`tensor:group-reductions` and `tensor:balanced-subspace`,
`tensor:G4-proof`): for a decomposition `A_k = D_1 ⊕ ⋯ ⊕ D_s`, `s ≥ 2`, permuted by `H`, and
`L = D_1 ⊕ ⋯ ⊕ D_{⌊s/2⌋}`, the cosets `u K` of `K = Stab_H(L)`, at most `|H · L| ≤ 2^s` of them
with `s ≤ dim A_k`; in each coset the restricted comparison `(tensor:restricted-call)` is split
along `L`: the quotient call is the comparison on `L`, the fibre call the comparison on `A_k/L`,
and both have dimension at most `2 dim A_k / 3` in the argument `k`. The children carry the
original spaces (`CarriesOrig`). -/
def G4Shape (R : TRoot) (fib : FibIn → CallSt) (f : CallSt) (o : TLoc) : Prop :=
  ∀ pl, o.1 = some pl → ∃ k s, 2 ≤ s ∧ s ≤ f.1.d k ∧ pl.1.length ≤ 2 ^ s ∧
    ∀ j < pl.1.length, (QLayer f (plQ f pl j) k ∧ 3 * (plQ f pl j).1.d k ≤ 2 * f.1.d k ∧
        CarriesOrig R f (plQ f pl j)) ∧
      ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        FLayer f (plQ f pl j) (fib (f, j, (a, gs))) k ∧
          3 * (fib (f, j, (a, gs))).1.d k ≤ 2 * f.1.d k ∧ CarriesOrig R f (fib (f, j, (a, gs)))

end GroupIso.ThreeTensor.TTI2
