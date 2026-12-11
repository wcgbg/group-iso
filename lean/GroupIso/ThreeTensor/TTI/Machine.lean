import GroupIso.Deg2.Alg.Algorithm
import GroupIso.Deg2.Alg.Engine

/-!
# The recursive tensor comparison as a fuelled machine

`tensor:algorithm` (Algorithm `tensor:algorithm`: its input and output conventions, the restricted
call `(tensor:restricted-call)`, the quotient and fibre of `transport:fiber`, and the union return
`(tensor:union-return)`). The recursion of Algorithm `tensor:algorithm` is run on the machine with
continuations of `GroupIso.Deg2.Alg` (`Deg2/Alg/Engine.lean`), with a unary budget as fuel.

A call is a `GroupIso.Deg2.Alg.CallSt`: the current comparison as a `QTMTInst` over `F_p` (the
group `H` by permutation generators, the argument spaces `A_i` with the action matrices of the
generators, the tensor module `Z`, the subspaces `P ≤ N`, the translations and the two points),
together with a bookkeeping component that is at the disposal of the local step (the reference
dimensions `a_i` of `tensor:the-group-reductions`, the original dimension `d`, the recorded flags). A call
returns `Trans_{H,α}(x, y)` itself; the left multiplier `g` of `tensor:state` is kept by the
caller, as in `Deg2/Alg/State.lean`.

The local work of a call is a single function `loc` (the steps G1–G7 and T0–T4 of
`tensor:algorithm`). It returns either the complete answer, or a *plan*: a list of cosets `r_j H'`
covering `H`, each with a quotient call. After the quotient answer `a_j K_j` of the coset `j`, the
function `fib` builds its fibre call (`transport:fiber`; for a plain candidate
coset of `(tensor:restricted-call)` the fibre is trivial). The machine combines the answers
`r_j a_j b_j ⟨gs_j⟩` of the cosets as they arrive (`GroupIso.Deg2.Alg.addPiece`, the union return
`(tensor:union-return)` of `tensor:algorithm`, with succinct generating sets of
`sims71_succinctGens`). Every form of reduction of `tensor:cost-recursion` is a plan:

* successive flag comparisons (G1): one coset `r = 1`, the quotient on the top grade and the
  fibre on the rest;
* candidate cosets (G4, G5, G7(b), T1, T2): one coset per candidate, with trivial fibres;
* one updated comparison (G3, T3(a), T4): one coset `r = 1` with a trivial fibre.

## Main definitions

* `TPlan`, `TLoc`, `FibIn`: plans, outputs of the local step, inputs of the fibre builder.
* `Steps`: the local step, the fibre builder and the succinct generating set.
* `solve`: the machine run from a call, with fuel and a watchdog bound.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Res encRes run cmOf addPiece compress permMulL)

/-- A plan: the representatives `r_j` of the cosets `r_j H'` of the split, and their quotient
calls. -/
abbrev TPlan : Type := List (List ℕ) × List CallSt

/-- The encoding of plans. -/
noncomputable abbrev encTPlan : TPlan ↪ List Bool := encPair encPermLs (encList encCallSt)

/-- The output of the local step: `(none, out)` is the complete answer `out`; `(some pl, _)` is a
plan. -/
abbrev TLoc : Type := Option TPlan × TransOut

/-- The encoding of local-step outputs. -/
noncomputable abbrev encTLoc : TLoc ↪ List Bool := encPair (encOption encTPlan) QTMTInst.encOut

/-- The input of the fibre builder: the call, the coset index and the quotient answer. -/
abbrev FibIn : Type := CallSt × ℕ × (List ℕ × List (List ℕ))

/-- The encoding of fibre-builder inputs. -/
noncomputable abbrev encFibIn : FibIn ↪ List Bool :=
  encPair encCallSt (encPair encUnary (encPair encPermL encPermLs))

/-- Continuation data `(j, phase, acc)`: the coset `j` waits for its quotient answer
(`phase = none`) or, after the quotient witness `a_j`, for its fibre answer (`phase = some a_j`);
`acc` is the combined answer of the earlier cosets. -/
abbrev TK : Type := ℕ × Option (List ℕ) × TransOut

/-- The encoding of continuation data. -/
noncomputable abbrev encTK : TK ↪ List Bool :=
  encPair encUnary (encPair (encOption encPermL) QTMTInst.encOut)

/-- Frames: a new call (`none`) or a continuation of a call. -/
abbrev TFrame : Type := CallSt × Option TK

/-- The encoding of frames. -/
noncomputable abbrev encTFrame : TFrame ↪ List Bool := encPair encCallSt (encOption encTK)

/-- The encoding of the results of a step of the machine. -/
noncomputable abbrev encTR : Res TFrame TransOut ↪ List Bool := encRes encTFrame QTMTInst.encOut

/-- The local work of the recursion: the local step `loc` (Steps G1–G7 and T0–T4 of
`tensor:algorithm`), the fibre builder `fib`, and the succinct generating set `sg` of
`sims71_succinctGens` on tuples `(m, gens)`. -/
structure Steps where
  loc : CallSt → TLoc
  fib : FibIn → CallSt
  sg : ℕ × List (List ℕ) → List ℕ

variable (S : Steps)

/-- The coset representative `r_j` of a plan (the default `[]` is never used). -/
def plR (pl : TPlan) (j : ℕ) : List ℕ := pl.1.getD j []

/-- The quotient call of the coset `j` of a plan (the default `f` is never used). -/
def plQ (f : CallSt) (pl : TPlan) (j : ℕ) : CallSt := pl.2.getD j f

/-- The plan of a call (empty when the local step returns an answer). -/
def planOf (f : CallSt) : TPlan := (S.loc f).1.getD ([], [])

/-- Call the quotient call of the coset `j`, to be continued with the combined answer `acc`. -/
def callQ (f : CallSt) (j : ℕ) (acc : TransOut) : Res TFrame TransOut :=
  (some ((plQ f (planOf S f) j, none), (f, some (j, none, acc))), none)

/-- After the coset `j`: the next coset, or the combined answer. -/
def nextC (f : CallSt) (j : ℕ) (acc : TransOut) : Res TFrame TransOut :=
  if j + 1 < (planOf S f).1.length then callQ S f (j + 1) acc else (none, acc)

/-- **A new call**: the answer of the local step, or the first coset of its plan. -/
def startCall (f : CallSt) : Res TFrame TransOut :=
  (S.loc f).1.elim (none, (S.loc f).2) fun pl =>
    if 0 < pl.1.length then callQ S f 0 none else (none, none)

/-- The combined answer after the fibre answer `b` of the coset `j`, whose quotient witness is
`a_j`: add `r_j a_j b ⟨gs⟩` (`(tensor:union-return)`). -/
def accAfter (f : CallSt) (j : ℕ) (aj : List ℕ) (acc b : TransOut) : TransOut :=
  b.elim acc fun ans => addPiece S.sg (cmOf f) acc
    (permMulL (cmOf f) (permMulL (cmOf f) (plR (planOf S f) j) aj) ans.1) ans.2

/-- After the quotient answer `ans = (a_j, gs)` of the coset `j`: call its fibre. -/
def fibStep (f : CallSt) (j : ℕ) (acc : TransOut) (ans : List ℕ × List (List ℕ)) :
    Res TFrame TransOut :=
  (some ((S.fib (f, j, ans), none), (f, some (j, some ans.1, acc))), none)

/-- The quotient answer `a` of the coset `j` arrives: skip the coset if it is empty. -/
def quotRet (f : CallSt) (j : ℕ) (acc a : TransOut) : Res TFrame TransOut :=
  a.elim (nextC S f j acc) (fibStep S f j acc)

/-- The fibre answer `b` of the coset `j` arrives: combine and go to the next coset. -/
def fibRet (f : CallSt) (j : ℕ) (acc : TransOut) (aj : List ℕ) (b : TransOut) :
    Res TFrame TransOut :=
  nextC S f j (accAfter S f j aj acc b)

/-- **A continuation** `(j, phase, acc)` of the call `f` receiving the answer `a`. -/
def resumeK (f : CallSt) (k : TK) (a : TransOut) : Res TFrame TransOut :=
  k.2.1.elim (quotRet S f k.1 k.2.2 a) fun aj => fibRet S f k.1 k.2.2 aj a

/-- The machine step on a new frame. -/
def startF (fr : TFrame) : Res TFrame TransOut := fr.2.elim (startCall S fr.1) fun _ => (none, none)

/-- The machine step on a continuation frame. -/
def resumeF (fr : TFrame) (a : TransOut) : Res TFrame TransOut :=
  fr.2.elim (none, none) fun k => resumeK S fr.1 k a

/-- The encoded length of a frame. -/
@[irreducible] noncomputable def frameLen (fr : TFrame) : ℕ := (encTFrame fr).length

/-- The encoded length of an answer. -/
@[irreducible] noncomputable def ansLen (out : TransOut) : ℕ := (QTMTInst.encOut out).length

/-- The watchdog on frames: the encoded length is at most `cap`. -/
noncomputable def okFr (cap : ℕ) (fr : TFrame) : Bool := decide (frameLen fr ≤ cap)

/-- The watchdog on answers. -/
noncomputable def okAns (cap : ℕ) (out : TransOut) : Bool := decide (ansLen out ≤ cap)

/-- **Algorithm `tensor:algorithm`** run from the call `f`, with fuel and watchdog bound `cap`. -/
noncomputable def solve (cap fuel : ℕ) (f : CallSt) : TransOut :=
  run (fun _ => startF S) (fun _ => resumeF S) okFr okAns none cap fuel (f, none)

end GroupIso.ThreeTensor.TTI
