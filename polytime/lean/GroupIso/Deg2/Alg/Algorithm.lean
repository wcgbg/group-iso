import GroupIso.Deg2.Alg.Steps
import GroupIso.Deg2.Alg.Engine
import GroupIso.Algo.FpLinAlg.Defs

/-!
# The recursive transporter `rewrite:common-algorithm`. The algorithm is the machine of `Deg2/Alg/Engine.lean` with the local steps
`startF` (a new call) and `resumeF` (a continuation receiving an answer), assembled from the steps
of `Deg2/Alg/Steps.lean`, which are parameters here (`Algs`):

* B1 (`rewrite:common-algorithm`): if `Q = N/P = 0` (`zeroQ`, by linear algebra), return `H` itself;
* R1: the flag; if `ℓ ≥ 2`, the split with one coset (tag `0`);
* otherwise R2 (`prep`) and then, if `b ≤ b_0`, the local step (R4), which completes the answer or
  leaves one fibre (tag `2`: the fibre answer is multiplied by the witness); if `b > b_0`, R3 (tag
  `1`).

A split is run coset by coset (`rewrite:step-split`): the continuation `(tag, j, phase, acc)` waits
for the quotient answer of the coset `j` (`phase = none`), then for its fibre answer
(`phase = some a_j`). The nonempty coset answers are combined as they arrive (`addPiece`): the
first witness `w₀` is kept, and the stabilizer generators and the quotients `w₀⁻¹ w` are reduced to
a succinct generating set (`sims71_succinctGens`, `prelim:permutation-model`), which is the identity
`transport:union` (`prelim:transporter-unions`) in incremental form. The base case B2 (`d = 0`) is not a
separate branch: it is an instance of the local step.

The plan of a split is recomputed from the call when a continuation resumes (`planOf`); the
steps are deterministic, so this is the plan of the split.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- The steps of the algorithm (`Deg2/Alg/Steps.lean`), the succinct generating set of
`sims71_succinctGens` on tuples `(m, gens)`, and the threshold `b_0`. -/
structure Algs where
  flag : CallSt → Option Plan × CallSt
  q1 : QAlg
  f1 : FAlg
  prep : CallSt → CallSt
  split : CallSt → Plan
  q3 : QAlg
  f3 : FAlg
  loc : CallSt → Option (List ℕ × CallSt) × TransOut
  sg : ℕ × List (List ℕ) → List ℕ
  b0 : ℕ

/-! Field accesses of the current instance, certified once (`Deg2/Alg/PolyTime.lean`). -/

/-- The prime of a call. -/
def cpOf (f : CallSt) : ℕ := f.1.field.p

/-- The permutation degree of a call. -/
def cmOf (f : CallSt) : ℕ := f.1.m

/-- The generators of the group of a call. -/
def cgensOf (f : CallSt) : List (List ℕ) := f.1.gens

/-- The spanning vectors of `N`. -/
def cNOf (f : CallSt) : List FVec := f.1.N

/-- The spanning vectors of `P`. -/
def cPOf (f : CallSt) : List FVec := f.1.P

/-- The source point. -/
def cxOf (f : CallSt) : FVec := f.1.x

/-- Base case B1: `Q = 0`, i.e. every listed vector of `N` lies in the span of `P`. -/
def zeroQ (f : CallSt) : Bool :=
  (cNOf f).all fun v => FpLA.memSpan (cpOf f) (cxOf f).length (cPOf f) v

/-- A succinct generating subset of `gs`. -/
def compress (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (gs : List (List ℕ)) : List (List ℕ) :=
  (sg (m, gs)).map fun i => gs.getD i []

/-- Add the coset answer `w ⟨gs⟩` to the combined answer `acc` (`transport:union`). -/
def addPiece (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (acc : TransOut) (w : List ℕ)
    (gs : List (List ℕ)) : TransOut :=
  acc.elim (some (w, compress sg m gs)) fun x =>
    some (x.1, compress sg m (x.2 ++ gs ++ [permMulL m (permInvL m x.1) w]))

variable (A : Algs)

/-- The plan of a split: R1 (tag `0`) or R3. -/
def planOf (tag : ℕ) (f : CallSt) : Plan :=
  if tag = 0 then (A.flag f).1.getD ([], f, f) else A.split f

/-- The quotient-call algorithm of a split. -/
def qA (tag : ℕ) : QAlg := if tag = 0 then A.q1 else A.q3

/-- The fibre-call algorithm of a split. -/
def fA (tag : ℕ) : FAlg := if tag = 0 then A.f1 else A.f3

/-- The quotient call of the coset `j`. -/
def qOf (tag : ℕ) (f : CallSt) (j : ℕ) : CallSt := qA A tag (f, planOf A tag f, j)

/-- The fibre call of the coset `j`, after the quotient answer `ans`. -/
def fOf (tag : ℕ) (f : CallSt) (j : ℕ) (ans : List ℕ × List (List ℕ)) : CallSt :=
  fA A tag (f, planOf A tag f, j, ans)

/-- Call the quotient call of the coset `j`, to be continued with the combined answer `acc`. -/
def callQ (tag : ℕ) (f : CallSt) (j : ℕ) (acc : TransOut) : Res Frame TransOut :=
  (some ((qOf A tag f j, none), (f, some (tag, j, none, acc))), none)

/-- After the coset `j`: the next coset, or the combined answer. -/
def nextC (tag : ℕ) (f : CallSt) (j : ℕ) (acc : TransOut) : Res Frame TransOut :=
  if j + 1 < (planOf A tag f).1.length then callQ A tag f (j + 1) acc else (none, acc)

/-- Begin a split. -/
def beginSplit (tag : ℕ) (f : CallSt) : Res Frame TransOut :=
  if (planOf A tag f).1.isEmpty then (none, none) else callQ A tag f 0 none

/-- The local step R4 on the prepared call `f'`: return its answer, or call its fibre. -/
def localStep (f' : CallSt) : Res Frame TransOut :=
  (A.loc f').1.elim (none, (A.loc f').2) fun wφ => (some ((wφ.2, none), (f', some (2, 0, none, none))), none)

/-- The work of a new call after R1 with `ℓ = 1`: R2, then R4 or R3. -/
def afterFlag (f1 : CallSt) : Res Frame TransOut :=
  if bnum (A.prep f1) ≤ A.b0 then localStep A (A.prep f1) else beginSplit A 1 (A.prep f1)

/-- **A new call** (`rewrite:common-algorithm`): B1, then R1 and the rest. -/
def startCall (f : CallSt) : Res Frame TransOut :=
  if zeroQ f then (none, some (idL (cmOf f), cgensOf f))
  else (A.flag f).1.elim (afterFlag A (A.flag f).2) fun _ => beginSplit A 0 f

/-- The witness of the fibre of a local step. -/
def locW (f : CallSt) : List ℕ := (A.loc f).1.elim [] fun wφ => wφ.1

/-- The combined answer after the fibre answer `a` of the coset `j`, whose quotient witness is
`aj`. -/
def accAfter (tag : ℕ) (f : CallSt) (j : ℕ) (aj : List ℕ) (acc a : TransOut) : TransOut :=
  a.elim acc fun ans => addPiece A.sg (cmOf f) acc
    (permMulL (cmOf f) (permMulL (cmOf f) ((planOf A tag f).1.getD j []) aj) ans.1) ans.2

/-- After the quotient answer `ans = (a_j, gs)` of the coset `j`: call its fibre. -/
def fibStep (tag : ℕ) (f : CallSt) (j : ℕ) (acc : TransOut) (ans : List ℕ × List (List ℕ)) :
    Res Frame TransOut :=
  (some ((fOf A tag f j ans, none), (f, some (tag, j, some ans.1, acc))), none)

/-- The quotient answer `a` of the coset `j` arrives: skip the coset if it is empty. -/
def quotRet (tag : ℕ) (f : CallSt) (j : ℕ) (acc a : TransOut) : Res Frame TransOut :=
  a.elim (nextC A tag f j acc) (fibStep A tag f j acc)

/-- The fibre answer `a` of the coset `j` arrives: combine and go to the next coset. -/
def fibRet (tag : ℕ) (f : CallSt) (j : ℕ) (acc : TransOut) (aj : List ℕ) (a : TransOut) :
    Res Frame TransOut :=
  nextC A tag f j (accAfter A tag f j aj acc a)

/-- **A continuation** `(tag, j, phase, acc)` of the call `f` receiving the answer `a`. -/
def resumeK (f : CallSt) (k : ℕ × ℕ × Option (List ℕ) × TransOut) (a : TransOut) :
    Res Frame TransOut :=
  if k.1 = 2 then (none, mulOut (cmOf f) (locW A f) a)
  else k.2.2.1.elim (quotRet A k.1 f k.2.1 k.2.2.2 a) fun aj => fibRet A k.1 f k.2.1 k.2.2.2 aj a

/-- The local step on a new frame. -/
def startF (fr : Frame) : Res Frame TransOut := fr.2.elim (startCall A fr.1) fun _ => (none, none)

/-- The local step on a continuation frame. -/
def resumeF (fr : Frame) (a : TransOut) : Res Frame TransOut :=
  fr.2.elim (none, none) fun k => resumeK A fr.1 k a

/-- The encoded length of a frame. -/
@[irreducible] noncomputable def frameLen (fr : Frame) : ℕ := (encFrame fr).length

/-- The encoded length of an answer. -/
@[irreducible] noncomputable def ansLen (out : TransOut) : ℕ := (QTMTInst.encOut out).length

/-- The watchdog on frames: the encoded length is at most `cap`. -/
noncomputable def okFr (cap : ℕ) (fr : Frame) : Bool := decide (frameLen fr ≤ cap)

/-- The watchdog on answers. -/
noncomputable def okAns (cap : ℕ) (out : TransOut) : Bool := decide (ansLen out ≤ cap)

/-- **Algorithm `rewrite:common-algorithm`** on the root call `f`, with fuel and watchdog bound
`cap`. -/
noncomputable def solve (cap fuel : ℕ) (f : CallSt) : TransOut :=
  run (fun _ => startF A) (fun _ => resumeF A) okFr okAns none cap fuel (f, none)

end GroupIso.Deg2.Alg
