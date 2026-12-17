import GroupIso.Deg2.Ctrl.EvalBasis
import GroupIso.Deg2.Alg.Main
import GroupIso.Deg2.R2.ConvMain
import GroupIso.Deg2.R1.PT2
import GroupIso.Deg2.Alg3.LblPT
import GroupIso.Algo.FpLinAlg.PolyTime
import GroupIso.MatrixGroup.Alg.PolyTime

/-!
# The root call of `transport:tree-general` on the evaluation problem: the algorithm

`transport:tree-general` (proof of `transport:tree-general`), `deg2:quotient-affine-data` (the root of
`rewrite:common-algorithm`) and `transport:degree-two-evaluation` ("The argument modules enter with their specified
decompositions"). From an instance `I` of `quadratic:evaluation-problem`:

* `adE I`: for each catalogue module `R_t`, the basis `catBasis` obtained by concatenating bases of
  its summands `R_{t,α}` (`FpLA.spanBasis`), as the columns of a matrix `B_t`, with its inverse;
  the identity for the other modules;
* the call `R1.bcCall (Alg.rootCall r κ I.base) (adE I)`: the root call of the instance written in
  these bases, so that the summands of the catalogue modules are coordinate blocks;
* `rootE r κ I`: that call with the bookkeeping of `transport:tree-general`: the original modules
  active, every catalogue module and semilinear line that occurs in the tensor module auxiliary
  (kind `1`) with its summands as blocks (a line is one block), selected in every position where
  it occurs; its own parent; positions `0, 1, …` in each summand; `b` computed; the dimension
  `d = Σ dim` of all argument spaces.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Convert GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM

/-- The encoding of an evaluation instance contains that of its base instance. -/
theorem encLen_base_le (I : EvalQTMTInst) :
    (QTMTInst.enc I.base).length ≤ (EvalQTMTInst.enc I).length := by
  simp only [EvalQTMTInst.enc, encOfEquiv_apply, EvalQTMTInst.equivTuple, Equiv.coe_fn_mk,
    length_encPair]
  omega

/-- The bases of the summands of a catalogue module, from their spanning lists. -/
def sumBases (p n : ℕ) (L : List (List FVec)) : List (List FVec) := L.map (FpLA.spanBasis p n)

/-- **The root parameters of an evaluation instance** (`transport:tree-general`, `transport:structural-guarantees-recursive-data`): `r`
positions, the prime and permutation degree of the instance, the dimension `d = Σ dim` of all its
argument spaces (the original modules, the catalogue modules and the semilinear lines: "the total
representation dimension … [is] `O(d)`. The root choice of `C_*` absorbs this enlarged budget",
`transport:tree-general`), the input length, the budget `budget^{rκ}` of the calls and the constants `κ`,
`c_stab`, `C_*`, and the kind of run (`weak`: `false` for alternating-dominant catalogues,
`true` under the weaker separation hypothesis of `evaluation:weaker-exclusion`). -/
noncomputable def evalPar (r kap cstab Cstar : ℕ) (I : EvalQTMTInst) (weak : Bool := false) :
    RootPar :=
  ⟨r, I.base.field.p, I.base.m, I.base.dims.sum, (EvalQTMTInst.enc I).length,
    I.base.budget ^ (r * kap), kap, cstab, Cstar, weak⟩

/-- The concatenated bases of the summands of a catalogue module. -/
def catBasis (p n : ℕ) (L : List (List FVec)) : List FVec := (sumBases p n L).flatten

/-- The basis data of the module `i`: the matrix of `catBasis` and its inverse for a catalogue
module, the identity otherwise. -/
def adCat (p : ℕ) (dims : List ℕ) (s nR : ℕ) (summands : List (List (List FVec))) (i : ℕ) :
    FMat × FMat × List ℕ :=
  if s ≤ i ∧ i < s + nR then
    (colsMatR (dims.getD i 0) (catBasis p (dims.getD i 0) (summands.getD (i - s) [])),
      FpA.matInvP p (dims.getD i 0)
        (colsMatR (dims.getD i 0) (catBasis p (dims.getD i 0) (summands.getD (i - s) []))),
      List.replicate (dims.getD i 0) 0)
  else (FpA.idMatP p (dims.getD i 0), FpA.idMatP p (dims.getD i 0),
    List.replicate (dims.getD i 0) 0)

/-- The basis data of all modules. -/
def adE (I : EvalQTMTInst) : List (FMat × FMat × List ℕ) :=
  (List.range I.base.dims.length).map (adCat I.base.field.p I.base.dims I.s I.cat.nR I.cat.summands)

/-- The kind of the module `i` at the root: auxiliary (`1`) for a catalogue module or semilinear
line that occurs in the tensor module, active (`0`) otherwise. -/
def kindE (f0 : CallSt) (s i : ℕ) : ℕ := if s ≤ i ∧ usedB f0 i = true then 1 else 0

/-- The blocks of the module `i` at the root: the dimensions of the summands of an auxiliary
catalogue module, one block for an auxiliary semilinear line. -/
def blocksE (p : ℕ) (dims : List ℕ) (s nR : ℕ) (summands : List (List (List FVec))) (f0 : CallSt)
    (i : ℕ) : List ℕ :=
  if kindE f0 s i = 1 then
    (if i < s + nR then (sumBases p (dims.getD i 0) (summands.getD (i - s) [])).map List.length
      else [dims.getD i 0])
  else []

/-- The bookkeeping of the root, with `b` still to be computed. -/
def bookE (r kap : ℕ) (I : EvalQTMTInst) : Book :=
  ((List.range I.base.dims.length).map (kindE (rootCall r kap I.base) I.s),
    (List.range I.base.dims.length).map
      (blocksE I.base.field.p I.base.dims I.s I.cat.nR I.cat.summands (rootCall r kap I.base)),
    List.range I.base.dims.length, I.base.shape.map fun c => List.range c.length, 0,
    I.base.dims.sum)

/-- The instance of the root: the root call of the instance in the bases `adE`. -/
def instE (r kap : ℕ) (I : EvalQTMTInst) : QTMTInst := (bcCall (rootCall r kap I.base) (adE I)).1

/-- **The root call of `transport:tree-general` on the evaluation problem.** -/
def rootE (r kap : ℕ) (I : EvalQTMTInst) : CallSt :=
  (instE r kap I, ((bookE r kap I).1, (bookE r kap I).2.1, (bookE r kap I).2.2.1,
    (bookE r kap I).2.2.2.1, bnumC r (instE r kap I, bookE r kap I), I.base.dims.sum))

end GroupIso.Deg2.W4Eval
