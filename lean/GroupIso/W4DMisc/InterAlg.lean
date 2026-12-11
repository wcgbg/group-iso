import GroupIso.Deg2.IntersectDefs
import GroupIso.Deg2.R4b.PairAct
import GroupIso.Algo.FqLinAlg.PolyTime
import GroupIso.Algo.FqLinAlg.Spec
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The reduction of `transport:intersection` to `thm:deg2`: the algorithm

`transport:intersection` (proof of `transport:intersection`). For matrices over `F_q`, `q = p^f`, the
underlying prime-field spaces are used (`transport:intersection`): an `n × n` matrix over `F_q` acts on
`W = F_p^a`, `a = n f`, through its expansion (`FqLA.expandMat`). The instance of
`def:QTMT-deg2` (`qInst`) has

* `H = G₁ × G₂`, as the permutation group of the block-diagonal matrices `diag(g₁, g₂)` on the
  vectors of `W ⊕ W` (`prelim:matrix-to-permutation`; degree `p^{2a} = q^{2n}`, within the budget), with
  generators `(s, 1)` and `(1, t)` (`transport:intersection`);
* the modules `W₁ = W` (action of `g₁`) and `W₂ = W` (action of `g₂`), and
  `Z = W₁ ⊗ W₂^* = Hom_{F_p}(W₂, W₁)`, on which `(g₁, g₂)` acts by `X ↦ g₁ X g₂⁻¹`;
* `N = Z`, `P = 0`, `c = 0`, `x = I`, `y = u⁻¹ v` (computed over `F_p`).

Taking `N = Z` instead of `Hom_{F_q}(W₂, W₁)` (`transport:intersection`) changes nothing: `P = 0`, so
the transporter is `{h : L_h x = y}` in either case.

The answer of `thm:deg2` is read back (`outConv`): the matrix of a permutation of the vectors is
read on the unit vectors (`colsP`), its first block is collapsed to a matrix over `F_q` (`readQ`),
and the witness is `w = u a₁`, computed column by column (`wCols`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM ComputableInPolyTime

variable (I : IntersectInst)

/-- The dimension `a = n f` of `W` over `F_p`. -/
abbrev iA : ℕ := I.n * I.field.deg

/-- The expansion of a matrix over `F_q` to `F_p`. -/
def eMat (A : FMat) : FMat := FqLA.expandMat I.field I.n I.n A

/-- The block-diagonal matrix `diag(A, B)` of two `a × a` matrices. -/
def bdL (a : ℕ) (A B : FMat) : FMat :=
  (List.range (a + a)).map fun i => (List.range (a + a)).map fun j =>
    if i < a then (if j < a then ent A i j else []) else (if j < a then [] else ent B (i - a) (j - a))

/-- The generators of `H = G₁ × G₂` acting on the vectors of `W ⊕ W`. -/
def gensJ : List (List ℕ) :=
  I.gens1.map (fun s => pairPermK I.field.p (iA I + iA I) I.budget 0
      (bdL (iA I) (eMat I s) (idMatP I.field.p (iA I)), [])) ++
    I.gens2.map (fun t => pairPermK I.field.p (iA I + iA I) I.budget 0
      (bdL (iA I) (idMatP I.field.p (iA I)) (eMat I t), []))

/-- The matrices of the generators on `W₁` and `W₂`. -/
def repsJ : List (List FMat) :=
  I.gens1.map (fun s => [eMat I s, idMatP I.field.p (iA I)]) ++
    I.gens2.map (fun t => [idMatP I.field.p (iA I), eMat I t])

/-- `Z = W₁ ⊗ W₂^*`. -/
def shapeJ : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]

/-- An `a × a` matrix over `F_p` as a vector of `Z`, row by row. -/
def vecL (p a : ℕ) (X : FMat) : FVec :=
  (List.range (a * a)).map fun k => [md p (elt X (k / a) (k % a))]

/-- The instance of `def:QTMT-deg2`. -/
abbrev qInst : QTMTInst where
  field := FieldPres.prime I.field.p
  m := (allVecs I.field.p (iA I + iA I) I.budget).length + 0
  gens := gensJ I
  dims := [iA I, iA I]
  reps := repsJ I
  shape := shapeJ
  P := []
  N := (List.range (iA I * iA I)).map (unitV (iA I * iA I))
  c := []
  x := vecL I.field.p (iA I) (idMatP I.field.p (iA I))
  y := vecL I.field.p (iA I) (matMulP I.field.p (iA I) (matInvP I.field.p (iA I) (eMat I I.u))
    (eMat I I.v))
  budget := I.budget

/-- The first `a` columns of the matrix of a permutation of the vectors of `W ⊕ W`, read on the
unit vectors. -/
def colsP (perm : List ℕ) : List FVec :=
  (List.range (iA I)).map fun j =>
    (allVecs I.field.p (iA I + iA I) I.budget).getD
      (perm.getD (@List.idxOf _ instBEqOfDecidableEq (unitV (iA I + iA I) j)
        (allVecs I.field.p (iA I + iA I) I.budget)) 0) []

/-- The matrix over `F_q` whose column `j` is read back from the expanded column `j f`. -/
def readQ (cs : List FVec) : FMat :=
  (List.range I.n).map fun i => (List.range I.n).map fun j =>
    (FqLA.collapse I.field I.n (cs.getD (j * I.field.deg) [])).getD i []

/-- The columns of `u a₁`, expanded. -/
def wCols (perm : List ℕ) : List FVec :=
  (colsP I perm).map fun c => matVecP I.field.p (iA I) (eMat I I.u) c

/-- Reading back the answer of `thm:deg2`. -/
def outConv (o : TransOut) : IntersectInst.Out :=
  o.map fun wg => (readQ I (wCols I wg.1), wg.2.map fun g => readQ I (colsP I g))

end GroupIso.W4DMisc
