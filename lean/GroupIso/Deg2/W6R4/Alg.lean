import GroupIso.Deg2.R4b.W5RecogDefs
import GroupIso.Deg2.W4Bridge.NatAlg
import GroupIso.MatrixGroup.LC.CoordsAlg
import GroupIso.MatrixGroup.W5MG.FormAlg
import GroupIso.Algo.FqLinAlg.Defs

/-!
# Step L2: the recognition algorithm

`quadratic:step-classical` (Step L2 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`), with the natural coordinates of `thm:large-component`(4)
(`thm:large-component`, `matrix:local-structural-input-its-construction`) and `def:explicit-classical-central-product`.
Not a numbered environment.

The algorithm of `GroupIso.W5R4.core_recognition`, on the data `x = W4Bridge.nmData memb (φ, gens)`
of a call `φ` (the factor matrices of the generators of `H`):

1. **Natural modules** (`W4Bridge.natBlocks`): every active factor `U_i` is split into simple
   `H`-submodules `X_k` (`GroupIsoSec.ModAlg.decomp`, by spinning vectors, `p^{d_i} ≤ budget`),
   with the matrices `N_k(g)` of the generators on them (`gmk`).
2. **The factors** (`same`, `repOf`, `reps`, `jOf`): two summands `X_k`, `X_{k'}` belong to the
   same classical factor exactly when the group generated on `X_k ⊕ X_{k'}` has the order of the
   group generated on `X_k` (orders of permutation groups on the vectors, `Cited.sims71_order`).
   The first summand of each class is its representative.
3. **Natural coordinates, type and form** (`facOf`): on the representative of the factor `j`, the
   natural coordinates of `thm:large-component`(4) (`W3Coords.natCoords`: the field from the
   commutant, a basis, the natural matrices of the generators) and the type and form
   (`W5MG.formAlg`, the algorithm of `LC.classical_form`). The factor generators are the natural
   matrices of the generators of `H`; `C = 1`.
4. **Labels** (`isNat`, `labB`, `labBlks`): a summand of the factor `j` is natural (label
   `(j, false)`) if it is isomorphic to the representative (a nonzero solution of the intertwiner
   equations, `MatrixGroup.Alg.interBasis`), and dual (label `(j, true)`) otherwise. The first
   summand with a label is its argument space; its coordinate matrix (`lcoordOf`) is a nonzero
   solution of the intertwiner equations with the natural matrices `g` (natural) or with
   `g^{-t}`, written `gᵀ E = E N(g)⁻¹` (dual), expanded over `F_p` (`FqLA.expandMat`).
5. **Pieces** (`yOf`, `pieceVecs`, `EinvOf`): every summand is identified with the argument space
   of its label by a nonzero intertwiner; the images of the basis of the argument space are the
   basis of the piece, so that every generator acts on it by the matrix of the argument space.
   `E_i⁻¹` has the bases of the pieces of `U_i` as columns.
6. **Generator matrices** (`RgOf`, `XsOf`): for the generator `k` of the factor `j`, the matrix
   `N(g_k)` on the argument spaces of the labels of `j` (identity on the others), and the
   block-diagonal matrix on the factor modules acting as `g_k` on the pieces of `j` and trivially on
   the other pieces.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.W4Bridge GroupIso.W5R4 Turing.MultiTapeTM

/-! ### The natural modules -/

/-- The number of natural modules. -/
def nbk (x : NmIn) : ℕ := (natBlocks x).length

/-- The natural module `k`: its factor module and its basis. -/
def blk (x : NmIn) (k : ℕ) : ℕ × List FVec := (natBlocks x).getD k (0, [])

/-- The dimension of the natural module `k`. -/
def ndk (x : NmIn) (k : ℕ) : ℕ := (blk x k).2.length

/-- The dimension of the factor module `i`. -/
def dmod (x : NmIn) (i : ℕ) : ℕ := x.2.1.getD i 0

/-- The number of generators. -/
def ngen (x : NmIn) : ℕ := x.2.2.2.2.length

/-- The matrices of the generators on the natural module `k`. -/
def gmk (x : NmIn) (k : ℕ) : List FMat :=
  x.2.2.2.2.map fun r => matOn x.1 (dmod x (blk x k).1) (blk x k).2 (r.getD (blk x k).1 [])

/-! ### The factors -/

/-- The entry `(i, j)` of the block-diagonal matrix of an `n × n` matrix `A` and an `m × m`
matrix `B`. -/
def bdEnt (n : ℕ) (A B : FMat) (i j : ℕ) : FElt :=
  if i < n then (if j < n then ent A i j else []) else (if j < n then [] else ent B (i - n) (j - n))

/-- The block-diagonal matrix of an `n × n` matrix `A` and an `m × m` matrix `B`. -/
def bdPair (n m : ℕ) (A B : FMat) : FMat :=
  (List.range (n + m)).map fun i => (List.range (n + m)).map fun j => bdEnt n A B i j

/-- The matrices of the generators on `X_k ⊕ X_{k'}`. -/
def pairMats (x : NmIn) (k k' : ℕ) : List FMat :=
  (List.range (ngen x)).map fun g => bdPair (ndk x k) (ndk x k') ((gmk x k).getD g []) ((gmk x k').getD g [])

variable (ordA : PermGrp → ℕ)

/-- **The same-factor test**: the group generated on `X_k ⊕ X_{k'}` has the order of the group
generated on `X_k`. -/
def same (x : NmIn) (k k' : ℕ) : Bool :=
  !(decide (ordA (permOf x.1 (ndk x k + ndk x k') x.2.2.1 (pairMats x k k')) <
      ordA (permOf x.1 (ndk x k) x.2.2.1 (gmk x k))) ||
    decide (ordA (permOf x.1 (ndk x k) x.2.2.1 (gmk x k)) <
      ordA (permOf x.1 (ndk x k + ndk x k') x.2.2.1 (pairMats x k k'))))

/-- The representative of the class of `k`: the first `k' < k` in the same class, or `k`. -/
def repOf (x : NmIn) (k : ℕ) : ℕ := ((List.range k).filter fun k' => same ordA x k' k).headD k

/-- The representatives, in order: one per classical factor. -/
def reps (x : NmIn) : List ℕ := (List.range (nbk x)).filter fun k => repOf ordA x k == k

/-- The number of classical factors. -/
def nfac (x : NmIn) : ℕ := (reps ordA x).length

/-- The factor of the natural module `k`: the position of its representative. -/
def jOf (x : NmIn) (k : ℕ) : ℕ :=
  ((List.range (nfac ordA x)).filter fun j => (reps ordA x).getD j 0 == repOf ordA x k).headD 0

/-- The representative of the factor `j`. -/
def repJ (x : NmIn) (j : ℕ) : ℕ := (reps ordA x).getD j 0

/-- The natural coordinates on the representative of the factor `j`. -/
abbrev ncOf (x : NmIn) (j : ℕ) : List ℕ × ℕ × FMat × List FMat :=
  natCoords x.1 (ndk x (repJ ordA x j)) x.2.2.1 (gmk x (repJ ordA x j))

/-- A classical factor from its tuple form. -/
def cfMk (t : ClassicalFactor.Tuple) : ClassicalFactor :=
  ⟨⟨t.1.1, t.1.2⟩, t.2.1, ClassicalType.equivBool.symm t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- **The classical factor `j`**: the field, the natural dimension, the type and form
(`W5MG.formAlg`) and the natural matrices of the generators. -/
def facOf (x : NmIn) (j : ℕ) : ClassicalFactor :=
  cfMk ((x.1, (ncOf ordA x j).1), (ncOf ordA x j).2.1,
    (W5MG.formAlg (x.1, some (ncOf ordA x j))).1, (W5MG.formAlg (x.1, some (ncOf ordA x j))).2,
    (ncOf ordA x j).2.2.2)

/-- **The explicit central product** of the classical factors, with `C = 1`. -/
def cpOf (x : NmIn) : CentralProductPres := ⟨(List.range (nfac ordA x)).map (facOf ordA x), []⟩

/-! ### Labels -/

/-- The intertwiner equations `N_k(g) Y = Y N_{k'}(g)`. -/
def homPairs (x : NmIn) (k k' : ℕ) : List (FMat × FMat) :=
  (List.range (ngen x)).map fun g => ((gmk x k).getD g [], (gmk x k').getD g [])

/-- A basis of the intertwiners `X_{k'} → X_k`. -/
def homB (x : NmIn) (k k' : ℕ) : List FVec :=
  interBasis x.1 (ndk x k) (ndk x k') (homPairs x k k')

/-- The natural module `k` is isomorphic to the representative of its factor. -/
def isNat (x : NmIn) (k : ℕ) : Bool := 0 < (homB x k (repOf ordA x k)).length

/-- The label `(j, δ)` of the natural module `k`. -/
def labB (x : NmIn) (k : ℕ) : ℕ × Bool := (jOf ordA x k, !isNat ordA x k)

/-- Equality of labels. -/
def eqLab (a b : ℕ × Bool) : Bool := a.1 == b.1 && a.2 == b.2

/-- The first natural module with the label of `k` (the argument space of the label). -/
def lbk (x : NmIn) (k : ℕ) : ℕ :=
  ((List.range (nbk x)).filter fun k' => eqLab (labB ordA x k') (labB ordA x k)).headD k

/-- The argument spaces: the first natural module with each label. -/
def labBlks (x : NmIn) : List ℕ := (List.range (nbk x)).filter fun k => lbk ordA x k == k

/-- The position of the label of `k` among the labels. -/
def labIdx (x : NmIn) (k : ℕ) : ℕ :=
  ((List.range (labBlks ordA x).length).filter fun a =>
    (labBlks ordA x).getD a 0 == lbk ordA x k).headD 0

/-- The transpose of an `a × a` matrix. -/
def transposeK (a : ℕ) (A : FMat) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j => ent A j i

/-- The field of the factor `j`. -/
def fldOf (x : NmIn) (j : ℕ) : FieldPres := ⟨x.1, (ncOf ordA x j).1⟩

/-- The natural dimension of the factor `j`. -/
def adim (x : NmIn) (j : ℕ) : ℕ := (ncOf ordA x j).2.1

/-- The `F_p`-dimension of the natural module of the factor `j`. -/
def fdimOf (x : NmIn) (j : ℕ) : ℕ := (ncOf ordA x j).2.1 * ((ncOf ordA x j).1.length - 1)

/-- The natural matrix of the generator `g` in the factor `j`. -/
def natG (x : NmIn) (j g : ℕ) : FMat := (ncOf ordA x j).2.2.2.getD g []

/-- The `F_p`-expansion of the natural matrix of the generator `g` in the factor `j` (`δ = false`)
or of its transpose (`δ = true`). -/
def tgtMat (x : NmIn) (j : ℕ) (δ : Bool) (g : ℕ) : FMat :=
  FqLA.expandMat (fldOf ordA x j) (adim ordA x j) (adim ordA x j)
    (if δ then transposeK (adim ordA x j) (natG ordA x j g) else natG ordA x j g)

/-- The matrix of the generator `g` on `X_k` (`δ = false`) or its inverse (`δ = true`). -/
def srcMat (x : NmIn) (k : ℕ) (δ : Bool) (g : ℕ) : FMat :=
  if δ then matInvP x.1 (ndk x k) ((gmk x k).getD g []) else (gmk x k).getD g []

/-- The coordinate equations of the argument space `k`: `E N_k(g) = g E` (natural), or
`gᵀ E = E N_k(g)⁻¹` (dual), with the natural matrices `g` expanded over `F_p`. -/
def coordSys (x : NmIn) (k : ℕ) : List (FMat × FMat) :=
  (List.range (ngen x)).map fun g =>
    (tgtMat ordA x (labB ordA x k).1 (labB ordA x k).2 g, srcMat x k (labB ordA x k).2 g)

/-- The commutant basis of the matrices of the generators on `X_k` (as in `W3Coords.natCoords`). -/
def commBk (x : NmIn) (k : ℕ) : List FVec :=
  interBasis x.1 (ndk x k) (ndk x k) ((gmk x k).map fun X => (X, X))

/-- The natural coordinates of `X_k` as an `F_p`-matrix in the power basis (the coordinate map of
`W3Coords.natCoords`, as computed in `W4Cogen.fieldOf`). -/
def natE (x : NmIn) (k : ℕ) : FMat :=
  colsMatR (ndk x k) (unitCoords x.1 (ndk x k)
    (kBasis x.1 (ndk x k) (commBk x k).length (primElt x.1 (ndk x k) x.2.2.1 (commBk x k))).2)

/-- The dual coordinates: a nonzero solution of the dual coordinate equations. -/
def dualE (x : NmIn) (k : ℕ) : FMat :=
  vecToMatR (fdimOf ordA x (labB ordA x k).1) (ndk x k)
    ((interBasis x.1 (fdimOf ordA x (labB ordA x k).1) (ndk x k) (coordSys ordA x k)).headD [])

/-- **The coordinate matrix of the argument space `k`**: the natural coordinates of `X_k` for a
natural label (then `X_k` is the representative of its factor), a nonzero solution of the dual
coordinate equations for a dual label. -/
def lcoordOf (x : NmIn) (k : ℕ) : FMat :=
  if (labB ordA x k).2 then dualE ordA x k else natE x k

/-! ### Pieces -/

/-- The intertwiner from the argument space of the label of `k` onto `X_k`. -/
def yOf (x : NmIn) (k : ℕ) : FMat :=
  vecToMatR (ndk x k) (ndk x (lbk ordA x k)) ((homB x k (lbk ordA x k)).headD [])

/-- The basis of the piece `k` in its factor module: the images of the basis of the argument space
of its label. -/
def pieceVecs (x : NmIn) (k : ℕ) : List FVec :=
  (List.range (ndk x (lbk ordA x k))).map fun m =>
    mulVecF x.1 (dmod x (blk x k).1) (colsMatR (dmod x (blk x k).1) (blk x k).2)
      (colOfR (ndk x k) (yOf ordA x k) m)

/-- The natural modules of the factor module `i`, in order. -/
def modBlks (x : NmIn) (i : ℕ) : List ℕ := (List.range (nbk x)).filter fun k => (blk x k).1 == i

/-- `E_i⁻¹`: the bases of the pieces of `U_i` as columns. -/
def EinvOf (x : NmIn) (i : ℕ) : FMat :=
  colsMatR (dmod x i) ((modBlks x i).flatMap (pieceVecs ordA x))

/-- `E_i`. -/
def EOf (x : NmIn) (i : ℕ) : FMat := matInvP x.1 (dmod x i) (EinvOf ordA x i)

/-! ### Generators -/

/-- The factor generators, as pairs (factor, generator of `H`), in factor order. -/
def gensIdx (x : NmIn) : List (ℕ × ℕ) :=
  (List.range (nfac ordA x)).flatMap fun j => (List.range (ngen x)).map fun g => (j, g)

/-- The matrix of the factor generator `(j, g)` on the argument space `k`. -/
def rgMat (x : NmIn) (jg : ℕ × ℕ) (k : ℕ) : FMat :=
  if (labB ordA x k).1 == jg.1 then (gmk x k).getD jg.2 [] else idMatP x.1 (ndk x k)

/-- The matrices of the factor generators on the argument spaces. -/
def RgOf (x : NmIn) : List (List FMat) :=
  (gensIdx ordA x).map fun jg => (labBlks ordA x).map (rgMat ordA x jg)

/-- The sizes of the pieces of the factor module `i`. -/
def pszs (x : NmIn) (i : ℕ) : List ℕ := (modBlks x i).map fun k => ndk x (lbk ordA x k)

/-- The matrices of the factor generator `(j, g)` on the pieces of `U_i`. -/
def pmats (x : NmIn) (i : ℕ) (jg : ℕ × ℕ) : List FMat :=
  (modBlks x i).map fun k => rgMat ordA x jg (lbk ordA x k)

/-- Their inverses. -/
def pinvs (x : NmIn) (i : ℕ) (jg : ℕ × ℕ) : List FMat :=
  (modBlks x i).map fun k => matInvP x.1 (ndk x (lbk ordA x k)) (rgMat ordA x jg (lbk ordA x k))

/-- The block-diagonal matrix of the factor generator `(j, g)` on the pieces of `U_i`. -/
def bdBlk (x : NmIn) (i : ℕ) (jg : ℕ × ℕ) : FMat :=
  tensorMatP x.1 (dmod x i) (pszs ordA x i) (pmats ordA x i jg) (pinvs ordA x i jg)
    (sumShapeT (modBlks x i).length)

/-- The matrix of the factor generator `(j, g)` on the factor module `i`. -/
def modMat (x : NmIn) (i : ℕ) (jg : ℕ × ℕ) : FMat :=
  if x.2.2.2.1.getD i 0 == 0 then
    matMulP x.1 (dmod x i) (matMulP x.1 (dmod x i) (EinvOf ordA x i) (bdBlk ordA x i jg)) (EOf ordA x i)
  else idMatP x.1 (dmod x i)

/-- The block-diagonal matrix of the factor generator `(j, g)` on the factor modules. -/
def xsMat (x : NmIn) (jg : ℕ × ℕ) : FMat :=
  tensorMatP x.1 (dimSum x.2.1) x.2.1 ((List.range x.2.1.length).map fun i => modMat ordA x i jg)
    ((List.range x.2.1.length).map fun i => matInvP x.1 (dmod x i) (modMat ordA x i jg))
    (sumShapeT x.2.1.length)

/-! ### The output -/

/-- **The output of the recognition** on the data `x`. -/
def recOf (x : NmIn) : RecOut where
  cp := cpOf ordA x
  labs := (labBlks ordA x).map (labB ordA x)
  ldims := (labBlks ordA x).map (ndk x)
  lcoords := (labBlks ordA x).map (lcoordOf ordA x)
  bl := (List.range x.2.1.length).map fun i => (modBlks x i).map (labIdx ordA x)
  E := (List.range x.2.1.length).map (EOf ordA x)
  Einv := (List.range x.2.1.length).map (EinvOf ordA x)
  Rg := RgOf ordA x
  Xs := (gensIdx ordA x).map (xsMat ordA x)

variable (memb : PermGrp × List ℕ → Option SLP)

/-- **The recognition algorithm** of `GroupIso.W5R4.core_recognition`. -/
def rcg (φ : CallSt) : RecOut := recOf ordA (nmData memb (φ, φ.1.gens))

end GroupIso.W6R4
