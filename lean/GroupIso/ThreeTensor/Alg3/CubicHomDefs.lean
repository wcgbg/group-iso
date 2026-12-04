import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.ThreeTensor.Alg3.ComboP

/-!
# The detected equations: the list-level construction

`tensor:completing-equation-m`, with `cubic:head-detection` (`tensor:cubic-targets-semisimple-comparison`). For the comparison on
the semisimple head (`Alg3.HeadInst` `y`, `M = N/P`, dimension `D` of `Z`) and a target
`C = T/J` (`tgtOf y T`, dimension `D_T` of `T`), with `ng` generators `s_j`:

* `outerV`, `vecSubP`, `tmatVecP`, `fMV`, `fTV`: list arithmetic over `F_p`; a matrix
  `f : Z → T` is a vector of length `D_T D` (row-major, entry `(a, b)` at `a D + b`).
* `homRowsP`: the linear system on `f` whose solutions are the `Ĥ`-maps `M → C`
  (`cubic:head-detection`): `π · f(v) = 0` for the spanning vectors `v` of `P`, and
  `π · (f(L_{s_j} n) - L^T_{s_j} f(n)) = 0` for the spanning vectors `n` of `N`, where the `π`
  span the vectors orthogonal to `J` (`Alg2.annL`).
* `bPairsP`, `bOfP`: the generator equations `f(c_{s_j}) = (L_{s_j} - 1) b` modulo `J`
  (`tensor:completing-equation-m`), and a solution.
* `funcsP`: the functionals `v ↦ π · f(v) = (fᵀ π) · v`, whose common kernel on `N` is `N₂`
  (`tensor:completing-equation-m`); `n2P`: a basis of that kernel, by the coordinates in a basis of `N`.
* `tgtEqs y T`: one pairing instance per computed map `f`, with points `f(x) + b_f` and
  `f(y) + b_f` (`tensor:completing-equation-m`); `detAlg`: `N₂` and all these instances.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg3 (HeadInst)

/-! ### List arithmetic -/

/-- `u ⊗ v`, flattened row-major: entry `k` is `u_{k / m} v_{k % m}`. -/
def outerV (p n m : ℕ) (u v : FVec) : FVec :=
  (List.range (n * m)).map fun k => [md p (vel u (k / m) * vel v (k % m))]

/-- `u - v`. -/
def vecSubP (p D : ℕ) (u v : FVec) : FVec := vecAddP p D u (vecNegP p D v)

/-- `Aᵀ v`, for a `D × D` matrix `A`. -/
def tmatVecP (p D : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range D).map fun a => [dotP p D (colL D a A) v]

/-- Row `a` of a flattened matrix with `m` columns. -/
def rowF (m : ℕ) (f : FVec) (a : ℕ) : FVec := (List.range m).map fun b => f.getD (a * m + b) []

/-- Column `b` of a flattened `n × m` matrix. -/
def colF (n m : ℕ) (f : FVec) (b : ℕ) : FVec := (List.range n).map fun a => f.getD (a * m + b) []

/-- `f v`, for a flattened `n × m` matrix `f`. -/
def fMV (p n m : ℕ) (f v : FVec) : FVec :=
  (List.range n).map fun a => [dotP p m (rowF m f a) v]

/-- `fᵀ π`, for a flattened `n × m` matrix `f`. -/
def fTV (p n m : ℕ) (f π : FVec) : FVec :=
  (List.range m).map fun b => [dotP p n (colF n m f b) π]

/-! ### The linear systems -/

/-- The linear system of the `Ĥ`-maps `M → C` (rows of length `D_T D`), for the vectors `Pi`
orthogonal to `J`, the spanning vectors `Pl` of `P` and `Nl` of `N`, and the matrices `LZs` and
`LTs` of the generators on `Z` and on `T`. -/
def homRowsP (p D DT ng : ℕ) (Pi Pl Nl : List FVec) (LZs LTs : List FMat) : List FVec :=
  (Pi.flatMap fun π => Pl.map fun v => outerV p DT D π v) ++
    (Pi.flatMap fun π => (List.range ng).flatMap fun j => Nl.map fun n =>
      vecSubP p (DT * D) (outerV p DT D π (matVecP p D (LZs.getD j []) n))
        (outerV p DT D (tmatVecP p DT (LTs.getD j []) π) n))

/-- The generator equations for `b` (`tensor:completing-equation-m`): for each generator `s_j` and each
`π` orthogonal to `J`, the row `(L_{s_j} - 1)ᵀ π` and the right-hand side `π · f(c_{s_j})`. -/
def bPairsP (p D DT ng : ℕ) (Pi cs : List FVec) (LTs : List FMat) (f : FVec) :
    List (FVec × FElt) :=
  (List.range ng).flatMap fun j => Pi.map fun π =>
    (vecSubP p DT (tmatVecP p DT (LTs.getD j []) π) π, [dotP p DT π (fMV p DT D f (cs.getD j []))])

/-- A solution `b` of the generator equations (zero if there is none). -/
def bOfP (p D DT ng : ℕ) (Pi cs : List FVec) (LTs : List FMat) (f : FVec) : FVec :=
  (FpLA.solve p (bPairsP p D DT ng Pi cs LTs f).length DT
    ((bPairsP p D DT ng Pi cs LTs f).map Prod.fst)
    ((bPairsP p D DT ng Pi cs LTs f).map Prod.snd)).getD (normVecP p DT [])

/-- The functionals `fᵀ π` for the computed maps `f` and the vectors `π` orthogonal to `J`. -/
def funcsP (p D DT : ℕ) (fs Pi : List FVec) : List FVec :=
  fs.flatMap fun f => Pi.map fun π => fTV p DT D f π

/-- The coefficient rows `(z · u_i)_i` of the functionals `z` on a basis `u_i` of `N`. -/
def coefRowsP (p D : ℕ) (Nb zs : List FVec) : FMat :=
  zs.map fun z => (List.range Nb.length).map fun i => [dotP p D z (Nb.getD i [])]

/-- **`N₂`**: a basis of the vectors of `N` on which all the functionals `zs` vanish. -/
def n2P (p D : ℕ) (Nl zs : List FVec) : List FVec :=
  (FpLA.kernel p zs.length (FpLA.spanBasis p D Nl).length
    (coefRowsP p D (FpLA.spanBasis p D Nl) zs)).map (comboP p D (FpLA.spanBasis p D Nl))

/-! ### The construction -/

section Construction

variable (y : HeadInst) (T : PairingInst)

/-- The matrices `L_{s_j}` of the generators of `Ĥ` on `Z`. -/
def lzs : List FMat :=
  (List.range y.base.gens.length).map fun j =>
    Alg2.lMat (y.p, y.base.dims, y.base.x.length, Alg2.untwistT (shapeT y.base.shape))
      (Alg2.rdGen y.p y.base.dims y.base.reps j)

/-- The matrices `L_{s_j}` of the generators of `Ĥ` on the target `T`. -/
def lts : List FMat :=
  (List.range y.base.gens.length).map fun j =>
    Alg2.lMat (y.p, T.base.dims, T.base.x.length, Alg2.untwistT (shapeT T.base.shape))
      (Alg2.rdGen y.p T.base.dims T.base.reps j)

/-- The vectors orthogonal to the pairing submodule `J`. -/
def piT : List FVec := Alg2.annL y.p T.base.x.length T.base.P

/-- The computed `Ĥ`-maps `M → C`: a basis of the solutions of `homRowsP`. -/
def homFs : List FVec :=
  FpLA.kernel y.p (homRowsP y.p y.base.x.length T.base.x.length y.base.gens.length (piT y T)
      y.base.P y.base.N (lzs y) (lts y T)).length (T.base.x.length * y.base.x.length)
    (homRowsP y.p y.base.x.length T.base.x.length y.base.gens.length (piT y T)
      y.base.P y.base.N (lzs y) (lts y T))

/-- The point `b_f` of a map `f`. -/
def bOf (f : FVec) : FVec :=
  bOfP y.p y.base.x.length T.base.x.length y.base.gens.length (piT y T) y.base.c (lts y T) f

/-- **The equation of a map `f`** (`tensor:completing-equation-m`): the target with the points
`f(x) + b_f` and `f(y) + b_f`, over the field of `y`. -/
def eqPI (f : FVec) : PairingInst where
  base := { T.base with
    field := y.base.field
    x := vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.x)
      (bOf y T f)
    y := vecAddP y.p T.base.x.length (fMV y.p T.base.x.length y.base.x.length f y.base.y)
      (bOf y T f) }
  forms := T.forms

/-- The equations of a target. -/
def tgtEqs : List PairingInst := (homFs y T).map (eqPI y T)

/-- The functionals of a target. -/
def tgtFuncs : List FVec := funcsP y.p y.base.x.length T.base.x.length (homFs y T) (piT y T)

/-- **The detected equations** (`tensor:completing-equation-m`): `N₂` and the equations of all targets. -/
def detAlg (targ : HeadInst → List PairingInst) (y : HeadInst) : List FVec × List PairingInst :=
  (n2P y.p y.base.x.length y.base.N ((targ y).flatMap (tgtFuncs y)), (targ y).flatMap (tgtEqs y))

end Construction

end GroupIso.ThreeTensor.W3Cubic
