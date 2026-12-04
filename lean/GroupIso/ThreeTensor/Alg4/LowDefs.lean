import GroupIso.ThreeTensor.Alg4.LowShape
import GroupIso.ThreeTensor.Alg3.LowPres
import GroupIso.ThreeTensor.Alg2.EnvAlg

/-!
# The construction of `cubic:low-presentation`: definitions

`tensor:cubic-targets-semisimple-comparison`, as used in the proof of `thm:deg3` (`tensor:completing-equation-m`). The input is a
comparison on the semisimple head `y : HeadInst` (group `Ĥ`, tensor module `Z`, `M = N/P`) and
the listed vectors of an `Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N`, such that `M₂ = N₂/P` is of degree
at most two (`Alg3.LowOK`). With `s = dim W₂`, `D = dim Z`:

* `lowGens`: the block matrices `diag(ρ_{W₂}(g), L_g)` of the generators `g` of `Ĥ` on
  `W₂ ⊕ Z` (`W₂ = w2T`, all tensor products of at most two natural or dual modules);
* `envBasis` of them: a basis `a_1, …, a_t` of the algebra `A` they generate (`cubic:low-presentation`: matrix-span closure);
* `U = spanBasis N₂`: a basis `u_1, …, u_r` of `N₂`, and `lamM`: the rows `x_j` of a left inverse
  (`x_j · u_k = δ_{jk}`, by `FpLA.solve`);
* `iotaRows`: the matrix of `γ ↦ ι(Σ_q γ_q a_{q mod t} in slot ⌊q/t⌋)`, where
  `ι : A^r → W₂^{s r}`, `(β_j) ↦ (β_j w_i)_{j,i}` reads the `W₂`-block of `β_j` column by column
  (`cubic:low-presentation`);
* `cvecs`, `qMat`, `kerS`: the vectors `ψ(a_k in slot j) = (Z-block of a_k) u_j` and a basis of
  the coefficient vectors `γ` with `ψ(Σ γ_q …) ∈ P`, by the vectors orthogonal to `P` (`annL`) and
  `FpLA.kernel`;
* `lowPres`: the presentation `(W' = r s` copies of `W₂, N' = ι(A^r), P' = ι(ψ⁻¹(P)), Θ)` with
  `Θ v = ι((x_j · v) 1)_j` (`thetaM`);
* `lowAlg`: `lowPres` with `s = w2Dim natDims` and `D = |x|`.
-/

namespace GroupIso.ThreeTensor.Alg4

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg2 GroupIso.ThreeTensor.Alg2
  GroupIso.ThreeTensor.Alg3 Matrix

/-- The block-diagonal `(a + b) × (a + b)` matrix `diag(X, Y)`, in normal form. -/
def blockP (p a b : ℕ) (X Y : FMat) : FMat :=
  (List.range (a + b)).map fun i => (List.range (a + b)).map fun j =>
    [if i < a then (if j < a then md p (elt X i j) else 0)
      else (if j < a then 0 else md p (elt Y (i - a) (j - a)))]

/-- The matrix `diag(ρ_{W₂}(g), L_g)` of the generator `g = gens[j]` of `Ĥ` on `W₂ ⊕ Z`, for
`s = dim W₂` and `D = dim Z`. -/
def genBlock (y : HeadInst) (s D j : ℕ) : FMat :=
  blockP y.p s D
    (lMat (y.p, y.natDims, s, w2T y.natDims.length) (rdGen y.p y.natDims y.natReps j))
    (lMat (aparOf y.base) (rdGen y.p y.base.dims y.base.reps j))

/-- The matrices of the generators of `Ĥ` on `W₂ ⊕ Z`. -/
def lowGens (y : HeadInst) (s D : ℕ) : List FMat :=
  (List.range y.base.gens.length).map (genBlock y s D)

/-- The rows `x_j` of a left inverse of the listed basis `U` of `N₂`: `x_j` solves
`u_k · x = δ_{jk}`. -/
def lamM (p D : ℕ) (U : List FVec) : FMat :=
  (List.range U.length).map fun j => (FpLA.solve p U.length D U (unitV U.length j)).getD []

/-- The product of the `Z`-block of the `(s + D) × (s + D)` matrix `a` with the vector `u`. -/
def botVec (p s D : ℕ) (a : FMat) (u : FVec) : FVec :=
  (List.range D).map fun i => [dotP p D ((a.getD (s + i) []).drop s) u]

/-- The vectors `ψ(a_k in slot j) = (Z-block of a_k) u_j`, indexed by `q = j t + k`. -/
def cvecs (p s D : ℕ) (AB : List FMat) (U : List FVec) : List FVec :=
  (List.range (U.length * AB.length)).map fun q =>
    botVec p s D (AB.getD (q % AB.length) []) (U.getD (q / AB.length) [])

/-- The matrix with rows `(z · c_q)_q`, for the vectors `z` orthogonal to `P`. -/
def qMat (p D : ℕ) (Pl CV : List FVec) : FMat :=
  (annL p D Pl).map fun z => CV.map fun c => [dotP p D z c]

/-- A basis of the coefficient vectors `γ` with `Σ_q γ_q c_q ∈ P`. -/
def kerS (p D : ℕ) (Pl CV : List FVec) : List FVec :=
  FpLA.kernel p (annL p D Pl).length CV.length (qMat p D Pl CV)

/-- The entry `(idx, q)` of the matrix of `ι`: for `idx = (j s + i) s + l`, the entry `(l, i)` of
the `W₂`-block of `a_{q mod t}` if `j = ⌊q/t⌋`. -/
def iotaE (p s t : ℕ) (AB : List FMat) (idx q : ℕ) : ℕ :=
  if idx / s / s = q / t then md p (elt (AB.getD (q % t) []) (idx % s) (idx / s % s)) else 0

/-- The `(r s s) × (r t)` matrix of `ι` on coefficient vectors. -/
def iotaRows (p s r : ℕ) (AB : List FMat) : FMat :=
  (List.range (r * s * s)).map fun idx =>
    (List.range (r * AB.length)).map fun q => [iotaE p s AB.length AB idx q]

/-- The product of an `R × C` matrix and a vector, over `F_p`. -/
def rmvP (p R C : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range R).map fun i => [dotP p C (A.getD i []) v]

/-- Spanning vectors of `N' = ι(A^r)`. -/
def nVecs (p s r : ℕ) (AB : List FMat) : List FVec :=
  (List.range (r * AB.length)).map fun q =>
    rmvP p (r * s * s) (r * AB.length) (iotaRows p s r AB) (unitV (r * AB.length) q)

/-- Spanning vectors of `P' = ι(ψ⁻¹(P))`. -/
def pVecs (p s r : ℕ) (AB : List FMat) (KS : List FVec) : List FVec :=
  KS.map (rmvP p (r * s * s) (r * AB.length) (iotaRows p s r AB))

/-- The entry `(idx, m)` of `Θ`: for `idx = (j s + i) s + l`, the coordinate `m` of `x_j` if
`i = l`. -/
def thetaE (p s : ℕ) (L : FMat) (idx m : ℕ) : ℕ :=
  if idx % s = idx / s % s then md p (elt L (idx / s / s) m) else 0

/-- The `(r s s) × D` matrix of `Θ`. -/
def thetaM (p s r D : ℕ) (L : FMat) : FMat :=
  (List.range (r * s * s)).map fun idx => (List.range D).map fun m => [thetaE p s L idx m]

/-- `W'`: `c` copies of `W₂`. -/
def shapeW (n c : ℕ) : List (List (ℕ × Bool × ℕ)) := (List.range c).flatMap fun _ => w2T n

/-- **The presentation**, for `s = dim W₂` and `D = dim Z`. -/
def lowPres (y : HeadInst) (N₂ : List FVec) (s D : ℕ) : PresOut :=
  (shapeW y.natDims.length ((FpLA.spanBasis y.p D N₂).length * s),
    nVecs y.p s (FpLA.spanBasis y.p D N₂).length (envBasis y.p (s + D) (lowGens y s D)),
    pVecs y.p s (FpLA.spanBasis y.p D N₂).length (envBasis y.p (s + D) (lowGens y s D))
      (kerS y.p D y.base.P (cvecs y.p s D (envBasis y.p (s + D) (lowGens y s D))
        (FpLA.spanBasis y.p D N₂))),
    thetaM y.p s (FpLA.spanBasis y.p D N₂).length D (lamM y.p D (FpLA.spanBasis y.p D N₂)))

/-- **The construction of `cubic:low-presentation`** (`tensor:cubic-targets-semisimple-comparison`). -/
def lowAlg (z : HeadInst × List FVec) : PresOut :=
  lowPres z.1 z.2 (w2Dim z.1.natDims) z.1.base.x.length

end GroupIso.ThreeTensor.Alg4
