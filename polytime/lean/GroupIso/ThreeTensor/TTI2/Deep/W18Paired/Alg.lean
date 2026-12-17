import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Bridge
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Spec

/-!
# The patterns with at least two pairs: the test of the domain and the scalar pairing parameters

The list algorithm of the extraction in the self-dual and mixed general-linear patterns of
`tensor:affine-reduction` ("The source belongs to the explicitly tested
domain `Ω` in Lemma `tensor:scalar-pairing-extraction` or its mixed general-linear ... version.
Test the target as well"), for a paired argument pair `(j, l)` with slices along `i`
(`j = W9Deep.othJ i`, `l = W9Deep.othL i`). It reuses the pairing `N₀` (`W17Bal.n0L`), the
listed elements of `𝕂 = End_D(V_j)` (`W17Bal.kAll`) and the residuals `T(ξ) - c N₀`
(`W17Bal.resI`) of the balanced one-pair pattern.

* `conI`: the contraction `T(ξ)` of a listed vector;
* `uGen`: the columns of the contractions of the listed insertions at `l` (spanning `U_ξ`);
  `wRows`: the rows of the contractions of the listed insertions at `j` (with common kernel
  `W_ξ`), and `wKer` a basis of that kernel;
* `defL`: the defect `dim(X(W_ξ) + U_ξ) + codim W_ξ` of the residual `X = T(ξ) - c N₀`
  (`W18Paired.defect`), by two rank computations;
* `goodP`, `inOmP`, `cLP`, `piLP`: the test of a scalar (`W18Paired.Good2`), the test of the
  domain (`W18Paired.Om2`), the first passing scalar of a mark and the scalar pairing parameter
  `π(T)` (`W18Paired.piT2`).

Not a numbered environment.
-/

namespace GroupIso.W18Paired

open Matrix
open GroupIso.W9Deep (othJ othL jPart zDim)
open GroupIso.Deg2.Alg2.FpA (dotP colL unitV)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.W17Bal (resL resI kAll n0L kDN rDN sDN)

/-- **The contraction** `T(ξ)` of a listed vector `t`, as a `d_j × d_l` list matrix. -/
def conI (I : QTMTInst) (i : ℕ) (ξ t : FVec) : FMat :=
  resL I.field.p i (I.d 1) (I.d 2) (I.d i) (I.d (othJ i)) (I.d (othL i)) ξ t [] []

/-- **Generators of `U_ξ`**: the columns of the contractions of the listed insertions at `l`. -/
noncomputable def uGen (C : ℕ) (I : QTMTInst) (i : ℕ) (ξ : FVec) : List FVec :=
  (jPart C I (othL i)).flatMap fun t =>
    (List.range (I.d (othL i))).map fun s => colL (I.d (othJ i)) s (conI I i ξ t)

/-- **The rows defining `W_ξ`**: the rows of the contractions of the listed insertions at `j`. -/
noncomputable def wRows (C : ℕ) (I : QTMTInst) (i : ℕ) (ξ : FVec) : FMat :=
  (jPart C I (othJ i)).flatMap fun t => conI I i ξ t

/-- **A basis of `W_ξ`**, the common kernel of the rows `wRows`. -/
noncomputable def wKer (C : ℕ) (I : QTMTInst) (i : ℕ) (ξ : FVec) : List FVec :=
  FpLA.kernel I.field.p (wRows C I i ξ).length (I.d (othL i)) (wRows C I i ξ)

/-- The product `X q` of an `n × m` list matrix and a listed vector. -/
def mulVL (p n m : ℕ) (X : FMat) (q : FVec) : FVec :=
  (List.range n).map fun r => [dotP p m (X.getD r []) q]

/-- The vectors `X q` (`q` in the basis of `W_ξ`) and the generators of `U_ξ`, for the residual
`X = T(ξ) - c N₀`. -/
noncomputable def xuL (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) (c : FMat) : List FVec :=
  (wKer C I i ξ).map (mulVL I.field.p (I.d (othJ i)) (I.d (othL i)) (resI C I i ξ t c)) ++
    uGen C I i ξ

/-- **The defect** `dim(X(W_ξ) + U_ξ) + codim W_ξ` of the residual `X = T(ξ) - c N₀`. -/
noncomputable def defL (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) (c : FMat) : ℕ :=
  FpLA.rank I.field.p (xuL C I i t ξ c).length (I.d (othJ i)) (xuL C I i t ξ c) +
    FpLA.rank I.field.p (wRows C I i ξ).length (I.d (othL i)) (wRows C I i ξ)

/-- **The test of a scalar**: `3 defect(T(ξ) - c N₀) < d_j`. -/
noncomputable def goodP (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) (c : FMat) : Bool :=
  decide (3 * defL C I i t ξ c < I.d (othJ i))

/-- **The test of the domain**: every mark has a listed scalar passing the test. -/
noncomputable def inOmP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : Bool :=
  (allVecs I.field.p (I.d i) I.budget).all fun ξ => (kAll C I i).any fun c => goodP C I i t ξ c

/-- **The scalar of a mark**: the first listed scalar passing the test. -/
noncomputable def cLP (C : ℕ) (I : QTMTInst) (i : ℕ) (t ξ : FVec) : FMat :=
  ((kAll C I i).find? (goodP C I i t ξ)).getD []

/-- **The scalar pairing parameter** `π(T)`: the entry `(k, r, s)` is `(c_T(e_k) N₀)_{r s}`. -/
noncomputable def piLP (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) : FVec :=
  (List.range (zDim I)).map fun z =>
    [dotP I.field.p (I.d (othJ i))
      ((cLP C I i t (unitV (I.d i) (kDN i (I.d 1) (I.d 2) z))).getD (rDN i (I.d 1) (I.d 2) z) [])
      (colL (I.d (othJ i)) (sDN i (I.d 1) (I.d 2) z) (n0L C I i))]

end GroupIso.W18Paired
