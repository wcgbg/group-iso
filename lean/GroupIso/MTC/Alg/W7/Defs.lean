import GroupIso.MTC.Alg.W7.FlagStep
import GroupIso.MTC.Alg.W5.QuadDefs
import GroupIso.MTC.Alg.W6.FBasis
import GroupIso.MTC.Leaves.SSQGlue
import GroupIso.MTC.AffineTransporter

/-!
# One radical layer of the lifting: the algorithm on lists

`thm:matrix-tuple-now`, the inductive step of the proof of `thm:matrix-tuple-now`. Given the output
`(Jb, J1b, U0, fl)` of `layer_flag` (bases of `J^i`, `J^{i+1}` and the invariant flag
`ImS = U_0 < ⋯ < U_r = KerS`), a solution `w = x_i` modulo `J^i` and units `S` generating `H_i`
modulo `1 + J^i`:

* coordinates on `Q_i = KerS/ImS` (`b1L`, `b2L`, `lamQL`, as in `MTC/Alg/LayerList.lean`);
* the point affine transporter instance (`atInst`): the group `⟨S⟩ ≤ GL(2n, q)` acting on the
  `q^{2n}` numbered vectors (`permP`, `prelim:matrix-to-permutation`), the affine action
  `α_g(z) = (g⁻¹)^* z g⁻¹ + (g⁻¹)^* g⁻¹ - 1` on `Q_i` (`LmL`, `cvL`, `lem:lifting-to-affine-transport`), the flag
  in coordinates, the source `0` and the target `δ(x_i) = (x_i⁻¹)^* h x_i⁻¹ - 1` (`thm:matrix-tuple-now`). The normal subgroup `1 + J^i` acts trivially on `Q_i`, so `⟨S⟩` suffices;
* the corrections by `R_i = 1 + J^i` (`yOfL`, `corrL`, `thm:matrix-tuple-now`): an element `g` with
  `α_g(0) - t ∈ ImS` is replaced by `(1 + y) g` with `y + y^* ≡ α_g(0) - t (mod J^{i+1})`;
* the generators `1 + t u` of the kernel `1 + KerS` of `R_i` on `W_i` (`kerGensL`, `thm:matrix-tuple-now`), for `u` spanning `KerS` and all `t ∈ F_q`;
* a succinct generating set (`prelim:permutation-model`).

In characteristic two, differences are sums.
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.W5MTC GroupIso.FqLA

variable (F : FieldPres)

/-! ### Pairs of matrices -/

/-- The sum of two `n × n` matrices, in normal form. -/
def addML (n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => rd F (addE (entry A r c) (entry B r c))

/-- The scalar multiple `t A`, in normal form. -/
def scaleML (n : ℕ) (t : FElt) (A : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => mulE F t (entry A r c)

/-- The sum of two pairs. -/
def addP (n : ℕ) (a b : FPair) : FPair := (addML F n a.1 b.1, addML F n a.2 b.2)

/-- The product of two pairs. -/
def mulP (n : ℕ) (a b : FPair) : FPair := (matMul F n a.1 b.1, matMul F n a.2 b.2)

/-- The inverse of a pair. -/
def invP (n : ℕ) (a : FPair) : FPair := (invMat F n a.1, invMat F n a.2)

/-- The unit pair. -/
def oneP (n : ℕ) : FPair := (idMat F n, idMat F n)

/-- The scalar multiple `t a`. -/
def scaleP (n : ℕ) (t : FElt) (a : FPair) : FPair := (scaleML F n t a.1, scaleML F n t a.2)

/-- `z ↦ (g⁻¹)^* z g⁻¹`. -/
def twL (n : ℕ) (g z : FPair) : FPair :=
  mulP F n (mulP F n (starPairL n (invP F n g)) z) (invP F n g)

/-- `c_g = (g⁻¹)^* g⁻¹ - 1`. -/
def cRawL (n : ℕ) (g : FPair) : FPair :=
  addP F n (mulP F n (starPairL n (invP F n g)) (invP F n g)) (oneP F n)

/-- The coordinates of a pair: `v[a n + b] = U_{ab}`, `v[n² + a n + b] = V_{ab}`. -/
def pairToVec (n : ℕ) (P : FPair) : FVec :=
  (List.range (n * n + n * n)).map fun c =>
    if c < n * n then entry P.1 (c / n) (c % n) else entry P.2 ((c - n * n) / n) ((c - n * n) % n)

/-- The block-diagonal `2n × 2n` matrix `diag(U, V)` of a pair. -/
def blkL (n : ℕ) (P : FPair) : FMat :=
  (List.range (n + n)).map fun r => (List.range (n + n)).map fun c =>
    if r < n then (if c < n then entry P.1 r c else []) else
      (if n ≤ c then entry P.2 (r - n) (c - n) else [])

/-- The diagonal blocks of a `2n × 2n` matrix. -/
def unblkL (n : ℕ) (M : FMat) : FPair :=
  ((List.range n).map fun r => (List.range n).map fun c => entry M r c,
    (List.range n).map fun r => (List.range n).map fun c => entry M (n + r) (n + c))

/-! ### The layer -/

section Alg

variable (n : ℕ) (fo : FlagOut)

/-- The dimension `2n²` of `E`. -/
abbrev NN : ℕ := n * n + n * n

/-- The last list of the flag, spanning `KerS`. -/
def kerL : List FPair := fo.2.2.2.getD (fo.2.2.2.length - 1) fo.2.2.1

/-- A basis of `ImS`. -/
def b2L : List FVec := spanBasis F (NN n) (fo.2.2.1.map (pairToVec n))

/-- A basis of `KerS` modulo `ImS`. -/
def b1L : List FVec := cplL F (NN n) ((kerL fo).map (pairToVec n)) (fo.2.2.1.map (pairToVec n))

/-- The dimension of `Q_i`. -/
abbrev DQ : ℕ := (b1L F n fo).length

/-- The coordinates on `Q_i` of a vector of `KerS`. -/
def lamQL (y : FVec) : FVec :=
  lamL F (NN n) (b1L F n fo ++ b2L F n fo).length (DQ F n fo)
    (colsToMat (NN n) (b1L F n fo ++ b2L F n fo)) y

/-- The matrix of `L_g` on `Q_i`: its columns are the coordinates of the images of `b1L`. -/
def LmL (g : FPair) : FMat :=
  colsToMat (DQ F n fo) ((b1L F n fo).map fun b =>
    lamQL F n fo (pairToVec n (twL F n g (vecToPair n b))))

/-- The vector `c_g` on `Q_i`. -/
def cvL (g : FPair) : FVec := lamQL F n fo (pairToVec n (cRawL F n g))

/-- `δ(w) = (w⁻¹)^* h w⁻¹ - 1`. -/
def deltaL (h w : FPair) : FPair :=
  addP F n (mulP F n (mulP F n (starPairL n (invP F n w)) h) (invP F n w)) (oneP F n)

/-- The number `q^{2n}` of vectors of `F_q^{2n}`, capped by `budget²`. -/
def numP (budget : ℕ) : ℕ := capPow F.p ((n + n) * F.deg) (budget * budget)

/-- The permutation of the `M` numbered vectors of `F_q^{2n}` induced by `diag(U, V)`. -/
def permP (M : ℕ) (g : FPair) : List ℕ := permL F (n + n) M (blkL n g)

/-- The pair read off a permutation of the `M` numbered vectors. -/
def ofPermL (M : ℕ) (wp : List ℕ) : FPair := unblkL n (matOfPermL F (n + n) M wp)

/-- The vectors `b_k + b_k^*` and `b'_l`. -/
def corrCols : List FVec :=
  (fo.1.map fun b => pairToVec n (addP F n b (starPairL n b))) ++ fo.2.1.map (pairToVec n)

/-- The matrix of `(c, d) ↦ ∑ c_k (b_k + b_k^*) + ∑ d_l b'_l`. -/
def corrMat : FMat := colsToMat (NN n) (corrCols F n fo)

/-- An element `y ∈ J^i` with `y + y^* ≡ e (mod J^{i+1})`, for `e ∈ ImS`. -/
def yOfL (e : FPair) : FPair :=
  vecToPair n (mulVecR F (NN n) fo.1.length (colsToMat (NN n) (fo.1.map (pairToVec n)))
    (((solve F (NN n) (corrCols F n fo).length (corrMat F n fo)
      (pairToVec n e)).getD []).take fo.1.length))

/-- The corrected element `(1 + y) g`, `y = yOfL e`. -/
def corrL (e g : FPair) : FPair := mulP F n (addP F n (oneP F n) (yOfL F n fo e)) g

/-- The elements of `F_q` (all of them when `q ≤ budget`). -/
def fieldElts (budget : ℕ) : List FElt :=
  (List.range (capPow F.p F.deg budget)).map fun i => (ptL F 1 i).getD 0 []

/-- The generators `1 + t u` of `1 + KerS` modulo `1 + J^{i+1}`. -/
def kerGensL (budget : ℕ) : List FPair :=
  ((kerL fo).map fun u => (fieldElts F budget).map fun t =>
    addP F n (oneP F n) (scaleP F n t u)).flatten

/-- The list of generators before the succinct reduction: the corrected stabilizer generators and
the kernel generators. -/
def gensT (M budget : ℕ) (gps : List (List ℕ)) : List FPair :=
  gps.map (fun gp => corrL F n fo (cRawL F n (ofPermL F n M gp)) (ofPermL F n M gp)) ++
    kerGensL F n fo budget

/-- The corrected witness `a' = (1 + y) a`. -/
def witL (M : ℕ) (h w : FPair) (wp : List ℕ) : FPair :=
  corrL F n fo (addP F n (cRawL F n (ofPermL F n M wp)) (deltaL F n h w)) (ofPermL F n M wp)

/-- The answer from a transporter `(wp, gps)`: `x_{i+1} = a'⁻¹ x_i` and a succinct generating
subset of `gensT`. -/
def finishL (sg : SgPAlg) (M budget : ℕ) (h w : FPair) (wg : List ℕ × List (List ℕ)) :
    Option FPair × List FPair :=
  (some (mulP F n (invP F n (witL F n fo M h w wg.1)) w),
    (sg (M, (gensT F n fo M budget wg.2).map (permP F n M))).map fun k =>
      (gensT F n fo M budget wg.2).getD k ([], []))

end Alg

/-- **The point affine transporter instance** of the layer (`thm:matrix-tuple-now`). -/
def atInst (x : NormInst) (fo : FlagOut) (w : FPair) (S : List FPair) : ATInst :=
  ⟨x.field, numP x.field x.n x.budget, S.map (permP x.field x.n (numP x.field x.n x.budget)),
    DQ x.field x.n fo, S.map (LmL x.field x.n fo), S.map (cvL x.field x.n fo),
    fo.2.2.2.map (fun L => L.map fun P => lamQL x.field x.n fo (pairToVec x.n P)),
    zeroV x.field (DQ x.field x.n fo),
    lamQL x.field x.n fo (pairToVec x.n (deltaL x.field x.n x.h w)), x.n + x.n,
    x.budget * x.budget⟩

/-- **One layer of the lifting** (`thm:matrix-tuple-now`), from algorithms for `layer_flag`, the point
affine transporter and succinct generating sets. -/
def layerAlg (flA : NormInst × ℕ → FlagOut) (atA : ATInst → TransOut) (sg : SgPAlg)
    (z : NormInst × ℕ × FPair × List FPair) : Option FPair × List FPair :=
  (atA (atInst z.1 (flA (z.1, z.2.1)) z.2.2.1 z.2.2.2)).elim (none, [])
    (finishL z.1.field z.1.n (flA (z.1, z.2.1)) sg (numP z.1.field z.1.n z.1.budget) z.1.budget
      z.1.h z.2.2.1)

end GroupIso.W7MTC
