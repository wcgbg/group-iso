import GroupIso.MTC.AffineTransporter

/-!
# The degree-1 quotient tensor module transporter: the reduction

The proof of `thm:deg1` for `d ≥ 1`: from an instance of `def:QTMT-deg1`
(`QTMTInst`, degree at most `1`), build an instance of `prop:affine-transporter-flag` (`ATInst`):

* the matrices of `L_h` on `Q = N/P` for the generators (`def:induced-tensor-quotient-action`), in
  the coordinates of a basis of `N` modulo `P` (`cplL`, `lamL`);
* the translations `c̄_s`, and the points `x̄, ȳ`, in the same coordinates;
* the flag `Q_j = ((N ∩ Z_j) + P)/P` of `lem:deg1-invariant-flag`, with the repeated terms deleted
  (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`). `N ∩ Z_j` is the image of the kernel of the lower coordinates of a basis
  of `N` (`lem:deg1-invariant-flag`).

Definitions:

* `cdimL`, `sumL`, `offL`, `dimL`: dimensions and offsets of the summands of a degree-`≤ 1`
  tensor module (the summands of higher degree count `0`; they do not occur in valid instances).
* `powE`, `frobE`, `factorL`, `applyL`: the action of a generator on `Z`
  (`def:frobenius-twist`, `def:contragredient-action`), summand by summand.
* `lamQ`, `lbarL`, `cutL`, `meetL`, `rawFlagL`, `flagStep`, `flagL`: the quotient coordinates,
  the matrices, and the flag.
* `deg1Red`: the instance of `prop:affine-transporter-flag`.
-/

namespace GroupIso.MTC.Alg

open GroupIso.FqLA

variable (F : FieldPres)

/-! ### Dimensions -/

/-- A tensor shape as tuples `(idx, dual, twist)`, as in `QTMTInst.equivTuple`. -/
abbrev ShapeT := List (List (ℕ × Bool × ℕ))

/-- The shape as tuples. -/
def shapeT (shape : TensorShape) : ShapeT := shape.map (List.map fun f => (f.idx, f.dual, f.twist))

/-- The dimension of a summand of degree at most `1`; `0` for higher degree. -/
def cdimL (dims : List ℕ) (c : List (ℕ × Bool × ℕ)) : ℕ :=
  if c.length < 1 then 1 else if c.length < 2 then dims.getD (c.headD (0, false, 0)).1 0 else 0

/-- One step of `sumL` (with an unused parameter). -/
def sumStep (_ acc a : ℕ) : ℕ := acc + a

/-- The sum of a list, as a fold. -/
def sumL (l : List ℕ) : ℕ := l.foldl (sumStep 0) 0

theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  rw [sumL, List.sum_eq_foldl]
  rfl

/-- The coordinate where the summand `k` starts. -/
def offL (dims : List ℕ) (shape : ShapeT) (k : ℕ) : ℕ :=
  sumL ((shape.take k).map (cdimL dims))

/-- The dimension of `Z`. -/
def dimL (dims : List ℕ) (shape : ShapeT) : ℕ := offL dims shape shape.length

/-! ### The action on `Z` -/

/-- One step of `powE`, with the parameters `(field, e)`. -/
def powStepP (par : (ℕ × List ℕ) × FElt) (acc : FElt) (_ : ℕ) : FElt :=
  mulE ⟨par.1.1, par.1.2⟩ acc par.2

/-- `e^k`. -/
def powE (e : FElt) (k : ℕ) : FElt := (List.range k).foldl (powStepP ((F.p, F.poly), e)) (rd F [1])

/-- One step of `frobE`: the `p`-th power. -/
def frobStepP (par : ℕ × List ℕ) (acc : FElt) (_ : ℕ) : FElt := powE ⟨par.1, par.2⟩ acc par.1

/-- `e^(p^r)`. -/
def frobE (e : FElt) (r : ℕ) : FElt := (List.range r).foldl (frobStepP (F.p, F.poly)) (rd F e)

/-- The transpose of an `n × n` matrix. -/
def transposeL (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun k => entry A k i

/-- The matrix of a factor (`factorMat`): the entrywise twist `a ↦ a^(p^r)` of `M`, and its
inverse transpose for a dual factor. -/
def factorL (n : ℕ) (dual : Bool) (twist : ℕ) (M : FMat) : FMat :=
  if dual then transposeL n (invMat F n ((List.range n).map fun i => (List.range n).map fun k =>
      frobE F (entry M i k) twist))
  else (List.range n).map fun i => (List.range n).map fun k => frobE F (entry M i k) twist

/-- The action of the generator with representation matrices `rep` on the summand `c`, applied to
its coordinates `v`. -/
def compApplyL (dims : List ℕ) (rep : List FMat) (c : List (ℕ × Bool × ℕ)) (v : FVec) : FVec :=
  if c.length < 1 then [rd F (v.getD 0 [])]
  else if c.length < 2 then
    mulVecR F (dims.getD (c.headD (0, false, 0)).1 0) (dims.getD (c.headD (0, false, 0)).1 0)
      (factorL F (dims.getD (c.headD (0, false, 0)).1 0) (c.headD (0, false, 0)).2.1
        (c.headD (0, false, 0)).2.2 (rep.getD (c.headD (0, false, 0)).1 [])) v
  else []

/-- The action of a generator on `Z`, summand by summand. -/
def applyL (dims : List ℕ) (shape : ShapeT) (rep : List FMat) (z : FVec) : FVec :=
  (List.range shape.length).flatMap fun k =>
    compApplyL F dims rep (shape.getD k []) ((z.drop (offL dims shape k)).take
      (cdimL dims (shape.getD k [])))

/-! ### The quotient `Q = N/P` -/

/-- The coordinates in `Q = N/P` of a vector of `N`, for the basis `cp` of `N` modulo `P` and the
basis `bP` of `P`. -/
def lamQ (D : ℕ) (cp bP : List FVec) (y : FVec) : FVec :=
  lamL F D (cp ++ bP).length cp.length (colsToMat D (cp ++ bP)) y

/-- The matrix of `L_s` on `Q`: its column `l` is the coordinate vector of `L_s cp_l`. -/
def lbarL (dims : List ℕ) (shape : ShapeT) (cp bP : List FVec) (rep : List FMat) : FMat :=
  colsToMat cp.length ((List.range cp.length).map fun l =>
    lamQ F (dimL dims shape) cp bP (applyL F dims shape rep (cp.getD l [])))

/-! ### The flag -/

/-- The lower coordinates `a, a + 1, …` of the vectors `B`, as columns. -/
def cutL (D a : ℕ) (B : List FVec) : FMat :=
  (List.range (D - a)).map fun i => (List.range B.length).map fun l => entry B l (a + i)

/-- Spanning vectors of `N ∩ Z_a`, for a basis `B` of `N`: the combinations of `B` whose lower
coordinates vanish. -/
def meetL (D a : ℕ) (B : List FVec) : List FVec :=
  (kernel F (D - a) B.length (cutL D a B)).map fun z => mulVecR F D B.length (colsToMat D B) z

/-- Spanning vectors of `Q_k = ((N ∩ Z_k) + P)/P`, in the coordinates of `Q`. -/
def rawFlagL (dims : List ℕ) (shape : ShapeT) (N cp bP : List FVec) (k : ℕ) : List FVec :=
  (meetL F (dimL dims shape) (offL dims shape k) (spanBasis F (dimL dims shape) N)).map
    (lamQ F (dimL dims shape) cp bP)

/-- One step of the deletion of repeated terms: keep `Q_{k+1}` when it is larger than the last
kept term. The state is the last kept term and the kept terms. -/
def flagStep (e : ℕ) (st : List FVec × List (List FVec)) (vs : List FVec) :
    List FVec × List (List FVec) :=
  if vs.all (memSpan F e st.1) then st else (vs, st.2 ++ [vs])

/-- `flagStep` with the parameters `(field, e)`. -/
def flagStepP (par : (ℕ × List ℕ) × ℕ) (st : List FVec × List (List FVec)) (vs : List FVec) :
    List FVec × List (List FVec) :=
  flagStep ⟨par.1.1, par.1.2⟩ par.2 st vs

/-- The flag of `lem:deg1-invariant-flag`, with the repeated terms deleted. -/
def flagL (dims : List ℕ) (shape : ShapeT) (N cp bP : List FVec) : List (List FVec) :=
  (((List.range shape.length).map fun k => rawFlagL F dims shape N cp bP (k + 1)).foldl
    (flagStepP ((F.p, F.poly), cp.length)) ([], [])).2

/-! ### The instance of `prop:affine-transporter-flag` -/

/-- **The reduction** of `thm:deg1` for `d ≥ 1`. -/
def deg1Red (x : QTMTInst) : ATInst :=
  ⟨x.field, x.m, x.gens,
    (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P).length,
    x.reps.map (lbarL x.field x.dims (shapeT x.shape)
      (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P)
      (spanBasis x.field (dimL x.dims (shapeT x.shape)) x.P)),
    (List.range x.gens.length).map fun j => lamQ x.field (dimL x.dims (shapeT x.shape))
      (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P)
      (spanBasis x.field (dimL x.dims (shapeT x.shape)) x.P) (x.c.getD j []),
    flagL x.field x.dims (shapeT x.shape) x.N
      (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P)
      (spanBasis x.field (dimL x.dims (shapeT x.shape)) x.P),
    lamQ x.field (dimL x.dims (shapeT x.shape)) (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P)
      (spanBasis x.field (dimL x.dims (shapeT x.shape)) x.P) x.x,
    lamQ x.field (dimL x.dims (shapeT x.shape)) (cplL x.field (dimL x.dims (shapeT x.shape)) x.N x.P)
      (spanBasis x.field (dimL x.dims (shapeT x.shape)) x.P) x.y,
    sumL x.dims, x.budget⟩

end GroupIso.MTC.Alg
