import GroupIso.Deg2.Alg3.ChildCorr
import GroupIso.Deg2.Alg3.LblPre
import GroupIso.MatrixGroup.Alg.FlagSpec
import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# Step R1 of the recursive transporter: the algorithm

`transport:the-induced-flag` (the induced flags of `Z` and `Q`), `rewrite:step-flag` (step R1(a)–(b) of
`rewrite:common-algorithm`), `thm:group-1`(1) (`thm:group-1`, invariant composition flags)
and `transport:current-filtration` (`transport:from-factor-flags-filtration-z-q`, quotient coordinates of a grade).

The algorithm `findR1` behind `GroupIso.Deg2.Alg2.flag_find`, as computable functions on call
states.

* **Composition flags and adapted bases** (R1(a)). For every active factor `U_a`, the flag
  `0 = V_0 < ⋯ < V_ℓ = U_a` of `thm:group-1`(1) (`MatrixGroup.Alg.flagL`), and a basis
  `b_1, …, b_{d_a}` adapted to it: the greedy bases of `V_{i+1}` modulo `V_i` are concatenated
  (`adBasis`), and `b_k` has *level* `i` when it lies in `V_{i+1} \ V_i`. The auxiliary factors
  keep their coordinates, with one level. `adData f` lists, for every module, the basis matrix
  `B` (columns `b_k`), its inverse and the levels.
* **The adapted coordinates** (`bcCall`). The call rewritten in the adapted bases: the generator
  matrices become `B⁻¹ ρ(g) B`, and the vectors of `Z` are multiplied by the inverse of the
  matrix of `B` on the tensor module. In these coordinates every active factor acts by block upper
  triangular matrices (block lower triangular on a dual factor), with the composition factors as
  diagonal blocks.
* **The induced flag of `Z`** (`transport:the-induced-flag`). A coordinate of a tensor summand is a tuple of
  coordinates of its factors; its *grade label* `κ(s)` is the coordinate of the same summand
  whose factor coordinates are the levels (reversed for a dual factor). Since the levels of a
  factor are below its dimension, `κ(s)` is a coordinate, and comparing `κ` compares the summand
  first and then the levels lexicographically, the order of `transport:the-induced-flag` ("ordered first by
  `i` and then by `j`"). The flag is `Z_θ = span{e_s : κ(s) < θ}`, `0 ≤ θ ≤ dim Z`, a refinement
  with repetitions of the flag of `transport:the-induced-flag`: each `Z_{θ+1}/Z_θ` is the grade with label
  `θ`, the tensor product of the composition factors selected by the levels of `θ`.
* **The induced flag of `Q`** (`transport:the-induced-flag`). `W_θ` is a basis of `(N ∩ Z_θ) + P`. If some
  `W_θ` is strictly between `P` and `N` (`ℓ ≥ 2`), the last one (`midθ`), the preimage of
  `Q_{ℓ-1}`, is returned, mapped back to the original coordinates (`backVecs`). Otherwise `Q` lies in a single grade `θ` (`jumpθ`:
  `N ∩ Z_θ ≤ P` and `N ≤ Z_{θ+1} + P`): `ℓ = 1`.
* **The single grade** (R1(b), `gradeCall`). The call is restricted to `Z_{θ+1}` (`corrCall`) and
  presented on the coordinates of the grade `θ` (`projInst`): the active factors are replaced by
  the composition factors selected by the levels of `θ`, the auxiliary factors are kept, and the
  other factors and summands are deleted.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg

/-! ### Composition flags and adapted bases -/

/-- The generator matrices of the module `i`. -/
def gensOf (f : CallSt) (i : ℕ) : List FMat := f.1.reps.map fun r => r.getD i []

/-- The terms `V_1, …, V_ℓ` of an invariant composition flag of the module `i`
(`thm:group-1`(1), `MatrixGroup.Alg.flagL`). -/
def flagOf (f : CallSt) (i : ℕ) : List (List FVec) :=
  MatrixGroup.Alg.flagL f.1.field.p (f.1.dims.getD i 0) f.1.budget (gensOf f i)

/-- One step of the adapted basis: a greedy basis of the flag term `F_i` modulo the vectors
chosen so far, at level `i`. -/
def adStep (p d : ℕ) (F : List (List FVec)) (st : List FVec × List ℕ) (i : ℕ) :
    List FVec × List ℕ :=
  (st.1 ++ MatrixGroup.Alg.selB p d st.1 (F.getD i []),
    st.2 ++ (MatrixGroup.Alg.selB p d st.1 (F.getD i [])).map fun _ => i)

/-- **The adapted basis** of a flag `F` and its levels: the vectors of level `< j` span `F_j`. -/
def adBasis (p d : ℕ) (F : List (List FVec)) : List FVec × List ℕ :=
  (List.range F.length).foldl (adStep p d F) ([], [])

/-- The adapted data of the module `i`: the basis matrix `B` (columns `b_k`), its inverse, and the
levels. An auxiliary module keeps its coordinates, with one level. -/
def adOf (f : CallSt) (i : ℕ) : FMat × FMat × List ℕ :=
  if f.2.1.getD i 0 = 0 then
    (colsMatR (f.1.dims.getD i 0) (adBasis f.1.field.p (f.1.dims.getD i 0) (flagOf f i)).1,
      FpA.matInvP f.1.field.p (f.1.dims.getD i 0)
        (colsMatR (f.1.dims.getD i 0) (adBasis f.1.field.p (f.1.dims.getD i 0) (flagOf f i)).1),
      (adBasis f.1.field.p (f.1.dims.getD i 0) (flagOf f i)).2)
  else (FpA.idMatP f.1.field.p (f.1.dims.getD i 0), FpA.idMatP f.1.field.p (f.1.dims.getD i 0),
    List.replicate (f.1.dims.getD i 0) 0)

/-- The adapted data of all modules. -/
def adData (f : CallSt) : List (FMat × FMat × List ℕ) :=
  (List.range f.1.dims.length).map (adOf f)

/-- The levels of all modules. -/
def levsOf (ad : List (FMat × FMat × List ℕ)) : List (List ℕ) := ad.map fun a => a.2.2

/-! ### The adapted coordinates -/

/-- The inverse of the matrix of the adapted bases on the tensor module. -/
def tInvOf (f : CallSt) (ad : List (FMat × FMat × List ℕ)) : FMat :=
  FpA.tensorMatP f.1.field.p f.1.x.length f.1.dims (ad.map fun a => a.2.1) (ad.map fun a => a.1)
    (FpA.shapeT f.1.shape)

/-- The matrix of the adapted bases on the tensor module. -/
def tOf (f : CallSt) (ad : List (FMat × FMat × List ℕ)) : FMat :=
  FpA.tensorMatP f.1.field.p f.1.x.length f.1.dims (ad.map fun a => a.1) (ad.map fun a => a.2.1)
    (FpA.shapeT f.1.shape)

/-- The generator matrices in the adapted bases: `B⁻¹ ρ(g) B` for every module. -/
def bcReps (p : ℕ) (dims : List ℕ) (ad : List (FMat × FMat × List ℕ)) (reps : List (List FMat)) :
    List (List FMat) :=
  reps.map fun r => (List.range dims.length).map fun i =>
    FpA.matMulP p (dims.getD i 0) ((ad.getD i ([], [], [])).2.1)
      (FpA.matMulP p (dims.getD i 0) (r.getD i []) ((ad.getD i ([], [], [])).1))

/-- **The call in the adapted coordinates.** -/
def bcCall (f : CallSt) (ad : List (FMat × FMat × List ℕ)) : CallSt :=
  ({ f.1 with
    reps := bcReps f.1.field.p f.1.dims ad f.1.reps
    P := f.1.P.map (FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad))
    N := f.1.N.map (FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad))
    c := f.1.c.map (FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad))
    x := FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad) f.1.x
    y := FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad) f.1.y }, f.2)

/-- Vectors of the adapted coordinates, back in the original coordinates. -/
def backVecs (f : CallSt) (ad : List (FMat × FMat × List ℕ)) (F : List FVec) : List FVec :=
  F.map (FpA.matVecP f.1.field.p f.1.x.length (tOf f ad))

/-! ### Grade labels -/

/-- The level of the coordinate `a` of the module `μ`. -/
def levAt (lv : List (List ℕ)) (μ a : ℕ) : ℕ := (lv.getD μ []).getD a 0

/-- The label of the coordinate `a` of a factor `(μ, dual, twist)`: its level, reversed for a
dual factor. -/
def lvF (dims : List ℕ) (lv : List (List ℕ)) (f : ℕ × Bool × ℕ) (a : ℕ) : ℕ :=
  if f.2.1 then dims.getD f.1 0 - 1 - levAt lv f.1 a else levAt lv f.1 a

/-- The data of a factor for the label fold (`srcCL`): the labels of its coordinates. -/
def kapD (dims : List ℕ) (lv : List (List ℕ)) (f : ℕ × Bool × ℕ) : ℕ × List ℕ × ℕ :=
  (dims.getD f.1 0, (List.range (dims.getD f.1 0)).map (lvF dims lv f), dims.getD f.1 0)

/-- The grade label of the coordinate `k` of a summand, within the summand. -/
def kapLoc (cap : ℕ) (dims : List ℕ) (lv : List (List ℕ)) (c : List (ℕ × Bool × ℕ)) (k : ℕ) :
    ℕ :=
  ((c.map (kapD dims lv)).reverse.foldl (srcStep cap) (k, 0, 1)).2.1

/-- One step of `kapOf`: the summand `c` occupies the coordinates from `st.1`. -/
def kapStep (D : ℕ) (dims : List ℕ) (lv : List (List ℕ)) (s : ℕ) (st : ℕ × ℕ)
    (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ :=
  (st.1 + FpA.capDim D dims c,
    if st.1 ≤ s ∧ s < st.1 + FpA.capDim D dims c then
      st.1 + kapLoc (D + 1) dims lv c (s - st.1) else st.2)

/-- **The grade label `κ(s)`** of the coordinate `s` of `Z`. -/
def kapOf (g : CallSt) (lv : List (List ℕ)) (s : ℕ) : ℕ :=
  ((FpA.shapeT g.1.shape).foldl (kapStep g.1.x.length g.1.dims lv s) (0, 0)).2

/-- The grade labels of all coordinates of `Z`. -/
def kaps (g : CallSt) (lv : List (List ℕ)) : List ℕ := (List.range g.1.x.length).map (kapOf g lv)

/-! ### The induced flag of `Q` -/

/-- The coordinates outside `Z_θ`: those with label at least `θ`. -/
def outOf (ks : List ℕ) (θ : ℕ) : List ℕ := (List.range ks.length).filter fun s => θ ≤ ks.getD s 0

/-- **A basis of `(N ∩ Z_θ) + P`.** -/
def wOf (g : CallSt) (ks : List ℕ) (θ : ℕ) : List FVec :=
  FpLA.spanBasis g.1.field.p g.1.x.length
    (kerCombos g.1.field.p g.1.x.length (outOf ks θ) g.1.N ++ g.1.P)

/-- `dim P`. -/
def dimP (g : CallSt) : ℕ := (FpLA.spanBasis g.1.field.p g.1.x.length g.1.P).length

/-- `dim N`. -/
def dimN (g : CallSt) : ℕ := (FpLA.spanBasis g.1.field.p g.1.x.length g.1.N).length

/-- The last term of the induced flag strictly between `P` and `N`, if any (`ℓ ≥ 2`): the
preimage of `Q_{ℓ-1}`. -/
def midθ (g : CallSt) (ks : List ℕ) : Option ℕ :=
  (List.range (ks.length + 1)).reverse.find? fun θ =>
    decide (dimP g < (wOf g ks θ).length) && decide ((wOf g ks θ).length < dimN g)

/-- The single grade of `Q` (`ℓ = 1`): `N ∩ Z_θ ≤ P` and `N ≤ Z_{θ+1} + P`. -/
def jumpθ (g : CallSt) (ks : List ℕ) : Option ℕ :=
  (List.range ks.length).find? fun θ =>
    decide ((wOf g ks θ).length ≤ dimP g) && decide (dimN g ≤ (wOf g ks (θ + 1)).length)

/-! ### The single grade -/

section Grade

variable (g : CallSt) (lv : List (List ℕ)) (θ : ℕ)

/-- One step of `compAt`: the index and offset of the next summand, and the summand containing
`θ`. -/
def compAtStep (D : ℕ) (dims : List ℕ) (θ : ℕ) (st : ℕ × ℕ × ℕ × ℕ)
    (c : List (ℕ × Bool × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  (st.1 + 1, st.2.1 + FpA.capDim D dims c,
    if st.2.1 ≤ θ ∧ θ < st.2.1 + FpA.capDim D dims c then st.1 else st.2.2.1,
    if st.2.1 ≤ θ ∧ θ < st.2.1 + FpA.capDim D dims c then st.2.1 else st.2.2.2)

/-- The index of the summand containing the coordinate `θ`, and its offset. -/
def compAt : ℕ × ℕ :=
  ((FpA.shapeT g.1.shape).foldl (compAtStep g.1.x.length g.1.dims θ) (0, 0, 0, 0)).2.2

/-- The summand of the grade. -/
def gComp : List (ℕ × Bool × ℕ) := (FpA.shapeT g.1.shape).getD (compAt g θ).1 []

/-- The number of factors of the summand of the grade. -/
def gLen : ℕ := (gComp g θ).length

/-- The factor coordinates of `θ` within its summand (first factor most significant). -/
def gDigits : List ℕ :=
  ((gComp g θ).reverse.foldl (fun st f => (st.1 / g.1.dims.getD f.1 0,
    st.1 % g.1.dims.getD f.1 0 :: st.2)) (θ - (compAt g θ).2, ([] : List ℕ))).2

/-- The key of the factor `t` of the grade: its module and the level selected in it (the label
of `θ`, reversed back for a dual factor). -/
def gKey (t : ℕ) : ℕ × ℕ :=
  (((gComp g θ).getD t (0, false, 0)).1,
    if ((gComp g θ).getD t (0, false, 0)).2.1 then
      g.1.dims.getD ((gComp g θ).getD t (0, false, 0)).1 0 - 1 - (gDigits g θ).getD t 0
    else (gDigits g θ).getD t 0)

/-- **The modules of the grade**: the distinct keys of its factors, in order. -/
def gMods : List (ℕ × ℕ) :=
  ((List.range (gLen g θ)).filter fun t =>
    !((List.range t).any fun t' => gKey g θ t' == gKey g θ t)).map (gKey g θ)

/-- The index of a key among the modules of the grade. -/
def gIdx (key : ℕ × ℕ) : ℕ :=
  ((List.range (gMods g θ).length).find? fun j => (gMods g θ).getD j (0, 0) == key).getD 0

/-- The coordinates of the module `μ` of level `ℓ`. -/
def selLv (key : ℕ × ℕ) : List ℕ :=
  (List.range (g.1.dims.getD key.1 0)).filter fun a => levAt lv key.1 a == key.2

/-- The dimensions of the modules of the grade. -/
def gDims : List ℕ := (gMods g θ).map fun key => (selLv g lv key).length

/-- The generator matrices of the modules of the grade: the diagonal blocks. -/
def gReps : List (List FMat) :=
  g.1.reps.map fun row => (gMods g θ).map fun key => compressM (row.getD key.1 []) (selLv g lv key)

/-- The factor `t` of the grade, relabelled. -/
def gFac (t : ℕ) : Factor :=
  ⟨gIdx g θ (gKey g θ t), ((gComp g θ).getD t (0, false, 0)).2.1,
    ((gComp g θ).getD t (0, false, 0)).2.2⟩

/-- The shape of the grade: one summand. -/
def gShape : TensorShape := [(List.range (gLen g θ)).map (gFac g θ)]

/-- The data of the factor `t` for the source fold: the new dimension, the selected coordinates
and the old dimension. -/
def gFacD (t : ℕ) : ℕ × List ℕ × ℕ :=
  ((selLv g lv (gKey g θ t)).length, selLv g lv (gKey g θ t),
    g.1.dims.getD ((gComp g θ).getD t (0, false, 0)).1 0)

/-- The dimension of the grade, capped. -/
def gDimC (cap : ℕ) : ℕ :=
  ((List.range (gLen g θ)).map (gFacD g lv θ)).foldl (fun a y => min (a * y.1) cap) 1

/-- **The source coordinates of the grade** in `Z`. -/
def gSrc : List ℕ :=
  (List.range (gDimC g lv θ (g.1.x.length + 1))).map fun k => (compAt g θ).2 +
    (((List.range (gLen g θ)).map (gFacD g lv θ)).reverse.foldl (srcStep (g.1.x.length + 1))
      (k, 0, 1)).2.1

/-- The coordinates outside `Z_{θ+1}`. -/
def gOut : List ℕ := outOf (kaps g lv) (θ + 1)

/-- The instance of the grade: the restriction to `Z_{θ+1}`, presented on the grade. -/
def gInst0 : QTMTInst :=
  projInst (corrCall g (gOut g lv θ)).1 (gDims g lv θ) (gReps g lv θ) (gShape g θ) (gSrc g lv θ)

/-- The instance of the grade, with bases of `N` and `P`. -/
def gInst : QTMTInst :=
  { gInst0 g lv θ with
    N := FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).N
    P := FpLA.spanBasis g.1.field.p (gInst0 g lv θ).x.length (gInst0 g lv θ).P }

/-- The bookkeeping of the grade, with `b` still to be computed: the kinds, blocks and parents of
the modules, the positions of the summand. -/
def gBook0 : Book :=
  ((gMods g θ).map (fun key => g.2.1.getD key.1 0), (gMods g θ).map (fun key => g.2.2.1.getD key.1 []),
    (gMods g θ).map (fun key => g.2.2.2.1.getD key.1 0), [g.2.2.2.2.1.getD (compAt g θ).1 []], 0,
    origDim g)

/-- **The call of the single grade** (R1(b)). -/
def gradeCall (r : ℕ) : CallSt :=
  (gInst g lv θ, ((gBook0 g θ).1, (gBook0 g θ).2.1, (gBook0 g θ).2.2.1, (gBook0 g θ).2.2.2.1,
    bnumC r (gInst g lv θ, gBook0 g θ), origDim g))

end Grade

/-! ### The algorithm -/

/-- **The algorithm of step R1(a)–(b)**: a basis of a term of the induced flag of `Q` strictly
between `P` and `N` (in the original coordinates), or `none` and the call of the single grade. -/
def findR1 (r : ℕ) (f : CallSt) : Option (List FVec) × CallSt :=
  (midθ (bcCall f (adData f)) (kaps (bcCall f (adData f)) (levsOf (adData f)))).elim
    (none, gradeCall (bcCall f (adData f)) (levsOf (adData f))
      ((jumpθ (bcCall f (adData f)) (kaps (bcCall f (adData f)) (levsOf (adData f)))).getD 0) r)
    fun θ => (some (backVecs f (adData f)
      (wOf (bcCall f (adData f)) (kaps (bcCall f (adData f)) (levsOf (adData f))) θ)), f)

end GroupIso.Deg2.R1
