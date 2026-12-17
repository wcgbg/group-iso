import GroupIso.ThreeTensor.Alg3.HeadInst
import GroupIso.ThreeTensor.Alg2.Fibre

/-!
# Quadratic presentations of low-degree subquotients (`cubic:low-presentation`)

`tensor:completing-equation-m`, `tensor:cubic-targets-semisimple-comparison`. For a comparison on the semisimple head (`HeadInst`) and an
`Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N`:

* `LowOK`: `M₂ = N₂/P` is of degree at most two: for some degree-≤2 tensor module `W₂` on the
  natural modules, every element of the group algebra `F_p Ĥ` annihilating `W₂` annihilates
  `M₂`. This is the hypothesis of `cubic:low-presentation` as its construction uses it (the
  action on `M₂` factors through the enveloping algebra of `W₂`).
* `PresOK`: a presentation of `M₂` inside a degree-≤2 tensor module `W'` on the natural modules:
  subspaces `P' ≤ N' ≤ W'` invariant under `Ĥ` and a linear map `Θ : Z → W'` that maps `N₂` into
  `N'`, is `Ĥ`-equivariant on `N₂` modulo `P'`, and satisfies `Θ v ∈ P' ↔ v ∈ P` on `N₂` (so `Θ`
  induces an equivariant embedding `M₂ ↪ N'/P'`).
* `cubic_low_presentation_alg`: the construction of `cubic:low-presentation` computes such a
  presentation in polynomial time. The statement is in `ThreeTensor/Alg4/LowMain.lean` (its proof
  uses the files of `ThreeTensor/Alg4/`, which import this file).
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso Matrix

/-- **`M₂ = N₂/P` is of degree at most two** (`tensor:completing-equation-m`, `tensor:cubic-targets-semisimple-comparison`): for some
degree-≤2 tensor module `W₂` on the natural modules (a direct sum of tensor products of at most
two natural or dual modules), every element of the group algebra `F_p Ĥ` annihilating `W₂`
annihilates `N₂/P`. This holds when `N₂/P` is semisimple and all its simple types occur as
composition factors of `W₂` (the types `𝓛₂` of `cubic:detection`, `tensor:cubic-targets-semisimple-comparison`), and
it is what the construction of `cubic:low-presentation` uses: the action on `N₂/P` factors
through the enveloping algebra of `W₂`. -/
def LowOK (y : HeadInst) (N₂ : List FVec) : Prop :=
  ∃ shape₂ : TensorShape, shape₂.degree ≤ 2 ∧ (∀ c ∈ shape₂, ∀ f ∈ c, f.idx < y.natDims.length) ∧
    ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ c : y.base.H →₀ ZMod y.p,
      (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) shape₂) = 0 →
      ∀ v ∈ Alg.NUsp y.base N₂,
        (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p)

/-- A presentation: the tensor shape of `W'` (in tuple form), spanning vectors of `N'` and `P'`,
and the matrix of `Θ : Z → W'`. -/
abbrev PresOut : Type := List (List (ℕ × Bool × ℕ)) × List FVec × List FVec × FMat

/-- The encoding of presentations. -/
noncomputable abbrev encPresOut : PresOut ↪ List Bool :=
  encPair MTC.Alg.encShapeT (encPair (encList QTMTInst.encFVec)
    (encPair (encList QTMTInst.encFVec) QTMTInst.encFMat))

/-- The tensor shape of a tuple. -/
def shapeOfT (t : List (List (ℕ × Bool × ℕ))) : TensorShape :=
  t.map (List.map fun f => ⟨f.1, f.2.1, f.2.2⟩)

/-- **A quadratic presentation of `M₂ = N₂/P`** (`tensor:cubic-targets-semisimple-comparison`): `W'` is a tensor module of
degree at most two on the natural modules; `P' ≤ N' ≤ W'` are invariant under `Ĥ`; the matrix
`Θ` maps `N₂` into `N'`, satisfies `Θ v ∈ P' ↔ v ∈ P` for `v ∈ N₂`, and is `Ĥ`-equivariant on
`N₂` modulo `P'`. -/
structure PresOK (y : HeadInst) (N₂ : List FVec) (pr : PresOut) : Prop where
  degree : (shapeOfT pr.1).degree ≤ 2
  factors : ∀ c ∈ shapeOfT pr.1, ∀ f ∈ c, f.idx < y.natDims.length
  vecs_wf : ∀ v ∈ pr.2.1 ++ pr.2.2.1,
    WellFormedVec y.p 1 (shapeDim y.nd (shapeOfT pr.1)) v
  theta_wf : WellFormedMat y.p 1 (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2
  P_le : spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1 ≤
    spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1
  maps : ∀ v ∈ Alg.NUsp y.base N₂,
    (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec v ∈
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1
  ker : ∀ v ∈ Alg.NUsp y.base N₂,
    (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec v ∈
        spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1 ↔
      v ∈ y.base.Psp (decFp y.p)
  equivariant : ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ g : y.base.H,
    ∀ v ∈ Alg.NUsp y.base N₂,
      (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
          ((y.base.L ρ g).mulVec v) -
        (shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1)).mulVec
          ((decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec v) ∈
        spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1
  invariant : ∀ ρN, y.NatRepOK ρN → ∀ g : y.base.H,
    (spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1).map
        (Matrix.toLin' (shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1))) ≤
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1 ∧
    (spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1).map
        (Matrix.toLin' (shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1))) ≤
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1

end GroupIso.ThreeTensor.Alg3
