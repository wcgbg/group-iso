import GroupIso.ThreeTensor.Alg4.LowPolyTime

/-!
# `cubic:low-presentation` in general: the instance and the algorithm

`tensor:cubic-targets-semisimple-comparison` (`cubic:low-presentation`), outside the head setting. The input
(`LPInst`) is an explicitly given degree-at-most-two tensor module `W₂` (Definition
`def:QTMT-deg2`, `cubic:low-presentation`: the original spaces, here the natural modules `X_k` of
dimensions `natDims`, the matrices `natReps[j][k]` of the generator `j` of `D` on `X_k`, and the
tensor shape `shape` of `W₂` in tuple form, with its dimension `s`) and an explicit
`F_p D`-module `M = F_p^m` (the matrices `mReps[j]` of the generators). The prime `p` and the
dimensions `s`, `m` are written in unary: the paper's bound is polynomial in the explicit module
dimensions and the input length (`cubic:low-presentation`), and over `F_p` the arithmetic of the
toolkit is polynomial in `p` (the instances of the paper carry a budget `≥ p^d`, conventions.md).

The algorithm (`gAlg`) is the one of the head setting (`Alg4.lowPres`, `cubic:low-presentation`), on
`W₂ ⊕ M` instead of `W₂ ⊕ Z`, with `N₂ = M` and `P = 0`:

* `gGen`: the block matrices `diag(ρ_{W₂}(g), ρ_M(g))` of the generators;
* `envBasis` of them: a basis of the simultaneous enveloping algebra `A` (matrix-span closure,
  `cubic:low-presentation`);
* `U = spanBasis` of the unit vectors: a basis `m_1, …, m_r` of `M`;
* the presentation (`gStage`): `W' = W₂^{⊕ r s}` (`repT`, the copies of the shape), `N' = ι(A^r)`,
  `P' = ι(ker ψ)`, and the matrix of `Θ : M → W'`, `Θ v = ι((x_j · v) 1)_j`.

`gAlg_polyTime`: it runs in polynomial time (`gAlg = gStage ∘ gParams`).
-/

namespace GroupIso.F4Cubic

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3 GroupIso.ThreeTensor.Alg4

/-- **An instance of `cubic:low-presentation`**: the prime `p`; the
natural modules (`natDims`) and the matrices `natReps[j][k]` of the generator `j` of `D` on the
natural module `k`; the shape of `W₂` (components of at most two natural or dual factors, in tuple
form) and its dimension `s`; the dimension `m` of `M = F_p^m` and the matrices `mReps[j]` of the
generators on `M`. -/
structure LPInst where
  p : ℕ
  natDims : List ℕ
  natReps : List (List FMat)
  shape : List (List (ℕ × Bool × ℕ))
  s : ℕ
  m : ℕ
  mReps : List FMat

namespace LPInst

/-- The tuple form of instances. -/
abbrev Tuple : Type :=
  ℕ × List ℕ × List (List FMat) × List (List (ℕ × Bool × ℕ)) × ℕ × ℕ × List FMat

/-- Instances as tuples. -/
def equivTuple : LPInst ≃ Tuple where
  toFun x := (x.p, x.natDims, x.natReps, x.shape, x.s, x.m, x.mReps)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples: `p`, the dimensions `natDims`, `s` and `m` in unary. -/
noncomputable abbrev encT : Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
    (encPair encShapeT (encPair encUnary (encPair encUnary (encList encFMat))))))

/-- The encoding of instances. -/
noncomputable def enc : LPInst ↪ List Bool := encOfEquiv equivTuple encT

/-- The dimension of the natural module `k`. -/
abbrev nd (x : LPInst) (k : ℕ) : ℕ := x.natDims.getD k 0

end LPInst

theorem lpTuple_polyTime : ComputableInPolyTime LPInst.equivTuple LPInst.enc LPInst.encT :=
  of_eq fun _ => rfl

/-! ### The algorithm -/

/-- `c` copies of a shape. -/
def repT (sh : List (List (ℕ × Bool × ℕ))) (c : ℕ) : List (List (ℕ × Bool × ℕ)) :=
  (List.range c).flatMap fun _ => sh

/-- The unit vectors of `F_p^m`. -/
def unitVs (m : ℕ) : List FVec := (List.range m).map (unitV m)

/-- The block matrix `diag(ρ_{W₂}(g), ρ_M(g))` of the generator `g = gens[j]`, for
`dim W₂ = s` (from the tuple `(p, natDims, natReps, shape, s, m, mReps)`). -/
def gGenT (t : LPInst.Tuple) (j : ℕ) : FMat :=
  blockP t.1 t.2.2.2.2.1 t.2.2.2.2.2.1
    (lMat (t.1, t.2.1, t.2.2.2.2.1, untwistT t.2.2.2.1) (rdGen t.1 t.2.1 t.2.2.1 j))
    (t.2.2.2.2.2.2.getD j [])

/-- The block matrices of the generators. -/
def gGensT (t : LPInst.Tuple) : List FMat :=
  (List.range t.2.2.2.2.2.2.length).map (gGenT t)

/-- The parameters `(p, shape, s, m, AB, U)` of the last stage: `AB` a basis of the enveloping
algebra on `W₂ ⊕ M`, `U` a basis of `M`. -/
abbrev GParT : Type := ℕ × List (List (ℕ × Bool × ℕ)) × ℕ × ℕ × List FMat × List FVec

/-- The encoding of the parameters. -/
noncomputable abbrev encGParT : GParT ↪ List Bool :=
  encPair encUnary (encPair encShapeT (encPair encUnary (encPair encUnary
    (encPair (encList encFMat) (encList encFVec)))))

/-- **The last stage** (`cubic:low-presentation`): `W' = W₂^{⊕ r s}` (`r = |U|`), spanning vectors of
`N' = ι(A^r)` and `P' = ι(ker ψ)` (the coefficient vectors `γ` with `ψ(γ) = 0`, `P = 0`), and
the matrix of `Θ`. -/
def gStage (t : GParT) : PresOut :=
  (repT t.2.1 (t.2.2.2.2.2.length * t.2.2.1),
    nVecs t.1 t.2.2.1 t.2.2.2.2.2.length t.2.2.2.2.1,
    pVecs t.1 t.2.2.1 t.2.2.2.2.2.length t.2.2.2.2.1
      (kerS t.1 t.2.2.2.1 [] (cvecs t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)),
    thetaM t.1 t.2.2.1 t.2.2.2.2.2.length t.2.2.2.1 (lamM t.1 t.2.2.2.1 t.2.2.2.2.2))

/-- The parameters of the last stage, for a given dimension `s` of `W₂`. -/
def gParamsS (t : LPInst.Tuple) (s : ℕ) : GParT :=
  (t.1, t.2.2.2.1, s, t.2.2.2.2.2.1,
    envBasis t.1 (s + t.2.2.2.2.2.1)
      (gGensT (t.1, t.2.1, t.2.2.1, t.2.2.2.1, s, t.2.2.2.2.2.1, t.2.2.2.2.2.2)),
    FpLA.spanBasis t.1 t.2.2.2.2.2.1 (unitVs t.2.2.2.2.2.1))

/-- The parameters of the last stage, with the listed dimension `s`. -/
def gParams (t : LPInst.Tuple) : GParT := gParamsS t t.2.2.2.2.1

/-- **The construction of `cubic:low-presentation`**. -/
def gAlg (x : LPInst) : PresOut := gStage (gParams (LPInst.equivTuple x))

/-! ### Polynomial time -/

theorem repT_polyTime : ComputableInPolyTime
    (fun x : List (List (ℕ × Bool × ℕ)) × ℕ => repT x.1 x.2)
    (encPair encShapeT encUnary) encShapeT := by
  unfold repT
  polytime

@[fun_prop]
theorem repT_polyTime' {γ : Type} {enc : γ ↪ List Bool} {sh : γ → List (List (ℕ × Bool × ℕ))}
    {c : γ → ℕ} (hsh : ComputableInPolyTime sh enc encShapeT)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => repT (sh x) (c x)) enc encShapeT :=
  repT_polyTime.comp (g := fun x => (sh x, c x)) (hsh.prod hc)

theorem unitVs_polyTime : ComputableInPolyTime unitVs encUnary (encList encFVec) := by
  unfold unitVs
  polytime

theorem gStage_polyTime : ComputableInPolyTime gStage encGParT encPresOut := by
  unfold gStage
  polytime

theorem gGensT_polyTime : ComputableInPolyTime gGensT LPInst.encT (encList encFMat) := by
  unfold gGensT gGenT untwistT
  polytime

theorem gParams_polyTime : ComputableInPolyTime gParams LPInst.encT encGParT := by
  have hp : ComputableInPolyTime (fun t : LPInst.Tuple => t.1) LPInst.encT encUnary := by
    polytime
  have hsm : ComputableInPolyTime (fun t : LPInst.Tuple => t.2.2.2.2.1 + t.2.2.2.2.2.1)
      LPInst.encT encUnary := by polytime
  have hAB := envBasis_polyTime.comp (g := fun t : LPInst.Tuple =>
      (t.1, t.2.2.2.2.1 + t.2.2.2.2.2.1, gGensT t)) (hp.prod (hsm.prod gGensT_polyTime))
  have hu := unitVs_polyTime
  have hU : ComputableInPolyTime (fun t : LPInst.Tuple =>
      FpLA.spanBasis t.1 t.2.2.2.2.2.1 (unitVs t.2.2.2.2.2.1)) LPInst.encT (encList encFVec) := by
    polytime
  have hsh : ComputableInPolyTime (fun t : LPInst.Tuple => t.2.2.2.1) LPInst.encT encShapeT := by
    polytime
  have hs : ComputableInPolyTime (fun t : LPInst.Tuple => t.2.2.2.2.1) LPInst.encT encUnary := by
    polytime
  have hm : ComputableInPolyTime (fun t : LPInst.Tuple => t.2.2.2.2.2.1) LPInst.encT encUnary := by
    polytime
  exact hp.prod (hsh.prod (hs.prod (hm.prod (hAB.prod hU))))

/-- **The construction runs in polynomial time.** -/
theorem gAlg_polyTime : ComputableInPolyTime gAlg LPInst.enc encPresOut :=
  (gStage_polyTime.comp gParams_polyTime).comp lpTuple_polyTime

end GroupIso.F4Cubic
