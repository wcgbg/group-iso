import GroupIso.ThreeTensor.Alg.Interface

/-!
# The comparison on the semisimple head, in the cover

The paragraph "Completing the equation on `M`" of the proof of `thm:deg3` (`tensor:completing-equation-m`)
works, for one coset representative `a`, in the specified product cover `Ĥ` of `D`
(`tensor:completing-equation-m`): the action of `Ĥ` on `M = N/N_U` and its cocycle are pulled back
through `κ : Ĥ → H_D`, and the target is pulled back by `α_{a⁻¹}`. This file states that
comparison as a problem of its own, `HeadInst`: a degree-3 quotient tensor module transporter
instance `base` whose group is the cover `Ĥ`, with `P = N_U` (so `M = N/P`), together with the
natural modules `X_k` of `D` as representations of `Ĥ`.

* `HeadInst.Valid`: the guarantees of the local call, in the cover (`thm:deg3`, `tensor:completing-equation-m`): `M` is a semisimple `Ĥ`-module; the kernel of `Ĥ` on the natural
  modules (the covering kernel together with the elements mapping to `D = 1`) acts trivially on
  `M` and has zero cocycle there; the natural modules are those of an explicit central product of
  classical groups in the stable range; restricted to `Ĥ`, the tensor module is a direct sum of
  fixed copies of tensor products of at most three natural or dual factors; and
  `p^{Σ dim X_k} ≤ budget`.
* `HeadInst.NonTrivial`: `D ≠ 1`, i.e. some element of `Ĥ` acts nontrivially on some natural
  module.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso Matrix

/-- **The comparison on the semisimple head, in the cover** (`tensor:completing-equation-m`): the instance
`base` (group `Ĥ`, the comparison on `M = N/P`), and the natural modules `X_k = F_p^{natDims[k]}`
of `D`, with `natReps[j][k]` the matrix of the generator `base.gens[j]` on `X_k`. -/
structure HeadInst where
  base : QTMTInst
  natDims : List ℕ
  natReps : List (List FMat)

namespace HeadInst

/-- Instances as triples. -/
def equivTriple : HeadInst ≃ QTMTInst × List ℕ × List (List FMat) where
  toFun y := (y.base, y.natDims, y.natReps)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : HeadInst ↪ List Bool :=
  encOfEquiv equivTriple
    (encPair QTMTInst.enc (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))))

variable (y : HeadInst)

/-- The prime. -/
abbrev p : ℕ := y.base.field.p

/-- The dimension of the natural module `X_k`. -/
def nd (k : ℕ) : ℕ := y.natDims.getD k 0

/-- Representations of `Ĥ` on the natural modules with the listed matrices on the generators. -/
def NatRepOK
    (ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)) : Prop :=
  ∀ k < y.natDims.length,
    HomOnGens y.base.gens
      (y.natReps.map fun r => decMat (decFp y.p) (y.nd k) (y.nd k) (r.getD k [])) (ρN k)

/-- The joint action of `Ĥ` on the natural modules is the natural action of the explicit central
product `cp`, as in `Alg.LocInst.ClassicalOK`: `X_k` is, up to an `F_p`-isomorphism `e_k`, the
natural module of the factor `fac k` or its dual, and `Ĥ` and `∏ G_i` induce the same
transformations of `⊕_k X_k`. -/
def ClassicalOK (ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p))
    (cp : Deg2.CentralProductPres) : Prop :=
  ∃ (fac : Fin y.natDims.length → cp.ι) (dual : Fin y.natDims.length → Bool)
    (e : ∀ k : Fin y.natDims.length,
      (Fin (y.nd k) → ZMod y.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)),
    (∀ x : cp.Cover, ∃ g : y.base.H, ∀ k : Fin y.natDims.length, ∀ v,
      e k ((ρN k g).mulVec v) = (Alg.LocInst.natAct cp (fac k) (dual k) x).mulVec (e k v)) ∧
    ∀ g : y.base.H, ∃ x : cp.Cover, ∀ k : Fin y.natDims.length, ∀ v,
      e k ((ρN k g).mulVec v) = (Alg.LocInst.natAct cp (fac k) (dual k) x).mulVec (e k v)

/-- The tensor module `Z` of `base` is isomorphic, as a representation of `Ĥ`, to the tensor
module `natShape` over the natural modules. -/
def FixedCopiesOK (natShape : TensorShape)
    (ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p))
    (ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)) : Prop :=
  ∃ Φ : (Fin y.base.D → ZMod y.p) ≃ₗ[ZMod y.p] (Fin (shapeDim y.nd natShape) → ZMod y.p),
    ∀ (g : y.base.H) (v : Fin y.base.D → ZMod y.p),
      Φ ((y.base.L ρ g).mulVec v) = (shapeMat y.p y.nd (fun k => ρN k g) natShape).mulVec (Φ v)

/-- **The guarantees of the comparison on `M`, in the cover** (`thm:deg3`, `tensor:completing-equation-m`). -/
structure Valid : Prop where
  /-- The comparison on `M = N/P` is a valid degree-3 instance over `F_p` with group `Ĥ`. -/
  base : y.base.ValidFp 3
  natReps_len : y.natReps.length = y.base.gens.length
  natReps_wf : ∀ r ∈ y.natReps, r.length = y.natDims.length ∧
    ∀ k < y.natDims.length, WellFormedMat y.p 1 (y.nd k) (y.nd k) (r.getD k [])
  natRep : ∃ ρN, y.NatRepOK ρN
  /-- The natural modules come from an explicit central product of classical groups in the
  stable range (`tensor:removing-translations-action-kernel`, `tensor:cubic-targets-semisimple-comparison`). -/
  classical : ∃ cp : Deg2.CentralProductPres, cp.Valid y.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
    ∀ ρN, y.NatRepOK ρN → y.ClassicalOK ρN cp
  /-- Fixed copies of tensor products of at most three natural or dual factors (`thm:deg3`). -/
  fixedCopies : ∃ natShape : TensorShape, natShape.degree ≤ 3 ∧
    (∀ c ∈ natShape, ∀ f ∈ c, f.idx < y.natDims.length) ∧
    ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → y.FixedCopiesOK natShape ρ ρN
  /-- `M = N/P` is a semisimple `Ĥ`-module (`tensor:removing-translations-action-kernel`). -/
  semisimple : ∀ ρ, y.base.RepOK (decFp y.p) ρ →
    ∀ W : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p), y.base.Psp (decFp y.p) ≤ W →
      W ≤ y.base.Nsp (decFp y.p) → (∀ h, W.map (Matrix.toLin' (y.base.L ρ h)) ≤ W) →
      ∃ W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p), y.base.Psp (decFp y.p) ≤ W' ∧
        W' ≤ y.base.Nsp (decFp y.p) ∧ (∀ h, W'.map (Matrix.toLin' (y.base.L ρ h)) ≤ W') ∧
        W ⊓ W' = y.base.Psp (decFp y.p) ∧ W ⊔ W' = y.base.Nsp (decFp y.p)
  /-- The elements of `Ĥ` acting trivially on every natural module act trivially on `M` and have
  zero cocycle there (`tensor:completing-equation-m`): the action and the cocycle on `M` descend to the
  image `D` of `Ĥ` on the natural modules. -/
  kernel : ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ g : y.base.H,
    (∀ k < y.natDims.length, ρN k g = 1) →
      (∀ v ∈ y.base.Nsp (decFp y.p), (y.base.L ρ g).mulVec v - v ∈ y.base.Psp (decFp y.p)) ∧
        ∀ ch, y.base.CocycleOK (decFp y.p) ρ ch → ch g ∈ y.base.Psp (decFp y.p)
  /-- The natural modules have total dimension `O(d)`: `p^{Σ dim X_k} ≤ budget`. -/
  natBudget : y.p ^ y.natDims.sum ≤ y.base.budget

/-- `D ≠ 1`: some element of `Ĥ` acts nontrivially on some natural module. -/
def NonTrivial : Prop :=
  ∃ ρN, y.NatRepOK ρN ∧ ∃ k < y.natDims.length, ∃ g : y.base.H, ρN k g ≠ 1

end HeadInst

open ComputableInPolyTime in
theorem headTriple_polyTime : ComputableInPolyTime HeadInst.equivTriple HeadInst.enc
    (encPair QTMTInst.enc (encPair (encList encUnary) (encList (encList QTMTInst.encFMat)))) :=
  of_eq fun _ => rfl

open ComputableInPolyTime in
theorem headBase_polyTime : ComputableInPolyTime (fun y : HeadInst => y.base) HeadInst.enc
    QTMTInst.enc :=
  (fst _ _).comp headTriple_polyTime

end GroupIso.ThreeTensor.Alg3
