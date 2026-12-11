import GroupIso.Deg2.R4.CoreGens
import GroupIso.Deg2.R4b.W5Split

/-!
# Step L2: the recognition of the classical factors of a core call

`quadratic:step-classical` (Step L2 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`: "The solver uses the parent call's diagonal identifications";
"On an isotypic factor `X ⊗_K M`, it acts on `X` and fixes `M`"), `thm:large-component` (4): natural coordinates of the classical factors) and `sec:deg2-classical`
(`def:explicit-classical-central-product`, `prop:deg2-classical`). Not a numbered environment.

Step L2 hands the classical solver the classical product `D` in natural coordinates. The call
state stores only the factor modules, so these coordinates are recomputed. This file defines the
output `RecOut` and the specification `RecSpec` of that recognition; the recognition itself,
`core_recognition`, is stated in `Deg2/R4b/W5Recog.lean` (proved with the algorithm of
`Deg2/W6R4/Alg.lean`), separately from the expansion of the tensor module and the permutation
presentation of `∏ G_i` (proved in `Deg2/R4b/W5Inst.lean` and `Deg2/R4b/W5Spec.lean`). The output
does not involve the tensor module, the subspaces `N, P` or the points of the call:

* an explicit central product `cp` of classical groups in the stable range, with `C = 1`;
* the distinct labels `(j, δ)` of the argument spaces of the classical instance (the natural
  module of the factor `j`, or its dual when `δ`), their `F_p`-dimensions and coordinate
  matrices (`ClassicalFactor.coordMap`);
* for every active factor module `U_i`, the labels of its pieces and a change of basis `E_i`
  (with its inverse) after which the classical product acts block-diagonally, with the action of
  the label on each piece;
* for every factor generator of `cp`, in factor order, the matrices of its action on the labelled
  argument spaces and the block-diagonal matrix of its image on the factor modules of the call.

The specification is `RecSpec`.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.Deg2.W3R4
  GroupIso.GroupIsoSec.CohomAlg Matrix Turing.MultiTapeTM

/-! ### The output of the recognition -/

/-- **The output of the recognition** of a classical core call. -/
structure RecOut where
  /-- The classical factors, with their forms and generators in natural coordinates (`C = 1`). -/
  cp : CentralProductPres
  /-- The labels `(j, δ)` of the argument spaces of the classical instance. -/
  labs : List (ℕ × Bool)
  /-- The `F_p`-dimension of the argument space of each label. -/
  ldims : List ℕ
  /-- The coordinate matrix (`ClassicalFactor.coordMap`) of the argument space of each label. -/
  lcoords : List FMat
  /-- For every factor module, the labels of its pieces (active modules). -/
  bl : List (List ℕ)
  /-- For every factor module, the change of basis `E_i` to the pieces. -/
  E : List FMat
  /-- For every factor module, the inverse of `E_i`. -/
  Einv : List FMat
  /-- For every factor generator `k` and label `a`, the matrix of its action on the argument space
  of `a`. -/
  Rg : List (List FMat)
  /-- For every factor generator, the block-diagonal matrix of its image on the factor modules. -/
  Xs : List FMat

namespace RecOut

/-- The tuple form. -/
abbrev Tuple : Type :=
  CentralProductPres × List (ℕ × Bool) × List ℕ × List FMat × List (List ℕ) × List FMat ×
    List FMat × List (List FMat) × List FMat

/-- Outputs as tuples. -/
def equivTuple : RecOut ≃ Tuple where
  toFun o := (o.cp, o.labs, o.ldims, o.lcoords, o.bl, o.E, o.Einv, o.Rg, o.Xs)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of the tuple form. -/
noncomputable abbrev encT : Tuple ↪ List Bool :=
  encPair CentralProductPres.enc (encPair (encList (encPair encUnary encBool))
    (encPair (encList encUnary) (encPair (encList QTMTInst.encFMat)
      (encPair (encList (encList encUnary)) (encPair (encList QTMTInst.encFMat)
        (encPair (encList QTMTInst.encFMat) (encPair (encList (encList QTMTInst.encFMat))
          (encList QTMTInst.encFMat))))))))

/-- The encoding of recognition outputs. -/
noncomputable def enc : RecOut ↪ List Bool := encOfEquiv equivTuple encT

end RecOut

/-! ### The specification -/

variable (R : RootPar)

/-- The label `a`, the dimension of its argument space and its coordinate matrix. -/
abbrev labOf (o : RecOut) (a : ℕ) : ℕ × Bool := o.labs.getD a (0, false)

/-- The `F_p`-dimension of the argument space of the label `a`. -/
abbrev ldimOf (o : RecOut) (a : ℕ) : ℕ := o.ldims.getD a 0

/-- The sizes of the pieces of the factor module `i`. -/
def pieceSizes (o : RecOut) (i : ℕ) : List ℕ := (o.bl.getD i []).map (ldimOf o)

/-- The number of factor generators of a central product. -/
def ngens (cp : CentralProductPres) : ℕ := (cp.factors.map fun F => F.gens.length).sum

/-- **The specification of `core_recognition`** (`transport:quadratic-terminal`, `thm:large-component`, `sec:deg2-classical`).
For a classical core call `φ` with output `o`:

* `cp` is a valid explicit central product in characteristic `p` in the stable range with no
  listed central tuples (`C = 1`);
* the labels are distinct, name factors of `cp`, and their argument spaces have the listed
  dimensions;
* each active factor module `U_i` is cut into pieces with the listed labels, whose dimensions sum
  to `dim U_i`; `E_i` and `E_i⁻¹` are mutually inverse;
* the listed matrices are well formed, one family per factor generator, and the budget of the
  call bounds `p^{Σ dim}` of the argument spaces and `p^{d}`, `d = Σ [K_i : F_p] n_i`;
* for every representation `ρ` of the call there are an injective homomorphism `π` from the cover
  `∏ G_i` onto the image of the group on the active factors, and representations `λ_a` of the
  cover on the argument spaces, such that the listed matrices of the factor generators are their
  images under `π` (block-diagonal on the factor modules) and under `λ_a`; `λ_a` is the natural
  (or dual) module of its factor in the listed coordinates (the form of
  `ClassicalQTMTInst.ActionOK`, without twist); and `E_i π(x) E_i⁻¹` is block-diagonal on the
  pieces of `U_i`, with the blocks `λ_a(x)` of their labels. -/
structure RecSpec (φ : CallSt) (o : RecOut) : Prop where
  cp : o.cp.Valid R.p
  stable : ∀ F ∈ o.cp.factors, F.Stable
  centre : o.cp.centre = []
  labs_nodup : o.labs.Nodup
  ldims_len : o.ldims.length = o.labs.length
  labs_fac : ∀ a < o.labs.length, (labOf o a).1 < o.cp.factors.length
  bl_lt : ∀ i < nmod φ, kindOf φ i = 0 → ∀ a ∈ o.bl.getD i [], a < o.labs.length
  bl_sum : ∀ i < nmod φ, kindOf φ i = 0 → (pieceSizes o i).sum = φ.1.d i
  E_wf : ∀ i < nmod φ, kindOf φ i = 0 →
    WellFormedMat R.p 1 (φ.1.d i) (φ.1.d i) (o.E.getD i []) ∧
      WellFormedMat R.p 1 (φ.1.d i) (φ.1.d i) (o.Einv.getD i [])
  E_inv : ∀ i < nmod φ, kindOf φ i = 0 →
    decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.E.getD i []) *
      decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.Einv.getD i []) = 1
  Rg_len : o.Rg.length = ngens o.cp
  Rg_wf : ∀ r ∈ o.Rg, r.length = o.labs.length ∧
    ∀ a < o.labs.length, WellFormedMat R.p 1 (ldimOf o a) (ldimOf o a) (r.getD a [])
  Xs_len : o.Xs.length = ngens o.cp
  Xs_wf : ∀ X ∈ o.Xs, WellFormedMat R.p 1 (dimSum φ.1.dims) (dimSum φ.1.dims) X
  budget_l : R.p ^ o.ldims.sum ≤ φ.1.budget
  budget_cp : R.p ^ o.cp.dim ≤ φ.1.budget
  lin : ∀ ρ, φ.1.RepOK (decFp R.p) ρ → ∃ (π : o.cp.Cover →* ActTgt R φ)
      (lam : (a : ℕ) → o.cp.Cover →* Matrix (Fin (ldimOf o a)) (Fin (ldimOf o a)) (ZMod R.p)),
    Function.Injective π ∧ π.range = (actImage φ R ρ).range ∧
    (∀ (j : o.cp.ι) (k : ℕ) (hk : k < (o.cp.factors[j]).gens.length)
        (g : ↥(o.cp.factors[j]).group),
      decMat (o.cp.factors[j]).field.dec (o.cp.factors[j]).n (o.cp.factors[j]).n
          ((o.cp.factors[j]).gens[k]) = g.1.1 →
        decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims)
            (o.Xs.getD (o.cp.genOffset j + k) []) =
          bdMat R.p φ.1 (actFam R φ (π (Pi.mulSingle j g))) ∧
        ∀ a < o.labs.length, decMat (decFp R.p) (ldimOf o a) (ldimOf o a)
            ((o.Rg.getD (o.cp.genOffset j + k) []).getD a []) = lam a (Pi.mulSingle j g)) ∧
    (∀ a < o.labs.length, ∃ j : o.cp.ι, (labOf o a).1 = j ∧
      Function.Bijective ((o.cp.factors[j]).coordMap (o.lcoords.getD a []) :
        (Fin (ldimOf o a) → ZMod R.p) → Fin (o.cp.factors[j]).n → (o.cp.factors[j]).K) ∧
      ∀ (x : o.cp.Cover) (v : Fin (ldimOf o a) → ZMod R.p),
        (o.cp.factors[j]).coordMap (o.lcoords.getD a []) ((lam a x).mulVec v) =
          (natActD o.cp j (labOf o a).2 x).mulVec
            ((o.cp.factors[j]).coordMap (o.lcoords.getD a []) v)) ∧
    ∀ i < nmod φ, kindOf φ i = 0 → ∀ x : o.cp.Cover,
      BlockDiagMV (pieceSizes o i)
        (decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.E.getD i []) * actFam R φ (π x) i *
          decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (o.Einv.getD i []))
        (fun t u v => mv (lam ((o.bl.getD i []).getD t 0) x) u v)

end GroupIso.W5R4
