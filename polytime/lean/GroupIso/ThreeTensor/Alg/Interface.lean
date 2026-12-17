import GroupIso.ThreeTensor.Alg.Perm
import GroupIso.ThreeTensor.Alg.PairingInst
import GroupIso.Deg2.Problem
import GroupIso.Deg2.Classical

/-!
# The degree-3 transporter: the recursive template and its local step

The proof of `thm:deg3` runs the recursive template of
`transport:tree-general` with three positions, and supplies its local step. This
file states the interface between the two, in the terms of the paper:

* `SolvesDeg3 C`: some polynomial-time algorithm solves every valid degree-3 instance
  (`QTMTInst.ValidFp 3`, i.e. `def:QTMT-deg3`) satisfying `C`.
* `LocInst`: the data of a local call of the template (`thm:deg3`): the current call, as a
  `QTMTInst` in the caller's presentation, together with the output of `transport:joint-core`
  (`transport:joint-core`) — generators of the action kernel `R₀ = ker θ`, of the full preimage `H_D` of the
  classical subgroup `D`, and coset representatives of `H_D` in `H` — and the natural modules of
  `D`, as representations of a permutation group `Ĥ` that covers `H_D / R₀` (the specified
  product cover of `tensor:completing-equation-m`; `Ĥ = H_D` when the natural modules descend).
* `LocInst.Valid`: the guarantees of the template at a local call (`thm:deg3`):
  `R₀ ⊴ H` acts trivially, `H_D ⊴ H` with the listed transversal, `κ(Ĥ) R₀ = H_D`, the elements
  of `Ĥ` acting trivially on the natural modules map into `R₀` (the covering kernel, `tensor:completing-equation-m`), the natural modules are the natural or dual modules of an explicit central product
  of classical groups in the stable range, and, restricted to `Ĥ`, the tensor module is a direct
  sum of fixed copies of tensor products of at most three natural or dual factors.
* `LocOut`, `LocSpec`: the local step either returns the complete answer, or a witness `w` and one
  remaining affine fibre `F` in the caller's presentation, of smaller dimension, with
  `Trans = w · Trans_F` (`transport:tree-general`, `thm:deg3`). `FibreOK` collects the conditions on
  `F`, including the uniform size bounds the recursion needs (`tensor:cost-and-data-size`).

The two outer steps of the proof of `thm:deg3` are `deg3_dim_zero`, the case `d = 0`
(`thm:deg3`; proved in `ThreeTensor/Alg2/DimZero.lean`, stated in
`ThreeTensor/Alg2/Steps.lean`), and `deg3_recursion` (in `Alg/Recursion.lean`):
`transport:tree-general` with three positions, as a polynomial-time reduction of the case `d > 0`
to the local step.

`PairingSolver` and `Deg2Solver` abbreviate the statements of `cubic:pairing-transport` and
`thm:deg2`, which the local step consumes.
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM GroupIso Matrix

/-- Some polynomial-time algorithm computes the complete transporter of every valid degree-3
instance (`def:QTMT-deg3`) satisfying `C`. -/
def SolvesDeg3 (C : QTMTInst → Prop) : Prop :=
  ∃ alg : QTMTInst → TransOut, ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
    ∀ I : QTMTInst, I.ValidFp 3 → C I → I.SpecFp (alg I)

/-- The statement of `cubic:pairing-transport` (`GroupIso.ThreeTensor.cubic_pairing_transport`). -/
def PairingSolver : Prop :=
  ∃ alg : PairingInst → TransOut, ComputableInPolyTime alg PairingInst.enc QTMTInst.encOut ∧
    ∀ I : PairingInst, I.Valid → I.base.SpecFp (alg I)

/-- The statement of `thm:deg2` (`GroupIso.Deg2.thm_deg2`). -/
def Deg2Solver : Prop :=
  ∃ alg : QTMTInst → TransOut, ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
    ∀ I : QTMTInst, Deg2.def_QTMT_deg2 I → I.SpecFp (alg I)

/-! ## The data of a local call -/

/-- The data of a local call of the template (`thm:deg3`), with the output of
`transport:joint-core`:

* `base`: the current call `D(t, H; …; N, P, c; x, y)` as a `QTMTInst` in the caller's
  presentation (all argument spaces, including the auxiliary modules, are among its `dims`);
* `kerGens`: generators of the kernel `R₀` of the joint action `θ : H ↠ J`;
* `dGens`: generators of the full preimage `H_D ≤ H` of the classical subgroup `D ⊴ J`;
* `reps`: lifts to `H` of coset representatives of `D` in `J`;
* `cm`, `cGens`: the cover `Ĥ = ⟨cGens⟩ ≤ Sym(cm)` on which the natural modules are defined;
* `cImg`: the images `κ(s) ∈ H_D` of its generators;
* `natDims`, `natReps`: the natural modules `X_k = F_p^{natDims[k]}` of `D` (natural or dual
  modules of the classical factors, over `F_p`), with `natReps[j][k]` the matrix of `cGens[j]`. -/
structure LocInst where
  base : QTMTInst
  kerGens : List (List ℕ)
  dGens : List (List ℕ)
  reps : List (List ℕ)
  cm : ℕ
  cGens : List (List ℕ)
  cImg : List (List ℕ)
  natDims : List ℕ
  natReps : List (List FMat)

namespace LocInst

/-- The flat tuple form of a local call. -/
abbrev Tuple : Type :=
  QTMTInst × List (List ℕ) × List (List ℕ) × List (List ℕ) × ℕ × List (List ℕ) ×
    List (List ℕ) × List ℕ × List (List FMat)

/-- Local calls as tuples. -/
def equivTuple : LocInst ≃ Tuple where
  toFun J := (J.base, J.kerGens, J.dGens, J.reps, J.cm, J.cGens, J.cImg, J.natDims, J.natReps)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of local calls. -/
noncomputable def enc : LocInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair QTMTInst.enc (encPair encPermLs (encPair encPermLs (encPair encPermLs
      (encPair encUnary (encPair encPermLs (encPair encPermLs (encPair (encList encUnary)
        (encList (encList QTMTInst.encFMat))))))))))

variable (J : LocInst)

/-- The prime. -/
abbrev p : ℕ := J.base.field.p

/-- The kernel `R₀ = ker θ`. -/
def R0 : Subgroup (Equiv.Perm (Fin J.base.m)) := genGroup J.base.m J.kerGens

/-- The full preimage `H_D` of the classical subgroup. -/
def HD : Subgroup (Equiv.Perm (Fin J.base.m)) := genGroup J.base.m J.dGens

/-- The cover `Ĥ`. -/
abbrev Hc : Subgroup (Equiv.Perm (Fin J.cm)) := genGroup J.cm J.cGens

/-- The dimension of the natural module `X_k`. -/
def nd (k : ℕ) : ℕ := J.natDims.getD k 0

/-- `κ : Ĥ → Sym(m)` takes the listed values `cImg` on the generators of `Ĥ`. -/
def CoverOK (κ : J.Hc →* Equiv.Perm (Fin J.base.m)) : Prop :=
  HomOnGens J.cGens (J.cImg.map (decPerm J.base.m)) κ

/-- Representations of `Ĥ` on the natural modules with the listed matrices on the generators. -/
def NatRepOK (ρN : (k : ℕ) → J.Hc →* Matrix (Fin (J.nd k)) (Fin (J.nd k)) (ZMod J.p)) : Prop :=
  ∀ k < J.natDims.length,
    HomOnGens J.cGens (J.natReps.map fun r => decMat (decFp J.p) (J.nd k) (J.nd k) (r.getD k []))
      (ρN k)

/-- The action of `x ∈ ∏ G_i` on the natural module of the factor `j` (`dual = false`) or on its
dual (`dual = true`), as in `Deg2.ClassicalQTMTInst.ActionOK`. -/
noncomputable def natAct (cp : Deg2.CentralProductPres) (j : cp.ι) (dual : Bool) (x : cp.Cover) :
    Matrix (Fin (cp.factors[j]).n) (Fin (cp.factors[j]).n) (cp.factors[j]).K :=
  if dual then Matrix.transpose ((x j).1⁻¹).1 else (x j).1.1

/-- The joint action of `Ĥ` on the natural modules is the natural action of the explicit central
product `cp`: `X_k` is, up to an `F_p`-isomorphism `e_k`, the natural module of the factor
`fac k` or its dual, and `Ĥ` and `∏ G_i` induce the same transformations of `⊕_k X_k`. Frobenius
twists of natural modules are `F_p`-isomorphic to them (by the coordinatewise Frobenius), so the
recorded twisted-natural factors of `thm:deg3` are included. The case `D = 1` (no factors, no
natural modules) is allowed (`tensor:completing-equation-m`). -/
def ClassicalOK (ρN : (k : ℕ) → J.Hc →* Matrix (Fin (J.nd k)) (Fin (J.nd k)) (ZMod J.p))
    (cp : Deg2.CentralProductPres) : Prop :=
  ∃ (fac : Fin J.natDims.length → cp.ι) (dual : Fin J.natDims.length → Bool)
    (e : ∀ k : Fin J.natDims.length,
      (Fin (J.nd k) → ZMod J.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)),
    (∀ x : cp.Cover, ∃ g : J.Hc, ∀ k : Fin J.natDims.length, ∀ v,
      e k ((ρN k g).mulVec v) = (natAct cp (fac k) (dual k) x).mulVec (e k v)) ∧
    ∀ g : J.Hc, ∃ x : cp.Cover, ∀ k : Fin J.natDims.length, ∀ v,
      e k ((ρN k g).mulVec v) = (natAct cp (fac k) (dual k) x).mulVec (e k v)

/-- Restricted to `Ĥ` (acting through `κ`), the tensor module `Z` of the current call is
isomorphic to the tensor module `natShape` over the natural modules: a direct sum of fixed copies
of tensor products of at most three natural or dual factors (`thm:deg3`). -/
def FixedCopiesOK (natShape : TensorShape) (ρ : (i : ℕ) → J.base.H →* Matrix (Fin (J.base.d i))
      (Fin (J.base.d i)) (ZMod J.p))
    (ρN : (k : ℕ) → J.Hc →* Matrix (Fin (J.nd k)) (Fin (J.nd k)) (ZMod J.p))
    (κ : J.Hc →* Equiv.Perm (Fin J.base.m)) : Prop :=
  ∃ Φ : (Fin J.base.D → ZMod J.p) ≃ₗ[ZMod J.p] (Fin (shapeDim J.nd natShape) → ZMod J.p),
    ∀ (g : J.Hc) (h : J.base.H), h.1 = κ g → ∀ v,
      Φ ((J.base.L ρ h).mulVec v) = (shapeMat J.p J.nd (fun k => ρN k g) natShape).mulVec (Φ v)

/-- **The guarantees of the template at a local call** (`thm:deg3`, `sec:deg2`). -/
structure Valid : Prop where
  /-- The current call is a valid degree-3 instance. -/
  base : J.base.ValidFp 3
  perms : PermsOK J.base.m J.kerGens ∧ PermsOK J.base.m J.dGens ∧ PermsOK J.base.m J.reps ∧
    PermsOK J.base.m J.cImg ∧ PermsOK J.cm J.cGens
  cImg_len : J.cImg.length = J.cGens.length
  natReps_len : J.natReps.length = J.cGens.length
  natReps_wf : ∀ r ∈ J.natReps, r.length = J.natDims.length ∧
    ∀ k < J.natDims.length, WellFormedMat J.p 1 (J.nd k) (J.nd k) (r.getD k [])
  /-- `R₀ ≤ H_D ≤ H`, `H_D ⊴ H`, and `R₀ ⊴ H` (`R₀ = ker θ`, `thm:deg3`). -/
  ker_le : J.R0 ≤ J.HD
  hd_le : J.HD ≤ J.base.H
  hd_normal : ∀ h ∈ J.base.H, ∀ k ∈ J.HD, h * k * h⁻¹ ∈ J.HD
  ker_normal : ∀ h ∈ J.base.H, ∀ k ∈ J.R0, h * k * h⁻¹ ∈ J.R0
  /-- The listed representatives lie in `H` and cover `H` modulo `H_D`. -/
  reps_mem : ∀ l ∈ J.reps, decPerm J.base.m l ∈ J.base.H
  reps_cover : ∀ h ∈ J.base.H, ∃ l ∈ J.reps, (decPerm J.base.m l)⁻¹ * h ∈ J.HD
  /-- `R₀` acts trivially on the tensor module. -/
  ker_trivial : ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ r : J.base.H, r.1 ∈ J.R0 → J.base.L ρ r = 1
  /-- The cover: `κ(Ĥ) ≤ H_D` and `H_D = κ(Ĥ) R₀`. -/
  cover : ∃ κ : J.Hc →* Equiv.Perm (Fin J.base.m), J.CoverOK κ ∧ (∀ g, κ g ∈ J.HD) ∧
    ∀ h ∈ J.HD, ∃ g, ∃ r ∈ J.R0, h = κ g * r
  natRep : ∃ ρN, J.NatRepOK ρN
  /-- The covering kernel lies over `R₀`: an element of `Ĥ` that acts trivially on every natural
  module maps into `R₀` (`tensor:completing-equation-m`: `D` acts faithfully on its natural modules, so the
  kernel of `Ĥ → D` acts trivially on `M` with zero cocycle; if `D = 1`, then `κ(Ĥ) ≤ R₀` and the
  coset comparisons are equality tests). -/
  cover_ker : ∀ ρN, J.NatRepOK ρN → ∀ κ, J.CoverOK κ → ∀ g : J.Hc,
    (∀ k < J.natDims.length, ρN k g = 1) → κ g ∈ J.R0
  /-- The natural modules come from an explicit central product of classical groups in the
  stable range (`tensor:removing-translations-action-kernel`, `tensor:cubic-targets-semisimple-comparison`). -/
  classical : ∃ cp : Deg2.CentralProductPres, cp.Valid J.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
    ∀ ρN, J.NatRepOK ρN → J.ClassicalOK ρN cp
  /-- Fixed copies of tensor products of at most three natural or dual factors. -/
  fixedCopies : ∃ natShape : TensorShape, natShape.degree ≤ 3 ∧
    (∀ c ∈ natShape, ∀ f ∈ c, f.idx < J.natDims.length) ∧
    ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ ρN, J.NatRepOK ρN → ∀ κ, J.CoverOK κ →
      J.FixedCopiesOK natShape ρ ρN κ
  /-- The natural modules have total dimension `O(d)`: `p^{Σ dim X_k} ≤ budget`. -/
  natBudget : J.p ^ J.natDims.sum ≤ J.base.budget

end LocInst

/-! ## The output of a local step -/

/-- The output of a local step: the complete answer (`inl`), or a witness `w` and the remaining
fibre `F` (`inr`). -/
abbrev LocOut : Type := TransOut ⊕ (List ℕ × QTMTInst)

/-- The encoding of local outputs. -/
noncomputable abbrev encLocOut : LocOut ↪ List Bool :=
  encSum QTMTInst.encOut (encPair (encList encUnary) QTMTInst.enc)

/-- `F` is a remaining affine fibre of `I` with multiplier `w` (`transport:tree-general`, `thm:deg3`): a valid instance of degree at most `k` in the caller's presentation (same field,
degree, argument spaces, tensor module, denominator `P` and budget), with succinct generators of a
subgroup of `H`, the representations of `I` restricted to that subgroup, at most one translation
per generator and a basis of its numerator, such that every complete answer for `F`, multiplied
by `w`, is a complete answer for `I`. The fibre "only replaces the subspace `N`, subgroup,
points, and generator translations" (`tensor:cost-and-data-size`); the size bounds are the uniform
coordinate and input-size conventions of the recursion (`tensor:cost-and-data-size`). -/
structure FibreOK (k : ℕ) (I F : QTMTInst) (w : List ℕ) : Prop where
  valid : F.ValidFp k
  field : F.field = I.field
  m : F.m = I.m
  dims : F.dims = I.dims
  shape : F.shape = I.shape
  P : F.P = I.P
  budget : F.budget = I.budget
  gens_len : F.gens.length ≤ I.m * I.m
  N_len : F.N.length ≤ I.D
  sub : genGroup I.m F.gens ≤ I.H
  /-- The listed matrices of `F` are those of the representations of `I` on the generators of
  `F` (`tensor:cost-and-data-size`). -/
  reps : ∀ ρ, I.RepOK (decFp I.field.p) ρ → ∀ i < I.dims.length,
    HomOnGens F.gens (F.reps.map fun r => decMat (decFp I.field.p) (I.d i) (I.d i) (r.getD i []))
      ((ρ i).comp (Subgroup.inclusion sub))
  c_len : F.c.length ≤ F.gens.length
  spec : ∀ out, F.SpecFp out → I.SpecFp (mulOut I.m w out)

/-- The specification of a local step: the complete answer, or a remaining fibre of strictly
smaller dimension (`dim N_F < dim N`, with the same `P`). -/
def LocSpec (J : LocInst) : LocOut → Prop
  | Sum.inl out => J.base.SpecFp out
  | Sum.inr (w, F) => FibreOK 3 J.base F w ∧
      Module.finrank (ZMod F.field.p) (F.Nsp (decFp F.field.p)) <
        Module.finrank (ZMod J.p) (J.base.Nsp (decFp J.p))

/-- A polynomial-time local step for the template with three positions (`transport:tree-general`):
on every valid local call, it computes the complete transporter, or a positive-dimensional
quotient transporter with all its coset answers combined and one remaining fibre. -/
def LocalStepOK (loc : LocInst → LocOut) : Prop :=
  ComputableInPolyTime loc LocInst.enc encLocOut ∧ ∀ J : LocInst, J.Valid → LocSpec J (loc J)

end GroupIso.ThreeTensor.Alg
