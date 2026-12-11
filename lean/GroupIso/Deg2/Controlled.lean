import GroupIso.Prelim.QTMT
import GroupIso.Deg2.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.RepresentationTheory.Basic


/-!
# Controlled degree-2 transport

`sec:deg2-controlled` (§7.5) with the proofs of Appendix D, `app:deg2-controlled`:

* `IsSemilinearLine` (**`evaluation:semilinear-line`**) and `evaluation_semilinear_line_card`:
  the image of a semilinear line has order at most `e (p^e - 1)` (`transport:joint-core`).
* `CataloguePres` with `EvalQTMTInst.CatalogueOK` (**`evaluation:controlled-catalogue`**).
* `SubquotientPres` (**`evaluation:controlled-subquotient`**).
* `EvalQTMTInst` (**`quadratic:evaluation-problem`**). The theorem
  `transport_degree_two_evaluation` (**`transport:degree-two-evaluation`**) is stated and proved in
  `Deg2/Ctrl/Main.lean`, which imports the algorithm of its proof.
* `FramesInst` (**`transport:frames`**). The theorem `transport_frames` is stated and proved in
  `Deg2/Frames.lean`, which imports `transport:degree-two-evaluation` and the reduction
  (`GroupIso/W4DMisc/Fr*.lean`).

Encoding conventions. All modules are given in coordinates over `F_p`. The catalogue modules
`R_t` and the semilinear lines `L_ℓ` are listed after the original modules `V_1, …, V_s` in the
`dims`/`reps` fields of the underlying `QTMTInst`; a semilinear line `L = K = F_{p^e}` is given by
the defining polynomial of `K` and the pairs `(λ(g), j(g))` on the generators, and its
`F_p`-matrices are in the power basis. A summand `Hom(⊗_j E_j, ⊗_k W_k)` of the ambient module is
the tensor product `(⊗_k W_k) ⊗ (⊗_j E_j^*)`, i.e. a component of the `TensorShape` whose factors
are the active `W_k` (indices `< s`) and the duals `E_j^*` (indices `≥ s`), with at most two
active factors and at most `r` factors in all. The Hom-action is the induced tensor action.

The structural threshold is `T_cl = p^{C d}` with `C` sufficiently large (`sec:deg2-controlled`):
the theorems hold for all `C ≥ C₀(r, κ, β)`.

Internal steps: `transport:tree-general` (restated `transport:tree-general`) is the recursion of
`rewrite:common-algorithm` with `r` positions, conditional on a local algorithm. Its use in the
proof of `transport:degree-two-evaluation` is the algorithmic sub-step
`W3Eval.tree_general_eval` (`Deg2/Ctrl/Defs.lean`); its mathematical core is `WTree.size_le`.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

section SemilinearLine

variable {H K : Type*} [Group H] [Field K]

/-- **`evaluation:semilinear-line`**: a semilinear line for `H` over
`K = F_{p^e}` is `L = K` with an action `τ(h)(a) = λ(h) a^{p^{j(h)}}`, `λ(h) ∈ K^×` (as permutations of `K`). Such maps are
additive bijections, hence `F_p`-linear: `L` is an `F_pH`-module of dimension `e`. (The exponent
`j(h)` matters only modulo `e`.) -/
def IsSemilinearLine (p : ℕ) (τ : H →* Equiv.Perm K) : Prop :=
  ∀ h, ∃ c : Kˣ, ∃ j : ℕ, ∀ a, τ h a = c * a ^ (p ^ j)

/-- The image of a semilinear line lies in `K^× ⋊ Gal(K/F_p)`, of order `e (p^e - 1)` (`transport:joint-core`, `transport:alternating-dominance-inherited-control`). -/
theorem evaluation_semilinear_line_card [Fintype K] {p e : ℕ} (hK : Fintype.card K = p ^ e)
    (τ : H →* Equiv.Perm K) (hτ : IsSemilinearLine p τ) :
    Nat.card (Set.range τ) ≤ e * (p ^ e - 1) := by
  classical
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · have := Fintype.one_lt_card (α := K); rw [hK] at this; simp at this
    · exact h
  let g : Kˣ × Fin e → (K → K) := fun x a => (x.1 : K) * a ^ (p ^ (x.2 : ℕ))
  have hmem : ∀ y ∈ Set.range τ, (⇑y : K → K) ∈ Set.range g := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨c, j, hj⟩ := hτ h
    refine ⟨(c, ⟨j % e, Nat.mod_lt _ he⟩), funext fun a => ?_⟩
    simp only [g, hj]
    congr 1
    conv_rhs => rw [← Nat.div_add_mod j e]
    rw [pow_add, pow_mul, pow_mul, ← hK, FiniteField.pow_card_pow]
  let F : Set.range τ → Set.range g := fun y => ⟨⇑y.1, hmem y.1 y.2⟩
  have hF : Function.Injective F := by
    intro y₁ y₂ h
    exact Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
  calc Nat.card (Set.range τ) ≤ Nat.card (Set.range g) := Nat.card_le_card_of_injective F hF
    _ ≤ Nat.card (Kˣ × Fin e) := Finite.card_range_le g
    _ = e * (p ^ e - 1) := by
      rw [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card, hK, Nat.card_eq_fintype_card,
        Fintype.card_fin, mul_comm]

end SemilinearLine

noncomputable section

/-! ## The controlled catalogue -/

/-- List-level data of a controlled catalogue (`evaluation:controlled-catalogue`). The catalogue modules
`R_0, …, R_{nR-1}` and the semilinear lines are the representations listed after the original
modules (see the module docstring).

* `summands[t][α]` spans the summand `R_{t,α}`;
* `perms[g][t]` lists the permutation of the summand indices of `R_t` induced by generator `g`;
* `lines[ℓ] = (poly, pairs)`: `K_ℓ = F_p[X]/(poly)` and `pairs[g] = (λ(g), j(g))`. -/
structure CataloguePres where
  nR : ℕ
  summands : List (List (List FVec))
  perms : List (List (List ℕ))
  lines : List (List ℕ × List (FElt × ℕ))

namespace CataloguePres

/-- The flat tuple form. -/
abbrev Tuple : Type :=
  ℕ × List (List (List FVec)) × List (List (List ℕ)) × List (List ℕ × List (FElt × ℕ))

/-- Catalogues as tuples. -/
def equivTuple : CataloguePres ≃ Tuple where
  toFun c := (c.nR, c.summands, c.perms, c.lines)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of catalogues. -/
def enc : CataloguePres ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair (encList (encList (encList QTMTInst.encFVec)))
      (encPair (encList (encList (encList encUnary)))
        (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary)))))))

variable (cat : CataloguePres)

/-- The number of summands of `R_t`. -/
def nSummands (t : ℕ) : ℕ := (cat.summands.getD t []).length

/-- The number of semilinear lines. -/
def nL : ℕ := cat.lines.length

/-- The field `K_ℓ` of a semilinear line, over `F_p`. -/
abbrev lineField (p ℓ : ℕ) : FieldPres := ⟨p, (cat.lines.getD ℓ ([], [])).1⟩

end CataloguePres

/-- The dimension function of a list of dimensions. -/
def dimFn (dims : List ℕ) (i : ℕ) : ℕ := dims.getD i 0

/-- **`evaluation:controlled-catalogue`**: the catalogue conditions for a
representation `ρ` of `H = ⟨gens⟩ ≤ Sym(m)` on the listed modules, with `s` original modules of
total dimension `d`, constants `κ, β`, and threshold `T_cl = p^{C d}`:

* each `R_t = ⊕_α R_{t,α}` is an internal direct sum of nonzero summands, permuted by `H`
  through an action `σ_t` of `H` on the summand indices that agrees with the listed generator
  permutations: `ρ_t(h) R_{t,α} = R_{t, σ_t(h) α}`;
* each semilinear line `L_ℓ = K_ℓ` (a field with `p^{e_ℓ}` elements, `e_ℓ` its dimension) has,
  in the power basis, generator matrices `a ↦ λ(g) a^{p^{j(g)}}`, `λ(g) ≠ 0`;
* `Σ_t dim R_t + Σ_ℓ e_ℓ ≤ κ d` and `|B_{t,α}| ≤ p^{β d}`, where `B_{t,α}` is the image of the
  stabilizer of `α` acting on `R_{t,α}`;
* the joint image `B` of `H` on all catalogue modules is alternating-dominant: its nonalternating
  nonabelian simple sections have order at most `T_cl`. (Cyclic simple sections have order at
  most `p^{κ d} ≤ T_cl` automatically, `transport:alternating-dominance-inherited-control`.) -/
def CatalogueOK (p m : ℕ) (gens : List (List ℕ)) (dims : List ℕ) (s : ℕ) (cat : CataloguePres)
    (ρ : (i : ℕ) → genGroup m gens →* Matrix (Fin (dimFn dims i)) (Fin (dimFn dims i)) (ZMod p))
    (κ β C : ℕ) : Prop :=
  let d := ((dims.take s).sum)
  let R : (t : ℕ) → Fin (cat.nSummands t) → Submodule (ZMod p) (Fin (dimFn dims (s + t)) → ZMod p) :=
    fun t α => spanVecs (decFp p) _ ((cat.summands.getD t []).getD α [])
  -- layout
  s + cat.nR + cat.nL = dims.length ∧ cat.summands.length = cat.nR ∧
  -- direct-sum decompositions into nonzero summands
  (∀ t < cat.nR, DirectSum.IsInternal (R t) ∧ ∀ α, R t α ≠ ⊥) ∧
  -- summand permutations, and the summand-stabilizer bound
  (∃ σ : (t : ℕ) → genGroup m gens →* Equiv.Perm (Fin (cat.nSummands t)),
    (∀ t < cat.nR, ∀ (g : ℕ) (hg : g < gens.length) (π : Equiv.Perm (Fin m))
        (hπ : PermRep m gens[g] π),
      PermRep (cat.nSummands t) ((cat.perms.getD g []).getD t [])
        (σ t ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩)) ∧
    (∀ t < cat.nR, ∀ h α, (R t α).map (Matrix.toLin' (ρ (s + t) h)) = R t (σ t h α)) ∧
    ∀ t < cat.nR, ∀ α,
      (Set.range fun h : {h : genGroup m gens // σ t h α = α} =>
        fun v : R t α => (ρ (s + t) h.1).mulVec (v : Fin _ → ZMod p)).ncard ≤ p ^ (β * d)) ∧
  -- semilinear lines
  (∀ ℓ < cat.nL, (cat.lineField p ℓ).Valid ∧
    dimFn dims (s + cat.nR + ℓ) = (cat.lineField p ℓ).deg ∧
    ∃ b : Module.Basis (Fin (dimFn dims (s + cat.nR + ℓ))) (ZMod p) (cat.lineField p ℓ).K,
      (∀ i, b i = AdjoinRoot.root (cat.lineField p ℓ).toPoly ^ (i : ℕ)) ∧
      ∀ (g : ℕ) (hg : g < gens.length) (π : Equiv.Perm (Fin m)) (hπ : PermRep m gens[g] π),
        let lj := ((cat.lines.getD ℓ ([], [])).2.getD g ([], 0))
        (cat.lineField p ℓ).dec lj.1 ≠ 0 ∧
        ∀ a, (ρ (s + cat.nR + ℓ) ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩).mulVec
            (b.equivFun a) = b.equivFun ((cat.lineField p ℓ).dec lj.1 * a ^ p ^ lj.2)) ∧
  -- dimension budget
  ((dims.drop s).sum ≤ κ * d) ∧
  -- alternating-dominance of the joint auxiliary image
  SimpleSectionBound
    (MonoidHom.pi fun i : Fin (cat.nR + cat.nL) => ρ (s + i)).toHomUnits.range (p ^ (C * d))

/-! ## The controlled subquotient presentation -/

/-- **`evaluation:controlled-subquotient`**: a controlled subquotient presentation
of an `F_pH`-module `M` (with action `ρM`) over the catalogue: a tensor module
`C₀ = ⊕_τ ⊗_j D_{τ,j}` whose factors are catalogue modules or their duals (indices `≥ s`, so
`R_t`, `R_t^*`, `L_ℓ`, `L_ℓ^*`), invariant subspaces `K₀ ≤ U₀ ≤ C₀`, and an equivariant
isomorphism `θ₀ : U₀/K₀ ≅ M`. -/
def IsControlledSubquotient {p : ℕ} {G : Type*} [Group G] (d : ℕ → ℕ)
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (s : ℕ) (C₀ : TensorShape)
    (U₀ K₀ : Submodule (ZMod p) (Fin (shapeDim d C₀) → ZMod p)) {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (ρM : Representation (ZMod p) G M)
    (θ₀ : (↥U₀ ⧸ K₀.comap U₀.subtype) ≃ₗ[ZMod p] M) : Prop :=
  (∀ c ∈ C₀, ∀ f ∈ c, s ≤ f.idx) ∧ K₀ ≤ U₀ ∧
  (∀ h, U₀.map (Matrix.toLin' (shapeMat p d (fun i => ρ i h) C₀)) ≤ U₀ ∧
    K₀.map (Matrix.toLin' (shapeMat p d (fun i => ρ i h) C₀)) ≤ K₀) ∧
  ∀ h (u v : U₀), (shapeMat p d (fun i => ρ i h) C₀).mulVec u = v →
    θ₀ (Submodule.Quotient.mk v) = ρM h (θ₀ (Submodule.Quotient.mk u))

/-! ## The transporter with evaluation arguments -/

/-- An instance of **`quadratic:evaluation-problem`**: a `QTMTInst` over `F_p`
whose argument spaces are the `s` original modules followed by the catalogue modules and lines of
`cat`. -/
structure EvalQTMTInst where
  base : QTMTInst
  s : ℕ
  cat : CataloguePres

namespace EvalQTMTInst

/-- Instances as tuples. -/
def equivTuple : EvalQTMTInst ≃ QTMTInst × ℕ × CataloguePres where
  toFun I := (I.base, I.s, I.cat)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
def enc : EvalQTMTInst ↪ List Bool :=
  encOfEquiv equivTuple (encPair QTMTInst.enc (encPair encUnary CataloguePres.enc))

variable (I : EvalQTMTInst)

/-- The original dimension `d = Σ_{i < s} dim V_i`. -/
def d : ℕ := (I.base.dims.take I.s).sum

/-- **`quadratic:evaluation-problem`**, validity with `r` positions,
constants `κ, β` and threshold `p^{C d}`: a valid quotient tensor module transporter instance over
`F_p` of degree at most `r` (so `a_σ + b_σ ≤ r`), with at most two active factors (original
modules, `b_σ ≤ 2`) in each summand, and a controlled catalogue. The task is unchanged:
`QTMTInst.SpecFp`. -/
structure Valid (r κ β C : ℕ) : Prop where
  base : I.base.ValidFp r
  active : ∀ c ∈ I.base.shape, (c.filter fun f => f.idx < I.s).length ≤ 2
  catalogue : ∀ ρ, I.base.RepOK (decFp I.base.field.p) ρ →
    CatalogueOK I.base.field.p I.base.m I.base.gens I.base.dims I.s I.cat ρ κ β C

end EvalQTMTInst

/-! ## Transporting subspaces -/

/-- `V ⊗ S ≤ V ⊗ C` for `S ≤ C`, in Kronecker coordinates. -/
def tensorLeft {K : Type*} [CommRing K] (a : ℕ) {b : ℕ} (S : Submodule K (Fin b → K)) :
    Submodule K (Fin (a * b) → K) :=
  Submodule.span K {w | ∃ (v : Fin a → K) (u : Fin b → K), u ∈ S ∧
    w = fun k => v (finProdFinEquiv.symm k).1 * u (finProdFinEquiv.symm k).2}

/-- An instance of **`transport:frames`**: a permutation group `H` with original
modules `V_0, …, V_{s-1}` and catalogue modules (as in `EvalQTMTInst`), the module
`V = V_{vIdx}`, a controlled subquotient presentation `M = U₀/K₀` with `U₀, K₀ ≤ C₀` (the
isomorphism `θ₀` is normalized to the identity: composing with `θ₀⁻¹` is linear algebra), and
two linear maps `f, g : E = F_p^e → V ⊗ C₀`, given by matrices whose columns lie in `V ⊗ U₀`. -/
structure FramesInst where
  p : ℕ
  m : ℕ
  gens : List (List ℕ)
  dims : List ℕ
  reps : List (List FMat)
  s : ℕ
  cat : CataloguePres
  vIdx : ℕ
  C₀ : TensorShape
  U₀ : List FVec
  K₀ : List FVec
  e : ℕ
  f : FMat
  g : FMat
  budget : ℕ

namespace FramesInst

/-- The flat tuple form. -/
abbrev Tuple : Type :=
  ℕ × ℕ × List (List ℕ) × List ℕ × List (List FMat) × ℕ × CataloguePres × ℕ ×
    List (List (ℕ × Bool × ℕ)) × List FVec × List FVec × ℕ × FMat × FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : FramesInst ≃ Tuple where
  toFun I := (I.p, I.m, I.gens, I.dims, I.reps, I.s, I.cat, I.vIdx,
    I.C₀.map (List.map fun f => (f.idx, f.dual, f.twist)), I.U₀, I.K₀, I.e, I.f, I.g, I.budget)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1.map (List.map fun f => ⟨f.1, f.2.1, f.2.2⟩),
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv I := by
    rcases I with ⟨p, m, gens, dims, reps, s, cat, vIdx, C₀, U₀, K₀, e, f, g, budget⟩
    simp [Function.comp_def]
  right_inv t := by
    rcases t with ⟨p, m, gens, dims, reps, s, cat, vIdx, C₀, U₀, K₀, e, f, g, budget⟩
    simp [Function.comp_def]

/-- The encoding of instances. -/
def enc : FramesInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair encUnary (encPair (encList (encList encUnary))
      (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
        (encPair encUnary (encPair CataloguePres.enc (encPair encUnary
          (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
            (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
              (encPair encUnary (encPair QTMTInst.encFMat
                (encPair QTMTInst.encFMat encUnary))))))))))))))

variable (I : FramesInst)

/-- The dimension function. -/
abbrev d : ℕ → ℕ := dimFn I.dims

/-- The group `H`. -/
abbrev H : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

/-- The original dimension `Σ_{i < s} dim V_i`. -/
def dOrig : ℕ := (I.dims.take I.s).sum

/-- `dim C₀`. -/
abbrev D₀ : ℕ := shapeDim I.d I.C₀

/-- Representations with the listed values on the generators. -/
def RepOK (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) : Prop :=
  ∀ i < I.dims.length,
    HomOnGens I.gens (I.reps.map fun r => decMat (decFp I.p) (I.d i) (I.d i) (r.getD i [])) (ρ i)

/-- The action of `h` on `V ⊗ C₀`. -/
def act (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (h : I.H) :
    Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin (I.d I.vIdx * I.D₀)) (ZMod I.p) :=
  kron (ρ I.vIdx h) (shapeMat I.p I.d (fun i => ρ i h) I.C₀)

/-- `U₀`, `K₀` and `V ⊗ K₀`. -/
def U₀sp : Submodule (ZMod I.p) (Fin I.D₀ → ZMod I.p) := spanVecs (decFp I.p) I.D₀ I.U₀
def K₀sp : Submodule (ZMod I.p) (Fin I.D₀ → ZMod I.p) := spanVecs (decFp I.p) I.D₀ I.K₀
def VK₀ : Submodule (ZMod I.p) (Fin (I.d I.vIdx * I.D₀) → ZMod I.p) := tensorLeft _ I.K₀sp

/-- The maps `f, g : E → V ⊗ C₀`. -/
def fMat : Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin I.e) (ZMod I.p) :=
  decMat (decFp I.p) _ _ I.f
def gMat : Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin I.e) (ZMod I.p) :=
  decMat (decFp I.p) _ _ I.g

/-- The images `im f, im g ≤ V ⊗ M`, as subspaces of `V ⊗ U₀` containing `V ⊗ K₀`. -/
def imF : Submodule (ZMod I.p) (Fin (I.d I.vIdx * I.D₀) → ZMod I.p) :=
  LinearMap.range (Matrix.toLin' I.fMat) ⊔ I.VK₀
def imG : Submodule (ZMod I.p) (Fin (I.d I.vIdx * I.D₀) → ZMod I.p) :=
  LinearMap.range (Matrix.toLin' I.gMat) ⊔ I.VK₀

/-- **`transport:frames`**, validity with `r` positions, constants `κ, β`, `c` (for
`dim E ≤ c d`) and threshold `p^{C d}`: `V` is an original module; `M = U₀/K₀` is a controlled
subquotient presentation with at most `r - 2` catalogue factors per summand; `f, g` map into
`V ⊗ U₀` and are injective modulo `V ⊗ K₀`. -/
structure Valid (r κ β c C : ℕ) : Prop where
  prime : I.p.Prime
  perms : PermsOK I.m I.gens
  reps_len : I.reps.length = I.gens.length
  reps_wf : ∀ r ∈ I.reps, r.length = I.dims.length ∧
    ∀ i < I.dims.length, WellFormedMat I.p 1 (I.d i) (I.d i) (r.getD i [])
  rep : ∃ ρ, I.RepOK ρ
  vIdx : I.vIdx < I.s
  factors : ∀ c ∈ I.C₀, (∀ f ∈ c, I.s ≤ f.idx ∧ f.idx < I.dims.length) ∧ c.length + 2 ≤ r
  vecs_wf : ∀ v ∈ I.U₀ ++ I.K₀, WellFormedVec I.p 1 I.D₀ v
  maps_wf : WellFormedMat I.p 1 (I.d I.vIdx * I.D₀) I.e I.f ∧
    WellFormedMat I.p 1 (I.d I.vIdx * I.D₀) I.e I.g
  presentation : ∀ ρ, I.RepOK ρ →
    ∃ ρM : Representation (ZMod I.p) I.H (↥I.U₀sp ⧸ I.K₀sp.comap I.U₀sp.subtype),
      IsControlledSubquotient I.d ρ I.s I.C₀ I.U₀sp I.K₀sp ρM (LinearEquiv.refl _ _)
  catalogue : ∀ ρ, I.RepOK ρ → CatalogueOK I.p I.m I.gens I.dims I.s I.cat ρ κ β C
  range_f : LinearMap.range (Matrix.toLin' I.fMat) ≤ tensorLeft _ I.U₀sp
  range_g : LinearMap.range (Matrix.toLin' I.gMat) ≤ tensorLeft _ I.U₀sp
  inj_f : ∀ v, I.fMat.mulVec v ∈ I.VK₀ → v = 0
  inj_g : ∀ v, I.gMat.mulVec v ∈ I.VK₀ → v = 0
  dimE : I.e ≤ c * I.dOrig
  budget : I.p ^ I.dims.sum ≤ I.budget

/-- The specification: the complete transporter `{h ∈ H : h · im f = im g}`. -/
def Spec (out : TransOut) : Prop :=
  ∀ ρ, I.RepOK ρ → TransOutSpec I.H
    {σ | ∃ h : I.H, h.1 = σ ∧ I.imF.map (Matrix.toLin' (I.act ρ h)) = I.imG} out

end FramesInst

end

end GroupIso.Deg2
