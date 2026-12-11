import GroupIso.MatrixGroup.Alternating
import Mathlib.Data.Matrix.Basis

/-! # Isotypic coordinates for the multiplicity and normaliser bounds (`sec:matrix-selected`, `app:matrix-factor-cover`). -/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM Matrix
/-! ## The decomposition model -/

section Model

variable {p : ℕ}

/-- One isotypic type, as listed: `(f_j, nx_j, nm_j, values β_j(e_α, e_β), matrices of the
generators of D on X_j)`, where `nx_j = f_j a_j = dim_{F_p} X_j` and `nm_j = f_j b_j`. -/
abbrev TypeData : Type := ℕ × ℕ × ℕ × List FVec × List FMat

/-- The tensor map `β_j : F_p^{nx} × F_p^{nm} → F_p^n` with listed values `β_j(e_α, e_β)`
(row-major in `(α, β)`). -/
noncomputable def tensorMap (n nx nm : ℕ) (tv : List FVec) (x : Vec p nx) (m : Vec p nm) :
    Vec p n :=
  ∑ α : Fin nx, ∑ β : Fin nm, (x α * m β) • decVec (decFp p) n (tv.getD (α * nm + β) [])

/-- `e` intertwines the representations `ρ₁` and `ρ₂`. -/
def Intertwines {D : Type*} [Group D] {n₁ n₂ : ℕ} (ρ₁ : D →* GLin (ZMod p) (Vec p n₁))
    (ρ₂ : D →* GLin (ZMod p) (Vec p n₂)) (e : Vec p n₁ →ₗ[ZMod p] Vec p n₂) : Prop :=
  ∀ g x, e ((ρ₁ g : Vec p n₁ →ₗ[ZMod p] Vec p n₁) x) = (ρ₂ g : Vec p n₂ →ₗ[ZMod p] Vec p n₂) (e x)

/-- A homomorphism from a matrix group into a general linear group takes the listed matrices on
the listed generators. -/
def LinOnGens {n n' : ℕ} {D : Subgroup (GLin (ZMod p) (Vec p n))} (gens vals : List FMat)
    (ρ : D →* GLin (ZMod p) (Vec p n')) : Prop :=
  ∀ j (hj : j < gens.length) (g : D),
    ((g : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n gens[j] →
    (ρ g : Vec p n' →ₗ[ZMod p] Vec p n') = matLin p n' (vals.getD j [])

/-- **Correctness of one isotypic type** (`app:matrix-factor-cover`): `β_j` is `D`-equivariant in
the first factor; `X_j` is a nontrivial simple `D`-module with `dim_{F_p} End_{F_p[D]}(X_j) = f_j`
(so `K_j = End_{F_p[D]}(X_j)` is a field of degree `f_j`); and `m ↦ β_j(·, m)` is an isomorphism
`M_j ≅ Hom_{F_p[D]}(X_j, V_D)`. -/
structure TypeOK (n : ℕ) (D : Subgroup (GLin (ZMod p) (Vec p n))) (t : TypeData)
    (ρ : D →* GLin (ZMod p) (Vec p t.2.1)) : Prop where
  dims : 1 ≤ t.1 ∧ t.1 ∣ t.2.1 ∧ t.1 ∣ t.2.2.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1
  equivariant : ∀ (g : D) (x : Vec p t.2.1) (m : Vec p t.2.2.1),
    ((g : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n)
      (tensorMap n t.2.1 t.2.2.1 t.2.2.2.1 x m) =
      tensorMap n t.2.1 t.2.2.1 t.2.2.2.1 ((ρ g : Vec p t.2.1 →ₗ[ZMod p] Vec p t.2.1) x) m
  irreducible : IsIrreducibleRel ρ.range ⊥ ⊤
  nontrivial : ∃ (g : D) (x : Vec p t.2.1), (ρ g : Vec p t.2.1 →ₗ[ZMod p] Vec p t.2.1) x ≠ x
  endDim : ∃ B : Fin t.1 → Module.End (ZMod p) (Vec p t.2.1), LinearIndependent (ZMod p) B ∧
    (∀ i, Intertwines ρ ρ (B i)) ∧
    ∀ e, Intertwines ρ ρ e → e ∈ Submodule.span (ZMod p) (Set.range B)
  hom : (∀ m, (∀ x, tensorMap (p := p) n t.2.1 t.2.2.1 t.2.2.2.1 x m = 0) → m = 0) ∧
    ∀ φ : Vec p t.2.1 →ₗ[ZMod p] Vec p n, (∀ (g : D) x,
      φ ((ρ g : Vec p t.2.1 →ₗ[ZMod p] Vec p t.2.1) x) =
        ((g : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) (φ x)) →
      ∃ m, ∀ x, φ x = tensorMap n t.2.1 t.2.2.1 t.2.2.2.1 x m

/-- **Correctness of the decomposition** `V_D ≅ ⊕_j X_j ⊗_{K_j} M_j` (`sec:matrix-selected`):
every type is correct, the `X_j` are pairwise non-isomorphic, and the images of the `β_j` span
`V_D` (the sum is then direct, being a sum of distinct isotypic components). -/
structure DecompOK (n : ℕ) (D : Subgroup (GLin (ZMod p) (Vec p n))) (types : List TypeData)
    (ρs : (j : Fin types.length) → D →* GLin (ZMod p) (Vec p types[j].2.1)) : Prop where
  types_ok : ∀ j, TypeOK n D types[j] (ρs j)
  distinct : ∀ j k, j ≠ k → ¬ ∃ e : Vec p types[j].2.1 ≃ₗ[ZMod p] Vec p types[k].2.1,
    Intertwines (ρs j) (ρs k) e.toLinearMap
  span : (⨆ j : Fin types.length, Submodule.span (ZMod p) (Set.range fun xm : Vec p types[j].2.1 ×
    Vec p types[j].2.2.1 => tensorMap (p := p) n _ _ types[j].2.2.2.1 xm.1 xm.2)) = ⊤


end Model

/-- The selected group, its normalising group and their isotypic decomposition. -/
structure MultiplicityInst where
  p : ℕ
  n : ℕ
  d : ℕ
  types : List TypeData
  Dgens : List FMat
  Agens : List FMat

namespace MultiplicityInst
variable (J : MultiplicityInst)

/-- The group `D`. -/
def D : Subgroup (GLin (ZMod J.p) (Vec J.p J.n)) := matGroup J.p J.n J.Dgens
/-- The group `A`. -/
def A : Subgroup (GLin (ZMod J.p) (Vec J.p J.n)) := matGroup J.p J.n J.Agens

/-- The selected action is semisimple and normalised by the given group. -/
structure Valid : Prop where
  prime : J.p.Prime
  normalizes : ∀ a ∈ J.A, ∀ g ∈ J.D, a * g * a⁻¹ ∈ J.D
  decomp : ∃ ρs : (j : Fin J.types.length) → J.D →* GLin (ZMod J.p) (Vec J.p J.types[j].2.1),
    (∀ j, LinOnGens J.Dgens J.types[j].2.2.2.2 (ρs j)) ∧ DecompOK J.n J.D J.types ρs

end MultiplicityInst

end GroupIso.MatrixGroup
