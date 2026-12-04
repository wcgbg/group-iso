import GroupIso.Classical.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Coordinate models for the targets of the degree-two reduction

`family:odd-target-models` (Definition `family:odd-target-models`, unlabelled) and `family:binary-target-models`
(Definition `family:binary-target-models`, unlabelled).

All spaces are "viewed over `F_p`" (`family:odd-target-models`, `tensor:pairing-submodule`): a direct sum of matrix spaces over
different fields `K_j` is an additive group, its `F_p`-subspaces are additive subgroups, and the
`D`-action is a representation over `ℤ` (equivalently over `F_p`; first cohomology and invariant
subspaces do not depend on the choice).

* `IsBasicRep`: a natural, dual or Frobenius-twisted module of one factor, with restriction of
  scalars along a field embedding `L → K_i`, written in an `L`-basis; or a trivial module.
* `OddTargetModel` (**`family:odd-target-models`**): `B = ⊕_j Mat(a_j × b_j, K_j)` with
  `g · A = ρ_Y(g) A ρ_X(g)^{-1}`, the fixed scalar subspace `Σ`, and `C ≤_{F_p} Σ`.
* `sqX`, `altSub`, `symSub`, `omegaMat`, `ellMat`, `I0Den`: the tensor-square notation of
  `family:binary-target-models`, `family:sp-square`, `family:sp-injectives` in matrix coordinates `T = V ⊗ V ≅ Mat(n, K)`, `v ⊗ w ↦ v wᵀ`, on which `g`
  acts by `X ↦ g X gᵀ`, `τ` is transposition, and the form `β` has Gram matrix `J`. Then
  `ω = Σ (e_i ⊗ f_i + f_i ⊗ e_i)` is `J⁻¹` (in characteristic 2) and `ℓ(X) = Σ_{i<j} X_ij J_ij`
  (`ellMat_sym`: `ℓ(v wᵀ + w vᵀ) = β(v, w)`, proved).
* `BinaryTargetModel` (**`family:binary-target-models`**): a direct sum of matrix summands, each a square
  model, a full or Hermitian matrix space, a two-factor tensor
  module in its tensor basis, or a trivial module, together with `F_2`-linear relations between
  fixed scalar coordinates. The paper uses `T/A` and `T/Kω` for symplectic targets (`family:projected-equation-construction`).
  Lean also supports the injective `I_0` of `family:sp-injectives` as a target (`family:sp-injectives`).
-/

namespace GroupIso.Classical

open Matrix

variable {p t : ℕ} [Fact p.Prime]

/-! ## Basic modules -/

/-- **Basic modules** (`family:representation-reduction`, `family:odd-target-models`): the matrix representation `ρ` over `L` is
trivial, or it is a natural, dual, or Frobenius-twisted natural module of the factor `i`,
restricted along a field embedding `e : L → K_i` and written in an `L`-basis `b` of `K_i^{n_i}`. -/
def IsBasicRep (F : Fin t → ClFactor p) {L : Type} [Field L] {a : ℕ}
    (ρ : ClProd F →* GL (Fin a) L) : Prop :=
  (∀ g, ρ g = 1) ∨
  ∃ (i : Fin t) (e : L →+* (F i).K) (r : ℕ) (dual : Bool),
    letI : Module L (Fin (F i).n → (F i).K) := Module.compHom _ e
    ∃ b : Module.Basis (Fin a) L (Fin (F i).n → (F i).K), ∀ (g : ClProd F) (c : Fin a → L),
      ∑ k, ((ρ g : Matrix (Fin a) (Fin a) L).mulVec c) k • b k =
        ((twistDualHom p (F i).n r dual (ClProd.nat F i g) : GL (Fin (F i).n) (F i).K) :
          Matrix (Fin (F i).n) (Fin (F i).n) (F i).K).mulVec (∑ k, c k • b k)

/-! ## Two-sided matrix actions on families of matrix spaces -/

section TwoSided

variable {D : Type*} [Group D] {s : ℕ} {L : Fin s → Type} [∀ j, Field (L j)] {a b : Fin s → ℕ}

/-- The two-sided action `A ↦ ρ₁(g) A ρ₂(g)ᵀ` on `⊕_j Mat(a_j × b_j, L_j)`, as a representation
over `ℤ`. With `ρ₂ = ρ_X^{-t}` this is `A ↦ ρ_Y(g) A ρ_X(g)^{-1}` on `Hom(X, Y)`; with `ρ₂ = ρ_Y` it
is the tensor product `X ⊗ Y` in its tensor basis. -/
noncomputable def twoSidedRep (ρ₁ : ∀ j, D →* GL (Fin (a j)) (L j))
    (ρ₂ : ∀ j, D →* GL (Fin (b j)) (L j)) :
    Representation ℤ D (∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j)) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun A j => (ρ₁ j g : Matrix _ _ (L j)) * A j * (ρ₂ j g : Matrix _ _ (L j))ᵀ
      map_zero' := by ext j; simp
      map_add' := fun A B => by ext j : 1; simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext A j : 2; simp
  map_mul' g h := by
    ext A j : 2
    simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem twoSidedRep_apply (ρ₁ : ∀ j, D →* GL (Fin (a j)) (L j))
    (ρ₂ : ∀ j, D →* GL (Fin (b j)) (L j)) (g : D) (A : ∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j))
    (j : Fin s) :
    twoSidedRep ρ₁ ρ₂ g A j = (ρ₁ j g : Matrix _ _ (L j)) * A j * (ρ₂ j g : Matrix _ _ (L j))ᵀ :=
  rfl

end TwoSided

/-- The scalar matrix `c · Id` in `Mat(a × b)`; it is a scalar matrix only when `a = b`. -/
def scalarRect {L : Type*} [Zero L] {a b : ℕ} (c : L) : Matrix (Fin a) (Fin b) L :=
  fun x y => if (x : ℕ) = y then c else 0

/-- `c ↦ c · Id` as an additive map. -/
def scalarRectHom {L : Type*} [AddCommGroup L] (a b : ℕ) : L →+ Matrix (Fin a) (Fin b) L where
  toFun := scalarRect
  map_zero' := by ext x y; simp [scalarRect]
  map_add' c c' := by ext x y; simp only [scalarRect, Matrix.add_apply]; split <;> simp

/-- The scalar matrices `K · Id` in `Mat(a × b)` when `a = b`, and `0` otherwise. -/
def scalarSub {L : Type*} [AddCommGroup L] (a b : ℕ) : AddSubgroup (Matrix (Fin a) (Fin b) L) :=
  if a = b then (scalarRectHom a b).range else ⊥

/-- The pointwise fixed vectors `W^G`, as an additive subgroup. -/
def fixedSub {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) : AddSubgroup W where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by simp [hx g, hy g]
  neg_mem' hx g := by simp [hx g]

/-! ## Definition `family:odd-target-models` -/

/-- A direct sum `B = ⊕_{j=1}^s Hom_{K_j}(X_j, Y_j) ≅ ⊕_j Mat(a_j × b_j, K_j)` of full spaces of
linear maps between basic modules (natural, dual, Frobenius-twisted or trivial, with restriction
of scalars), viewed over `F_p` (`family:odd-target-models`, `family:odd-whole-hom`). -/
structure HomSum (F : Fin t → ClFactor p) where
  /-- The number of summands. -/
  s : ℕ
  /-- The fields `K_j`. -/
  L : Fin s → Type
  [field : ∀ j, Field (L j)]
  [fintype : ∀ j, Fintype (L j)]
  [charP : ∀ j, CharP (L j) p]
  /-- `a_j = dim Y_j`, `b_j = dim X_j`. -/
  a : Fin s → ℕ
  b : Fin s → ℕ
  /-- The actions on `X_j` and `Y_j`. -/
  ρX : ∀ j, ClProd F →* GL (Fin (b j)) (L j)
  ρY : ∀ j, ClProd F →* GL (Fin (a j)) (L j)
  basicX : ∀ j, IsBasicRep F (ρX j)
  basicY : ∀ j, IsBasicRep F (ρY j)

attribute [instance] HomSum.field HomSum.fintype HomSum.charP

namespace HomSum

variable {F : Fin t → ClFactor p} (Mo : HomSum F)

/-- The ambient space `B`. -/
abbrev B : Type := ∀ j, Matrix (Fin (Mo.a j)) (Fin (Mo.b j)) (Mo.L j)

/-- The action `g · A = ρ_Y(g) A ρ_X(g)^{-1}` on `B`. -/
noncomputable def rep : Representation ℤ (ClProd F) Mo.B :=
  twoSidedRep Mo.ρY (fun j => (dualHom (Mo.b j)).comp (Mo.ρX j))

/-- The fixed scalar subspace `Σ = ⊕_j Σ_j`. -/
noncomputable def sigma : AddSubgroup Mo.B :=
  AddSubgroup.pi Set.univ (fun j => scalarSub (L := Mo.L j) (Mo.a j) (Mo.b j)) ⊓ fixedSub Mo.rep

end HomSum

/-- **Coordinate models for the odd-characteristic target** (`family:odd-target-models`, unlabelled
definition `family:odd-target-models`).

`B = ⊕_{j=1}^s B_j`, `B_j = Hom_{K_j}(X_j, Y_j) ≅ Mat(a_j × b_j, K_j)`, where `X_j, Y_j` are basic
modules (natural, dual, Frobenius-twisted or trivial, with restriction of scalars) with matrix
actions `ρ_X, ρ_Y`, and `D` acts by `g · A = ρ_Y(g) A ρ_X(g)^{-1}` (`HomSum.rep`). The fixed scalar
subspace is `Σ = ⊕ Σ_j`, `Σ_j = (K_j Id) ∩ B_j^D` if `a_j = b_j` and `0` otherwise (`HomSum.sigma`).
The model is `B/C` with `C` an `F_p`-subspace of `Σ` (relations may involve different summands). -/
structure OddTargetModel (F : Fin t → ClFactor p) extends HomSum F where
  /-- The denominator `C ≤_{F_p} Σ`. -/
  C : AddSubgroup toHomSum.B
  C_le : C ≤ toHomSum.sigma

/-! ## Tensor squares in characteristic 2, in matrix coordinates -/

section Square

variable {K : Type*} [Field K] {n : ℕ}

/-- The operator `x = I_T + τ` on `T = V ⊗ V ≅ Mat(n, K)`, `τ(X) = Xᵀ` (`family:binary-target-models`, `family:general-linear-symplectic-unitary-tensor-squares`). -/
def sqX : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun X := X + Xᵀ
  map_add' X Y := by simp [Matrix.transpose_add]; abel
  map_smul' c X := by simp [Matrix.transpose_smul, smul_add]

/-- `A = im(1 + τ)` (`family:binary-target-models`). -/
def altSub : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range (sqX (K := K) (n := n))

/-- `Γ = ker(1 + τ)` (`family:general-linear-symplectic-unitary-tensor-squares`). -/
def symSub : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (sqX (K := K) (n := n))

/-- The invariant tensor `ω = Σ_i (e_i ⊗ f_i + f_i ⊗ e_i)` of the form with Gram matrix `J`, in
matrix coordinates: `ω = J⁻¹` (`family:binary-target-models`). For a symplectic basis `e_i, f_i` the two
agree in characteristic 2. -/
noncomputable def omegaMat (J : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := J⁻¹

/-- The functional `ℓ` with `ℓ(v ⊗ w + w ⊗ v) = β(v, w)` (`family:sp-square`), in coordinates
`ℓ(X) = Σ_{i<j} X_ij J_ij`; see `ellMat_sym`. -/
def ellMat (J : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun X := ∑ i, ∑ j, if i < j then X i j * J i j else 0
  map_add' X Y := by
    simp only [Matrix.add_apply, add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> ring

/-- `ℓ(v ⊗ w + w ⊗ v) = β(v, w)` in characteristic 2 for an alternating Gram matrix `J`
(`family:sp-square`). -/
theorem ellMat_sym [CharP K 2] (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = J) (hJd : ∀ i, J i i = 0)
    (v w : Fin n → K) :
    ellMat J (Matrix.vecMulVec v w + Matrix.vecMulVec w v) = v ⬝ᵥ J.mulVec w := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  simp only [ellMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  -- split the double sum over `i ≠ j` into the two triangles
  have key : ∀ i j : Fin n, v i * (J i j * w j) =
      (if i < j then v i * w j * J i j else 0) + (if j < i then w j * v i * J j i else 0) := by
    intro i j
    have hJij : J j i = J i j := by
      have := congrFun (congrFun hJ i) j; simpa [Matrix.transpose_apply] using this
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]; ring
    · simp [hJd]
    · simp [h, not_lt.2 h.le, hJij]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then w j * v i * J j i else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

/-- `ker ℓ ≤ A` (`family:sp-injectives`). -/
def ellKer (J : Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  altSub ⊓ LinearMap.ker (ellMat J)

/-- The denominator `{(a, ℓ(a) ω) : a ∈ A}` of `I_0` for even `m` (`family:sp-injectives`). -/
noncomputable def I0Den (J : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  (altSub (K := K) (n := n)).map
    (LinearMap.prod LinearMap.id ((LinearMap.toSpanSingleton K _ (omegaMat J)).comp (ellMat J)))

end Square

/-! ## Definition `family:binary-target-models` -/

/-- The square targets from `family:binary-target-models` and the additional injective `I_0`. -/
inductive SqKind
  /-- `T = V ⊗ V`. -/
  | T
  /-- `T/A = Sym² V`. -/
  | TmodA
  /-- `T/Kω`. -/
  | TmodOmega
  /-- `I_0`: `T/ker ℓ` for odd `m`, `(T ⊕ T)/{(a, ℓ(a) ω)}` for even `m`. -/
  | I0
deriving DecidableEq

/-- The square models accepted by the solver: special linear or special
unitary: `T, T/A`; symplectic: `T/Kω, T/A, I_0`; derived orthogonal: `T/Kω`. -/
def SqKind.Allowed {K : Type*} [Field K] {n : ℕ} : ClForm K n → SqKind → Prop
  | .linear, k => k = .T ∨ k = .TmodA
  | .unitary _ _, k => k = .T ∨ k = .TmodA
  | .symplectic _, k => k = .TmodOmega ∨ k = .TmodA ∨ k = .I0
  | .orthogonal _, k => k = .TmodOmega

section SquareModel

variable {K : Type*} [Field K] {n : ℕ}

/-- The numerator of a square model inside `T ⊕ T` (the second copy is used only by `I_0` for even
`m`). -/
def sqNum (k : SqKind) (m : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  if k = .I0 ∧ Even m then ⊤ else Submodule.prod ⊤ ⊥

/-- The denominator of a square model inside `T ⊕ T`, for the form with Gram matrix `J`
(`family:binary-target-models`, `family:sp-injectives`). -/
noncomputable def sqDen (k : SqKind) (m : ℕ) (J : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  match k with
  | .T => ⊥
  | .TmodA => Submodule.prod altSub ⊥
  | .TmodOmega => Submodule.prod (K ∙ omegaMat J) ⊥
  | .I0 => if Even m then I0Den J else Submodule.prod (ellKer J) ⊥

end SquareModel

/-- A square summand of a characteristic-two target model (`family:binary-target-models`): the tensor square
`T = V ⊗ V ≅ Mat(n_i, K_i)` of a natural, dual or twisted natural module `V` of factor `i`, with
`g` acting by `X ↦ M(g) X M(g)ᵀ`, and one of the models allowed by the table for its classical
type. `J` is the Gram matrix of an invariant nondegenerate alternating form on `V` (the
symplectic form, or the polar form of the quadratic form, transported to the twist or dual);
it is used by `T/Kω` and `I_0`, and these models do not depend on its scaling. -/
structure SqSummand (F : Fin t → ClFactor p) where
  i : Fin t
  r : ℕ
  dual : Bool
  k : SqKind
  J : Matrix (Fin (F i).n) (Fin (F i).n) (F i).K
  allowed : SqKind.Allowed (F i).form k
  formOK : k = .TmodOmega ∨ k = .I0 →
    Jᵀ = J ∧ (∀ x, J x x = 0) ∧ IsUnit J.det ∧
      ∀ g, ((twistDualHom p (F i).n r dual (ClProd.nat F i g) : GL (Fin (F i).n) (F i).K) :
          Matrix (Fin (F i).n) (Fin (F i).n) (F i).K)ᵀ * J *
        ((twistDualHom p (F i).n r dual (ClProd.nat F i g) : GL (Fin (F i).n) (F i).K) :
          Matrix (Fin (F i).n) (Fin (F i).n) (F i).K) = J

namespace SqSummand

variable {F : Fin t → ClFactor p} (S : SqSummand F)

/-- The ambient space `T ⊕ T`. -/
abbrev Amb : Type :=
  Matrix (Fin (F S.i).n) (Fin (F S.i).n) (F S.i).K × Matrix (Fin (F S.i).n) (Fin (F S.i).n) (F S.i).K

/-- The acting matrix `M(g)`. -/
noncomputable def M (g : ClProd F) : GL (Fin (F S.i).n) (F S.i).K :=
  twistDualHom p (F S.i).n S.r S.dual (ClProd.nat F S.i g)

/-- Numerator (with `m = n/2`). -/
def num : AddSubgroup S.Amb := (sqNum S.k ((F S.i).n / 2)).toAddSubgroup

/-- Denominator. -/
noncomputable def den : AddSubgroup S.Amb := (sqDen S.k ((F S.i).n / 2) S.J).toAddSubgroup

end SqSummand

/-- A matrix summand (`family:binary-target-models`): `Mat(a × b, L)` with the two-sided action
`A ↦ ρ₁(g) A ρ₂(g)ᵀ` by basic modules. With `ρ₂` a dual this is a full space of linear maps; with
`ρ₂` natural it is a two-factor tensor module in its tensor basis; with both trivial it is a
trivial module. If `herm = some σ` (an involution of `L`, `a = b`, `ρ₂ = ρ₁^σ`), the numerator is
the `F_2`-subspace of Hermitian matrices `(A^σ)ᵀ = A`. Fixed scalar subspaces are divided out
through the relations `C` of the model. -/
structure MatSummand (F : Fin t → ClFactor p) where
  L : Type
  [field : Field L]
  [fintype : Fintype L]
  a : ℕ
  b : ℕ
  ρ₁ : ClProd F →* GL (Fin a) L
  ρ₂ : ClProd F →* GL (Fin b) L
  basic₁ : IsBasicRep F ρ₁
  basic₂ : IsBasicRep F ρ₂
  /-- `none`: the full matrix space; `some σ`: Hermitian matrices for the involution `σ`. -/
  herm : Option (L ≃+* L)
  hermOK : ∀ σ, herm = some σ → (∀ x, σ (σ x) = x) ∧ ∃ h : a = b,
    ∀ g x y, ((ρ₂ g : GL _ _) : Matrix _ _ L) x y =
      σ (((ρ₁ g : GL _ _) : Matrix _ _ L) (Fin.cast h.symm x) (Fin.cast h.symm y))

attribute [instance] MatSummand.field MatSummand.fintype

namespace MatSummand

variable {F : Fin t → ClFactor p} (S : MatSummand F)

/-- The numerator: everything, or the Hermitian matrices. -/
def num : AddSubgroup (Matrix (Fin S.a) (Fin S.b) S.L) :=
  match S.herm with
  | none => ⊤
  | some σ =>
    { carrier := {A | ∀ (x : Fin S.a) (y : Fin S.b) (hx : (x : ℕ) < S.b) (hy : (y : ℕ) < S.a),
        σ (A x y) = A ⟨y, hy⟩ ⟨x, hx⟩}
      add_mem' := fun ha hb x y hx hy => by simp [ha x y hx hy, hb x y hx hy]
      zero_mem' := fun _ _ _ _ => by simp
      neg_mem' := fun ha x y hx hy => by simp [ha x y hx hy] }

end MatSummand

/-- **Coordinate models for the characteristic-two target** (`family:binary-target-models`, unlabelled
definition `family:binary-target-models`): a direct sum of square summands and matrix summands,
viewed over `F_2`, together with an `F_2`-subspace `C` of `D`-fixed vectors of the numerator: the
linear relations among scalar coordinates, including relations between different summands. The
model is `(⊕ num) / (⊕ den + C)`. The same formulas (basic `ρ₁, ρ₂`, resp. the natural, dual or
twisted action `M`) define the actions of the containing full classical groups. -/
structure BinaryTargetModel (F : Fin t → ClFactor p) where
  s₁ : ℕ
  sq : Fin s₁ → SqSummand F
  s₂ : ℕ
  mat : Fin s₂ → MatSummand F
  C : AddSubgroup ((∀ j, (sq j).Amb) × ∀ j, Matrix (Fin (mat j).a) (Fin (mat j).b) (mat j).L)

namespace BinaryTargetModel

variable {F : Fin t → ClFactor p} (Mo : BinaryTargetModel F)

/-- The ambient space. -/
abbrev Amb : Type :=
  (∀ j, (Mo.sq j).Amb) × ∀ j, Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L

/-- The action: `X ↦ M(g) X M(g)ᵀ` on both copies of each square summand, and
`A ↦ ρ₁(g) A ρ₂(g)ᵀ` on each matrix summand. -/
noncomputable def rep : Representation ℤ (ClProd F) Mo.Amb where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun A =>
        (fun j => (((Mo.sq j).M g : Matrix _ _ _) * (A.1 j).1 * ((Mo.sq j).M g : Matrix _ _ _)ᵀ,
            ((Mo.sq j).M g : Matrix _ _ _) * (A.1 j).2 * ((Mo.sq j).M g : Matrix _ _ _)ᵀ),
          fun j => (((Mo.mat j).ρ₁ g : GL _ _) : Matrix _ _ _) * A.2 j *
            (((Mo.mat j).ρ₂ g : GL _ _) : Matrix _ _ _)ᵀ)
      map_zero' := by ext <;> simp
      map_add' := fun A B => by ext <;> simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext <;> simp [SqSummand.M]
  map_mul' g h := by ext <;> simp [SqSummand.M, Matrix.mul_assoc, Matrix.transpose_mul]

/-- The numerator `⊕ num`. -/
def num : AddSubgroup Mo.Amb :=
  (AddSubgroup.pi Set.univ fun j => (Mo.sq j).num).prod
    (AddSubgroup.pi Set.univ fun j => (Mo.mat j).num)

/-- The denominator `⊕ den + C`. -/
noncomputable def den : AddSubgroup Mo.Amb :=
  (AddSubgroup.pi Set.univ fun j => (Mo.sq j).den).prod ⊥ ⊔ Mo.C

/-- Validity: `C` consists of `D`-fixed vectors of the numerator. -/
def Valid : Prop := Mo.C ≤ Mo.num ⊓ fixedSub Mo.rep

end BinaryTargetModel

