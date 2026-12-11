import GroupIso.ThreeTensor.Problem
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Polynomial and algebra isomorphism problems (`intro:polynomial-and-algebra-isomorphism`)

Instance types for the three problems of the corollary at `cor:ti-complete-problems`:

* `CubicFormInst`: cubic form equivalence, `f = g ∘ A` with `A ∈ GL(n, q)` (`intro:polynomial-and-algebra-isomorphism`,
  with `g ∘ A` as in `(eq:poly-iso)`, `eq:poly-iso`);
* `QuadMapInst`: isomorphism of quadratic form tuples as quadratic maps `F_q^n → F_q^m` under
  `GL(n, q) × GL(m, q)` (polynomial isomorphism with two secrets, `intro:polynomial-and-algebra-isomorphism`);
* `AlgInst`: isomorphism of bilinear maps `F_q^n × F_q^n → F_q^n` under `GL(n, q)`
  (`intro:polynomial-and-algebra-isomorphism`).

A cubic form `∑ c_{ijk} x_i x_j x_k`, a quadratic form `∑ c_{ij} x_i x_j` and a bilinear map
`(u, v) ↦ ∑ u_i v_j a_{ijk} e_k` are given by coefficient arrays (nested lists over `F_q`). Each
instance carries a unary budget of at least `q^n` (resp. `q^(n+m)`).
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM MvPolynomial

section Semantics

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- The cubic form `∑ c_{ijk} x_i x_j x_k`. -/
noncomputable def cubicPoly (c : Arr3 K n n n) : MvPolynomial (Fin n) K :=
  ∑ i, ∑ j, ∑ k, C (c i j k) * X i * X j * X k

/-- The quadratic forms `f_k = ∑ c_{kij} x_i x_j`. -/
noncomputable def quadPoly (c : Arr3 K m n n) (k : Fin m) : MvPolynomial (Fin n) K :=
  ∑ i, ∑ j, C (c k i j) * X i * X j

/-- The linear substitution `x_i ↦ ∑_j a_{ij} x_j` of `(eq:poly-iso)` (`eq:poly-iso`). -/
noncomputable def linSubst (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K :=
  bind₁ (fun i => ∑ j, C (A i j) * X j) f

/-- Cubic forms `f, g` are equivalent: `f = g ∘ A` for some `A ∈ GL(n)`. -/
def CubicEquiv (f g : Arr3 K n n n) : Prop :=
  ∃ A : GL (Fin n) K, cubicPoly f = linSubst (A : Matrix (Fin n) (Fin n) K) (cubicPoly g)

/-- Quadratic form tuples are isomorphic as quadratic maps: `f = B ∘ g ∘ A`. -/
def QuadMapIso (f g : Arr3 K m n n) : Prop :=
  ∃ A : GL (Fin n) K, ∃ B : GL (Fin m) K, ∀ k, quadPoly f k =
    ∑ l, C ((B : Matrix (Fin m) (Fin m) K) k l) *
      linSubst (A : Matrix (Fin n) (Fin n) K) (quadPoly g l)

/-- The bilinear map with structure constants `a`: `(u, v) ↦ ∑_{i,j} u_i v_j a_{ij·}`. -/
def bilMap (a : Arr3 K n n n) (u v : Fin n → K) : Fin n → K :=
  fun k => ∑ i, ∑ j, u i * v j * a i j k

/-- Bilinear maps `α, β` are isomorphic: `g α(u, v) = β(g u, g v)` for some `g ∈ GL(n)`. -/
def AlgIso (α β : Arr3 K n n n) : Prop :=
  ∃ g : GL (Fin n) K, ∀ u v, (g : Matrix (Fin n) (Fin n) K).mulVec (bilMap α u v) =
    bilMap β ((g : Matrix (Fin n) (Fin n) K).mulVec u) ((g : Matrix (Fin n) (Fin n) K).mulVec v)

end Semantics

/-- The flat tuple form shared by `CubicFormInst` and `AlgInst`. -/
abbrev SqTuple : Type := (ℕ × List ℕ) × ℕ × List (List FVec) × List (List FVec) × ℕ

/-- The encoding of `SqTuple`. -/
noncomputable abbrev encSqTuple : SqTuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary
    (encPair (encList (encList QTMTInst.encFVec)) (encPair (encList (encList QTMTInst.encFVec))
      encUnary)))

/-- An instance of cubic form equivalence over `F_q`: two `n × n × n` coefficient arrays. -/
structure CubicFormInst where
  field : FieldPres
  n : ℕ
  f : List (List FVec)
  g : List (List FVec)
  /-- A unary budget of at least `q^n`. -/
  budget : ℕ

namespace CubicFormInst

/-- Instances as tuples. -/
def equivTuple : CubicFormInst ≃ SqTuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.f, I.g, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, n, f, g, budget⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, n, f, g, budget⟩; rfl

/-- The encoding of instances. -/
noncomputable def enc : CubicFormInst ↪ List Bool := encOfEquiv equivTuple encSqTuple

variable (I : CubicFormInst)

/-- Well-formedness, with the characteristic hypothesis `char F_q ∉ {2, 3}`. -/
def WellFormed : Prop :=
  I.field.Valid ∧ I.field.p ≠ 2 ∧ I.field.p ≠ 3 ∧
    WellFormedArr3 I.field.p I.field.deg I.n I.n I.n I.f ∧
    WellFormedArr3 I.field.p I.field.deg I.n I.n I.n I.g

/-- Validity: well formed, and `q^n ≤ budget`. -/
def Valid : Prop := I.WellFormed ∧ I.field.q ^ I.n ≤ I.budget

/-- The two cubic forms are equivalent. -/
def Equiv : Prop :=
  CubicEquiv (decArr3 I.field.dec I.n I.n I.n I.f) (decArr3 I.field.dec I.n I.n I.n I.g)

end CubicFormInst

/-- An instance of quadratic map isomorphism over `F_q`: two `m`-tuples of quadratic forms in
`n` variables, as `m × n × n` coefficient arrays. -/
structure QuadMapInst where
  field : FieldPres
  n : ℕ
  m : ℕ
  f : List (List FVec)
  g : List (List FVec)
  /-- A unary budget of at least `q^(n+m)`. -/
  budget : ℕ

namespace QuadMapInst

/-- The flat tuple form of an instance. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × ℕ × List (List FVec) × List (List FVec) × ℕ

/-- Instances as tuples. -/
def equivTuple : QuadMapInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.m, I.f, I.g, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, n, m, f, g, budget⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, n, m, f, g, budget⟩; rfl

/-- The encoding of instances. -/
noncomputable def enc : QuadMapInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
      (encPair (encList (encList QTMTInst.encFVec)) (encPair (encList (encList QTMTInst.encFVec))
        encUnary)))))

variable (I : QuadMapInst)

/-- Well-formedness, with the characteristic hypothesis `char F_q ≠ 2`. -/
def WellFormed : Prop :=
  I.field.Valid ∧ I.field.p ≠ 2 ∧
    WellFormedArr3 I.field.p I.field.deg I.m I.n I.n I.f ∧
    WellFormedArr3 I.field.p I.field.deg I.m I.n I.n I.g

/-- Validity: well formed, and `q^(n+m) ≤ budget`. -/
def Valid : Prop := I.WellFormed ∧ I.field.q ^ (I.n + I.m) ≤ I.budget

/-- The two quadratic form tuples are isomorphic as quadratic maps. -/
def Iso : Prop :=
  QuadMapIso (decArr3 I.field.dec I.m I.n I.n I.f) (decArr3 I.field.dec I.m I.n I.n I.g)

end QuadMapInst

/-- An instance of algebra (bilinear map) isomorphism over `F_q`: two `n × n × n` arrays of
structure constants. -/
structure AlgInst where
  field : FieldPres
  n : ℕ
  α : List (List FVec)
  β : List (List FVec)
  /-- A unary budget of at least `q^n`. -/
  budget : ℕ

namespace AlgInst

/-- Instances as tuples. -/
def equivTuple : AlgInst ≃ SqTuple where
  toFun I := ((I.field.p, I.field.poly), I.n, I.α, I.β, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, n, α, β, budget⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, n, α, β, budget⟩; rfl

/-- The encoding of instances. -/
noncomputable def enc : AlgInst ↪ List Bool := encOfEquiv equivTuple encSqTuple

variable (I : AlgInst)

/-- Well-formedness. -/
def WellFormed : Prop :=
  I.field.Valid ∧ WellFormedArr3 I.field.p I.field.deg I.n I.n I.n I.α ∧
    WellFormedArr3 I.field.p I.field.deg I.n I.n I.n I.β

/-- Validity: well formed, and `q^n ≤ budget`. -/
def Valid : Prop := I.WellFormed ∧ I.field.q ^ I.n ≤ I.budget

/-- The two bilinear maps are isomorphic. -/
def Iso : Prop :=
  AlgIso (decArr3 I.field.dec I.n I.n I.n I.α) (decArr3 I.field.dec I.n I.n I.n I.β)

end AlgInst

end GroupIso.ThreeTensor
