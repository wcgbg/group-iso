import GroupIso.MTC.Leaves.SSQInst
import GroupIso.MTC.Lifting

/-!
# The represented-algebra outputs: instances and specification

`linear:represented-algebra-outputs` ("The represented-algebra outputs"). For a unital represented
`F_p`-algebra `𝒜 ≤ End_{F_p}(V) = M(m, p)` with an explicitly given `F_p`-linear involution `*`,
the lifting construction of §4 computes generators of the unitary group
`U(𝒜) = {u ∈ 𝒜^× : u^* u = 1}` and, for a given `h ∈ 𝒜^×` with `h^* = h`, either reports that
`x^* x = h` has no solution or returns the complete solution coset `U(𝒜) x₀`, in time
`p^{O(m)} poly(L, log p)`, in every characteristic.

* `RepAlgInst`: an instance: the prime field `F_p` (a `FieldPres` of degree one), `m`, an
  `F_p`-basis `b_1, …, b_k` of `𝒜` given together with the images `b_i^*` (the explicitly given
  involution, as pairs `(b_i, b_i^*)`), the element `h`, and a unary budget of at least `p^m`
  (the conventions of `conventions.md` for the bound `p^{O(m)} poly(L, log p)`).
* `RepAlgInst.Matches x A σ`: the listed matrices form a basis of the subalgebra `A` of
  `M(m, p)` and `σ` takes the listed values on it (`A` and `σ` are determined by the data).
* `RepAlgInst.HOK x A σ`: `h ∈ A^×` and `σ h = h`.
* `unitaryGrp σ`: the unitary group `{u ∈ A^× : σ(u) u = 1}`.
* `RepAlgInst.Spec`: the output is a solution `x₀` of `σ(x) x = h` in `A^×` (or `none` when there
  is none) whose coset `U(A) x₀` is the whole solution set, and a list of generators of `U(A)`.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- **The unitary group** `U(A) = {u ∈ A^× : u^* u = 1}` of a `K`-algebra with involution. -/
def unitaryGrp {K R : Type*} [CommRing K] [Ring R] [Algebra K R] (σ : KInvolution K R) :
    Subgroup Rˣ where
  carrier := {u | σ (u : R) * u = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, σ.map_mul] at ha hb ⊢
    rw [mul_assoc, ← mul_assoc (σ (a : R)), ha, one_mul, hb]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hinv : ((a⁻¹ : Rˣ) : R) = σ a := by
      calc ((a⁻¹ : Rˣ) : R) = σ a * a * ((a⁻¹ : Rˣ) : R) := by rw [ha, one_mul]
        _ = σ a := by rw [mul_assoc, a.mul_inv, mul_one]
    rw [hinv, σ.invol, ← hinv]
    exact a.mul_inv

theorem mem_unitaryGrp {K R : Type*} [CommRing K] [Ring R] [Algebra K R] (σ : KInvolution K R)
    {u : Rˣ} : u ∈ unitaryGrp σ ↔ σ (u : R) * u = 1 := Iff.rfl

/-- An instance of the represented-algebra problem: the prime field `F_p` (a presentation of
degree one), the dimension `m` of `V`, an `F_p`-basis of `𝒜 ≤ M(m, p)` given as pairs
`(b_i, b_i^*)` (the explicitly given involution), an element `h`, and a unary budget. -/
structure RepAlgInst where
  /-- The prime field `F_p`, presented with degree one. -/
  field : FieldPres
  /-- The dimension `m = dim_{F_p} V`. -/
  m : ℕ
  /-- The basis `b_i` of `𝒜`, with the images `b_i^*`. -/
  basis : List FPair
  /-- The element `h`. -/
  h : FMat
  /-- A unary budget of at least `p^m`. -/
  budget : ℕ

namespace RepAlgInst

/-- Instances as tuples. -/
abbrev Tuple : Type := (ℕ × List ℕ) × ℕ × List FPair × FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : RepAlgInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.m, I.basis, I.h, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of tuples. -/
abbrev encTuple : Tuple ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFPair) (encPair encFMat encUnary)))

/-- The encoding of instances. -/
noncomputable def enc : RepAlgInst ↪ List Bool := encOfEquiv equivTuple encTuple

/-- The outputs: a solution `x₀` or `none`, and generators of `U(𝒜)`. -/
abbrev Out : Type := Option FMat × List FMat

/-- The encoding of outputs. -/
abbrev encOut : Out ↪ List Bool := encPair (encOption encFMat) (encList encFMat)

variable (x : RepAlgInst)

/-- Decoding an `m × m` matrix over `F_p`. -/
noncomputable abbrev dM (M : FMat) : Matrix (Fin x.m) (Fin x.m) x.field.K :=
  decMat x.field.dec x.m x.m M

/-- **Validity**: a valid presentation of a prime field (degree one), well-formed matrices, and
`p^m ≤ budget`. The semantic promises (the listed matrices form a basis of a subalgebra `𝒜` with
an involution taking the listed values, `h ∈ 𝒜^×`, `h^* = h`) are the hypotheses `Matches` and
`HOK` of `Spec`. -/
def Valid : Prop :=
  x.field.Valid ∧ x.field.deg = 1 ∧
    (∀ b ∈ x.basis, WellFormedMat x.field.p x.field.deg x.m x.m b.1 ∧
      WellFormedMat x.field.p x.field.deg x.m x.m b.2) ∧
    WellFormedMat x.field.p x.field.deg x.m x.m x.h ∧ x.field.p ^ x.m ≤ x.budget

/-- The data describe `(A, σ)`: the first components `b_i` of the listed pairs form an
`F_p`-basis of the unital subalgebra `A ≤ M(m, p)`, and `σ(b_i) = b_i^*`. (Such `A` and `σ` are
unique when they exist.) -/
def Matches (A : Subalgebra x.field.K (Matrix (Fin x.m) (Fin x.m) x.field.K))
    (σ : KInvolution x.field.K A) : Prop :=
  LinearIndependent x.field.K (fun j : Fin x.basis.length => x.dM x.basis[j].1) ∧
  Submodule.span x.field.K (Set.range fun j : Fin x.basis.length => x.dM x.basis[j].1) =
    Subalgebra.toSubmodule A ∧
  ∀ (j : Fin x.basis.length) (a : A), (a : Matrix (Fin x.m) (Fin x.m) x.field.K) =
    x.dM x.basis[j].1 → ((σ a : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.basis[j].2

/-- The listed `h` lies in `A^×` and `σ(h) = h`. -/
def HOK (A : Subalgebra x.field.K (Matrix (Fin x.m) (Fin x.m) x.field.K))
    (σ : KInvolution x.field.K A) : Prop :=
  ∃ a : A, (a : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.h ∧ IsUnit a ∧ σ a = a

/-- **The specification for `(A, σ)`** (`linear:represented-algebra-outputs`): (1) `none` when no `y ∈ A^×` has
`σ(y) y = h`; otherwise a solution `x₀ ∈ A^×` with `σ(x₀) x₀ = h`, and the solution set is the
coset `U(A) x₀`; (2) units of `A` generating `U(A) = {u ∈ A^× : σ(u) u = 1}`. -/
def SpecAt (A : Subalgebra x.field.K (Matrix (Fin x.m) (Fin x.m) x.field.K))
    (σ : KInvolution x.field.K A) (out : Out) : Prop :=
  (match out.1 with
    | none => ¬∃ y : Aˣ, ((σ (y : A) * y : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.h
    | some w => ∃ y : Aˣ, ((y : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM w ∧
        ((σ (y : A) * y : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.h ∧
        ∀ z : Aˣ, ((σ (z : A) * z : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.h ↔
          ∃ u ∈ unitaryGrp σ, z = u * y) ∧
  ∃ gs : List Aˣ,
    List.Forall₂ (fun (l : FMat) (u : Aˣ) =>
      x.dM l = ((u : A) : Matrix (Fin x.m) (Fin x.m) x.field.K)) out.2 gs ∧
    Subgroup.closure {u | u ∈ gs} = unitaryGrp σ

/-- **The specification**: for the subalgebra `A` and involution `σ` described by the data, with
`h ∈ A^×` and `σ(h) = h`, the output satisfies `SpecAt`. -/
def Spec (out : Out) : Prop :=
  ∀ (A : Subalgebra x.field.K (Matrix (Fin x.m) (Fin x.m) x.field.K))
    (σ : KInvolution x.field.K A), x.Matches A σ → x.HOK A σ → x.SpecAt A σ out

end RepAlgInst

end GroupIso.MTC
