import GroupIso.Classical.OddCharBase

/-!
# The standard model of `V ⊗_{F_2} V` for a special unitary group

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSU`.

Let `K` be a finite field, `|K| = p^e`, and `ρ : G → GL_n(K)`. Restricted to `F_p`, the tensor
product `V ⊗_{F_p} V` of the natural module `V = K^n` with itself splits as
`⊕_{j < e} V ⊗_K V^{[j]}` (`family:binary-images`, `W15Cogen.twistSplit`). This file defines that
sum as a representation over `ℤ` (`stdRep`): `G` acts on `Mat(n, K)^e` by
`Y_j ↦ ρ(g) Y_j (ρ(g)^{[j]})ᵀ`. For a special unitary group in characteristic two it is the
module of every same-factor component `V^{(∗)} ⊗ V^{(∗)}` over `F_2` (`Coord.lean`);
`su_std_models` (`StdModels.lean`) states the analogue of `W20CogenSU.su_fqOut_injective_models`
for it.

* `stdRep`: the representation.
* `StdNoType`: a subquotient without images of the trivial line or of the natural module.

The statement `su_std_models`, its injectivity half `su_std_isAInjective` and its embedding half
`su_std_socle` (all proved) are in `StdModels.lean`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

section Std

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix of a Frobenius twist: `(g^{[j]})_{ab} = (g_{ab})^{p^j}`. -/
theorem twistHom_val (p : ℕ) [Fact p.Prime] [CharP K p] (j : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n j g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map fun z => z ^ p ^ j := by
  ext a b
  simp [twistHom, iterateFrobenius_def]

/-- **The standard model** `⊕_{j < e} V ⊗_K V^{[j]}` of `V ⊗_{F_p} V`: `G` acts on `Mat(n, K)^e`
by `Y_j ↦ ρ(g) Y_j (ρ(g)^{[j]})ᵀ`. -/
noncomputable def stdRep (p : ℕ) [Fact p.Prime] [CharP K p] {G : Type*} [Group G]
    (ρ : G →* GL (Fin n) K) (e : ℕ) :
    Representation ℤ G (Fin e → Matrix (Fin n) (Fin n) K) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun Y j => (ρ g : Matrix (Fin n) (Fin n) K) * Y j *
        ((twistHom p n j (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
      map_zero' := by funext j; simp
      map_add' := fun Y Y' => by funext j; simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by
    refine LinearMap.ext fun Y => ?_
    funext j
    simp
  map_mul' g h := by
    refine LinearMap.ext fun Y => ?_
    funext j
    simp [Matrix.mul_assoc, Matrix.transpose_mul]

theorem stdRep_apply (p : ℕ) [Fact p.Prime] [CharP K p] {G : Type*} [Group G]
    (ρ : G →* GL (Fin n) K) (e : ℕ) (g : G) (Y : Fin e → Matrix (Fin n) (Fin n) K) (j : Fin e) :
    stdRep p ρ e g Y j = (ρ g : Matrix (Fin n) (Fin n) K) * Y j *
      ((ρ g : Matrix (Fin n) (Fin n) K).map fun z => z ^ p ^ (j : ℕ))ᵀ := by
  rw [← twistHom_val p]
  rfl

/-- **No image of the trivial line or of the natural module**: every vector of `X₁` fixed modulo
`X₀` lies in `X₀`, and every additive map `K^n → X₁` that is equivariant modulo `X₀` lands in
`X₀`. (Over `F_2` the dual and the Frobenius twists of `V` are isomorphic to `V` for a special
unitary group, so these are all the type modules of the factor.) -/
def StdNoType {G W : Type*} [Group G] [AddCommGroup W] (ρ : G →* GL (Fin n) K)
    (R : Representation ℤ G W) (X₁ X₀ : AddSubgroup W) : Prop :=
  (∀ v ∈ X₁, (∀ g, R g v - v ∈ X₀) → v ∈ X₀) ∧
    ∀ T : (Fin n → K) →+ W, (∀ x, T x ∈ X₁) →
      (∀ g x, T ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ x) - R g (T x) ∈ X₀) → ∀ x, T x ∈ X₀

end Std

end GroupIso.W21CogenSU
