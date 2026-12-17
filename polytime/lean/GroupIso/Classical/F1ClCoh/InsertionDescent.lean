import GroupIso.ThreeTensor.Alg3.W6Cubic.Descent

/-!
# `tensor:insertion-support`: prime-field descent of the pairing submodule

`tensor:insertion-support`, the closing sentences of the theorem: "For a prime-field tensor module, apply
them to its defining-field components after scalar extension and descend the resulting maps, with
the intertwiner and endomorphism fields, twist exponents, and central-product quotient map included
in the coordinate descriptions." The defining-field statement is `tensor_insertion_support`
(`Pairing/InsertionSupport.lean`).

* **`tensor_insertion_support_descent`**: for a prime-field cubic module
  `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` whose positions are `K`-spaces `K^n` (through additive
  isomorphisms `e_i`) on which the group acts `K`-linearly, with the Frobenius twists of the actions
  given by `K`-representations `τ_i(r)`, the twisted decomposition
  `x ⊗ y ⊗ z ↦ (e₁(x) ⊗ e₂(y)^{[r]} ⊗ e₃(z)^{[s]})_{r, s < f}` is a bijection onto
  `∏_{r, s} K^n ⊗_K K^n ⊗_K K^n`, equivariant for the components
  `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)`, and it carries the prime-field pairing submodule `J(T)` onto the product
  of the pairing submodules of the defining-field components.

This restates the proved descent of `GroupIso.W6Cubic` (`triMap_bijective`, `triMap_equivariant`,
`mem_pairingSub_iff`; `tensor:cubic-cohomology`) as a part of `tensor:insertion-support`. All proved.
The form for positions of different natural dimensions `n₁, n₂, n₃` (modules of different factors)
is `tensor_insertion_support_descent_gen` (`F2ClCoh/InsertionDescentGen.lean`).
-/

namespace GroupIso.Classical

open GroupIso.W6Cubic
open scoped TensorProduct

/-- **`tensor:insertion-support`, prime-field descent** (`tensor:insertion-support`; proof of `tensor:cubic-cohomology`).
Let `|K| = p^f`, and let `V₁, V₂, V₃` be prime-field representations of a group `G`, identified
additively with `K^n` through `e_i`, such that the `p^r`-th Frobenius twist of the action on `V_i`
is the `K`-representation `τ_i(r)` (`TwistOK`). Then the twisted decomposition `triMap` of
`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` onto `∏_{r, s < f} K^n ⊗_K K^n ⊗_K K^n` is bijective, carries the
action on `T` to the actions `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` of the defining-field components, and
`t ∈ J(T)` (prime-field pairing submodule) iff every component of `triMap t` lies in the pairing
submodule of its defining-field component. -/
theorem tensor_insertion_support_descent {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {f n : ℕ} (hK : Fintype.card K = p ^ f) {G : Type} [Group G]
    {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂]
    [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) G V₁) (ρ₂ : Representation (ZMod p) G V₂)
    (ρ₃ : Representation (ZMod p) G V₃) (τ₁ τ₂ τ₃ : ℕ → Representation K G (Fin n → K))
    (e₁ : V₁ ≃+ (Fin n → K)) (e₂ : V₂ ≃+ (Fin n → K)) (e₃ : V₃ ≃+ (Fin n → K))
    (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃) :
    Function.Bijective (triMap f e₁ e₂ e₃) ∧
      (∀ (g : G) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (r s : Fin f),
        triMap f e₁ e₂ e₃ (cubeRep ρ₁ ρ₂ ρ₃ g t) (r, s) =
          cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g (triMap f e₁ e₂ e₃ t (r, s))) ∧
      ∀ t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃), t ∈ pairingSub ρ₁ ρ₂ ρ₃ ↔
        ∀ r s : Fin f, triMap f e₁ e₂ e₃ t (r, s) ∈ pairingSub (τ₁ 0) (τ₂ r) (τ₃ s) :=
  ⟨triMap_bijective e₁ e₂ e₃ hK, fun g t r s => triMap_equivariant hτ g t r s,
    fun t => mem_pairingSub_iff hK hτ t⟩

end GroupIso.Classical
