import GroupIso.Classical.F2ClCoh.DescentGen

/-!
# `tensor:insertion-support` and `tensor:cubic-cohomology`: prime-field descent, any dimensions

`tensor:insertion-support` (closing sentences of `tensor:insertion-support`: "For a prime-field tensor
module, apply them to its defining-field components after scalar extension and descend the
resulting maps, with the intertwiner and endomorphism fields, twist exponents, and central-product
quotient map included in the coordinate descriptions") and `tensor:cubic-cohomology`
(`tensor:cubic-cohomology`: "The assertions hold after prime-field descent"; proof of `tensor:cubic-cohomology`).

In `tensor:pairing-submodule` the three positions `T_i` are natural, dual or
twisted modules of possibly different factors of `D` over the common defining field `K`, so their
natural dimensions `n₁, n₂, n₃` may differ. The single-dimension form is
`tensor_insertion_support_descent` (`F1ClCoh/InsertionDescent.lean`). Here:

* **`tensor_insertion_support_descent_gen`**: the twisted decomposition
  `x ⊗ y ⊗ z ↦ (e₁(x) ⊗ e₂(y)^{[r]} ⊗ e₃(z)^{[s]})_{r, s < f}` of
  `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` onto `∏_{r, s} K^{n₁} ⊗_K K^{n₂} ⊗_K K^{n₃}` is bijective and
  equivariant for the defining-field components `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)`, and carries the
  prime-field `J(T)` onto the product of the component `J`'s.
* **`tensor_cubic_cohomology_descent_gen`**: hence `(T/J(T))^G = 0` and `H^1(G, T/J(T)) = 0` over
  `F_p` as soon as they hold for every defining-field component.

All proved (`GroupIso.F2ClCoh`, `F2ClCoh/PairGen.lean`, `F2ClCoh/DescentGen.lean`).
-/

namespace GroupIso.Classical

open GroupIso.W6Cubic GroupIso.F2ClCoh
open scoped TensorProduct

section DescentGen

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {f n₁ n₂ n₃ : ℕ}
  (hK : Fintype.card K = p ^ f) {G : Type} [Group G]
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂]
  [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
  {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
  {ρ₃ : Representation (ZMod p) G V₃} {τ₁ : ℕ → Representation K G (Fin n₁ → K)}
  {τ₂ : ℕ → Representation K G (Fin n₂ → K)} {τ₃ : ℕ → Representation K G (Fin n₃ → K)}
  {e₁ : V₁ ≃+ (Fin n₁ → K)} {e₂ : V₂ ≃+ (Fin n₂ → K)} {e₃ : V₃ ≃+ (Fin n₃ → K)}

include hK in
/-- **`tensor:insertion-support`, prime-field descent, positions of any dimensions** (`tensor:insertion-support`; proof of `tensor:cubic-cohomology`). Let `|K| = p^f`, and let `V₁, V₂, V₃` be prime-field
representations of a group `G`, identified additively with `K^{n_i}` through `e_i` (the `n_i` may
differ), such that the `p^r`-th Frobenius twist of the action on `V_i` is the `K`-representation
`τ_i(r)` (`TwistOKG`). Then the twisted decomposition `triMapG` of
`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` onto `∏_{r, s < f} K^{n₁} ⊗_K K^{n₂} ⊗_K K^{n₃}` is bijective,
carries the action on `T` to the actions `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` of the defining-field
components, and `t ∈ J(T)` (prime-field pairing submodule) iff every component of `triMapG t`
lies in the pairing submodule of its defining-field component. -/
theorem tensor_insertion_support_descent_gen (hτ : TwistOKG e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃) :
    Function.Bijective (triMapG f e₁ e₂ e₃) ∧
      (∀ (g : G) (t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) (r s : Fin f),
        triMapG f e₁ e₂ e₃ (cubeRep ρ₁ ρ₂ ρ₃ g t) (r, s) =
          cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g (triMapG f e₁ e₂ e₃ t (r, s))) ∧
      ∀ t : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃), t ∈ pairingSub ρ₁ ρ₂ ρ₃ ↔
        ∀ r s : Fin f, triMapG f e₁ e₂ e₃ t (r, s) ∈ pairingSub (τ₁ 0) (τ₂ r) (τ₃ s) :=
  ⟨triMapG_bijective e₁ e₂ e₃ hK, fun g t r s => triMapG_equivariant hτ g t r s,
    fun t => mem_pairingSubG_iff hK hτ t⟩

include hK in
/-- **`tensor:cubic-cohomology` after prime-field descent, positions of any dimensions** (`tensor:cubic-cohomology`; proof of `tensor:cubic-cohomology`: "Scalar extension is exact and cohomology is the kernel modulo image
of finite-dimensional linear systems, so all assertions descend"). In the setting of
`tensor_insertion_support_descent_gen`, if `(T_{r,s}/J(T_{r,s}))^G = 0`, resp.
`H^1(G, T_{r,s}/J(T_{r,s})) = 0`, for every defining-field component
`T_{r,s} = K^{n₁}[τ₁(0)] ⊗_K K^{n₂}[τ₂(r)] ⊗_K K^{n₃}[τ₃(s)]`, then the same holds for the
prime-field module `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` and its prime-field pairing submodule. -/
theorem tensor_cubic_cohomology_descent_gen (hτ : TwistOKG e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃) :
    ((∀ r s : Fin f, H0QuotZero (cubeRep (τ₁ 0) (τ₂ r) (τ₃ s)) ⊤
        (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)).toAddSubgroup) →
      H0QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup) ∧
    ((∀ r s : Fin f, H1QuotZero (cubeRep (τ₁ 0) (τ₂ r) (τ₃ s)) ⊤
        (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)).toAddSubgroup) →
      H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup) :=
  ⟨h0_descentG hK hτ, h1_descentG hK hτ⟩

end DescentGen

end GroupIso.Classical
