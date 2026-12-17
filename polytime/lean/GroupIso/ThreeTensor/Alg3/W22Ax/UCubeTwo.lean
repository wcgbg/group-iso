import GroupIso.ThreeTensor.Alg3.W22Ax.UCube
import GroupIso.ThreeTensor.Alg3.W22Ax.KAS
import GroupIso.ThreeTensor.Alg3.W22Ax.E1Gen

/-!
# Cubes of `SU(σ, H)` in characteristic two

`cubic_witness_unitary_two`: for `D = SU(σ, H)` (`n ≥ 64`) over a finite field of characteristic
two (every fixed field, in particular `K = F_4`), the conclusion of the socle argument of `cubic:socle-witness` holds for a cubic product of twisted natural or dual modules in one twist class. The
layers of the type-`A` filtrations in characteristic two (`cubic:detection`) are simple for the
special unitary groups: the alternating tensors (`alt_simple`, the type `ω₃`), `E1`
(`e1_simple`, the type `ω₁ + ω₂`) and `KA / AA` (`ka_simple`, the type `ω₂ + ω_{n-1}`); the
hypotheses of `StdSimp` on `GamP3` and `Kp / Ap` are void in characteristic two. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.Classical GroupIso.W4SqR
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The simple layers in characteristic two.** -/
theorem stdSimp_two {K : Type} [Field K] (h2 : (2 : K) = 0) {σ : K ≃+* K}
    (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) (hn : 64 ≤ n) : StdSimp σ n := by
  intro ι hι hfix
  refine ⟨fun _ Y hY hYE => e1_simple h2 hσ hσ1 hι hfix hn hY hYE, fun h3 => ?_,
    fun Y hY hA hK => ka_simple hσ hσ1 hι hfix hn hY hA hK, fun h2' => absurd h2 h2'⟩
  exfalso
  have : (1 : K) = 0 := by linear_combination h3 - h2
  exact one_ne_zero this

/-- **Cubes of `SU_n(K)` in one twist class, characteristic two** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`, for the unitary groups over every finite field of characteristic
two). Let `D = SU(σ, H)` (`n ≥ 64`) over a finite field `K` of characteristic `2`, as the one-factor
product `KProd K ns Fm`, and `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` a product of twisted natural or dual
modules whose exponents are congruent modulo the twist period. If a simple subquotient `N/P` of
`T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_unitary_two (hp : p = 2) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.unitary σ H : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.unitary σ H : ClForm K n)]) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.unitary σ H : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  exact cubic_witness_unitary_std (by omega) hV hS
    (stdSimp_two h2 hV.2.1 hV.1 hS.1) s₁ s₂ s₃ h₁₂ h₁₃

end GroupIso.W22Ax
