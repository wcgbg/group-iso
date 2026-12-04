import GroupIso.ThreeTensor.Alg3.W22Ax.UCubeTwo
import GroupIso.ThreeTensor.Alg3.W22Ax.GamGen
import GroupIso.Cited.Structural.SteinbergCubic

/-!
# Cubes of `SU(σ, H)` over `F_9`

`cubic_witness_unitary_three`: for `D = SU(σ, H)` (`n ≥ 64`) over a finite field of characteristic
three whose fixed field `K^σ` has at most three elements (`K = F_9`), the conclusion of the socle
argument of `cubic:socle-witness` holds for a cubic product of twisted natural or dual modules in
one twist class. The layers of the type-`A` filtrations in characteristic three (`cubic:detection`) are simple for the special unitary groups: the alternating tensors
(`alt_simple`, the type `ω₃`), `GamP3` (`gam_simple`, the type `ω₁ + ω₂`) and `KA / AA`
(`ka_simple`, the type `ω₂ + ω_{n-1}`) are proved by root elements; for `Kp / Ap` (the type
`2ω₁ + ω_{n-1}`) the restriction of the simple `SL_n`-module to `SU_n(3)` is Steinberg's
restriction theorem (`Cited.steinberg_su_mixed_restrict`, `cubic:finite-restriction`).
-/

namespace GroupIso.W22Ax

open GroupIso.Classical GroupIso.W4SqR
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The simple layers over `F_9`.** -/
theorem stdSimp_three {K : Type} [Field K] [Fintype K] (h3 : (3 : K) = 0) {σ : K ≃+* K}
    (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    (hfix3 : Nat.card {x : K // σ x = x} ≤ 3) (hn : 64 ≤ n) : StdSimp σ n := by
  intro ι hι hfix
  refine ⟨fun h2 => ?_, fun _ Y hY hYG => gam_simple h3 hσ hσ1 hι hfix hn hY hYG,
    fun Y hY hA hK => ka_simple hσ hσ1 hι hfix hn hY hA hK,
    fun _ Y hY hA hK => Cited.steinberg_su_mixed_restrict h3 σ hσ hσ1 hfix3 ι hι hfix hn Y
      (fun h h1 h2 => hY h ⟨h1, h2⟩) hA hK⟩
  exfalso
  have : (1 : K) = 0 := by linear_combination h3 - h2
  exact one_ne_zero this

/-- **Cubes of `SU_n(K)` in one twist class over `F_9`** (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). Let `D = SU(σ, H)` (`n ≥ 64`) over a finite field `K` of characteristic `3` whose
fixed field of `σ` has at most three elements, as the one-factor product `KProd K ns Fm`, and
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` a product of twisted natural or dual modules whose exponents are
congruent modulo the twist period. If a simple subquotient `N/P` of `T` does not occur in degree at
most two, there is a `D`-submodule `Q ≤ T` that has a simple subquotient isomorphic to `N/P` and
every simple subquotient of which occurs in degree at most two or is isomorphic to `N/P`. -/
theorem cubic_witness_unitary_three (hp : p = 3) {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (hfix3 : Nat.card {x : K // σ x = x} ≤ 3) (s₁ s₂ s₃ : Slot 1)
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
  have h3 : (3 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  exact cubic_witness_unitary_std (by omega) hV hS
    (stdSimp_three h3 hV.2.1 hV.1 hfix3 hS.1) s₁ s₂ s₃ h₁₂ h₁₃

end GroupIso.W22Ax
