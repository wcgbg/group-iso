import GroupIso.ThreeTensor.Alg3.W16Ax.Linear3
import GroupIso.ThreeTensor.Alg3.W16Ax.Mixed3

/-!
# Cubes of `SL_n(K)` in characteristic three

`cubic_witness_linear_three`: the conclusion of `GroupIso.W11Ax.cubic_witness_eqTwist` for
`F = ClForm.linear` in characteristic `3`, for the pure cubes (three natural or three dual
positions, any finite field: `cubic_witness_linear_char3`, `cubic:ternary-pure-powers`) and for the mixed
products when `|K| ≥ 9` (`cubic_witness_linear_mixed_q`, `cubic:mixed-powers` for odd `p`). These
cases are excluded from the residual axiom `steinberg_cubic_witness_eqTwist_rest` (removed in wave 22).
-/

namespace GroupIso.W16Ax

open GroupIso.Classical
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **Cubes of `SL_n(K)` in one twist class, characteristic three** (`cubic:socle-witness`, `cubic:ternary-pure-powers`, `cubic:mixed-powers`): the conclusion of `GroupIso.W11Ax.cubic_witness_eqTwist` for
`F = ClForm.linear`, `p = 3`, when the three positions are all natural or all dual, or when
`|K| ≥ 5`. -/
theorem cubic_witness_linear_three (hp : p = 3) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (hcase : (s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2) ∨ 5 ≤ Fintype.card K) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  by_cases hd : s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2
  · exact cubic_witness_linear_char3 hp hn s₁ s₂ s₃ h₁₂ h₁₃ hd.1 hd.2
  · have hq : 5 ≤ Fintype.card K := hcase.resolve_left hd
    have h2 : (2 : K) ≠ 0 := two_ne_zero_of (by
      have := CharP.cast_eq_zero K p
      rw [hp] at this
      exact_mod_cast this)
    exact cubic_witness_linear_mixed_q hq h2 hn s₁ s₂ s₃ h₁₂ h₁₃ hd

end GroupIso.W16Ax
