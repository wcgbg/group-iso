import GroupIso.ThreeTensor.Alg3.W17Ax.Char2
import GroupIso.ThreeTensor.Alg3.W16Ax.SLLow

/-!
# Cubes of `SL_n(K)` in characteristic two and three, all positions

`cubic_witness_linear_le3`: the conclusion of `GroupIso.W11Ax.cubic_witness_eqTwist` for
`F = ClForm.linear` in characteristic `p ≤ 3`, for every choice of natural and dual positions and
every finite field (`F_2` and `F_3` included):

* the pure cubes (three natural or three dual positions): `GroupIso.W16Ax.cubic_witness_linear_low`
  (`cubic:ternary-pure-powers` for `p = 3`, `cubic:binary-pure-powers` for `p = 2`);
* the mixed products in characteristic `3`: `GroupIso.W17Ax.cubic_witness_linear_mixed_odd`
  (`cubic:mixed-powers`, the contraction kernels of the symmetric and alternating summands, simple
  modulo a copy of the natural module by root elements, without the torus);
* the mixed products in characteristic `2`: `GroupIso.W17Ax.cubic_witness_linear_mixed_char2`
  (`cubic:mixed-powers`: the whole product has the single type `ω₂ + ω_{n-1}` outside degree two).

With the case `p > 3` (`GroupIso.W12Ax.cubic_witness_linear_all`) this proves the one-twist-class
statement for `SL_n(K)` in every characteristic, so `SL_n(K)` is excluded from the residual axiom
`steinberg_cubic_witness_eqTwist_rest` (removed in wave 22).
-/

namespace GroupIso.W17Ax

open GroupIso.Classical
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **Cubes of `SL_n(K)` in one twist class, characteristic two or three, all positions**
(`cubic:socle-witness`, `cubic:detection`): the conclusion of `GroupIso.W11Ax.cubic_witness_eqTwist` for
`F = ClForm.linear`, `p ≤ 3`. -/
theorem cubic_witness_linear_le3 (hp : p ≤ 3) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)]) :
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
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hd : s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2
  · exact W16Ax.cubic_witness_linear_low hp hn s₁ s₂ s₃ h₁₂ h₁₃ (Or.inl hd)
  · by_cases h3 : p = 3
    · have h2 : (2 : K) ≠ 0 := W16Ax.two_ne_zero_of (by
        have := CharP.cast_eq_zero K p
        rw [h3] at this
        exact_mod_cast this)
      exact cubic_witness_linear_mixed_odd h2 hn s₁ s₂ s₃ h₁₂ h₁₃ hd
    · exact cubic_witness_linear_mixed_char2 (by omega) hn s₁ s₂ s₃ h₁₂ h₁₃ hd

end GroupIso.W17Ax
