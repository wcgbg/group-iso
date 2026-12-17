import GroupIso.ThreeTensor.Alg3.W12Ax.MLinear

/-!
# Mixed products of `SL_n(K)` in characteristic three, `|K| ≥ 9`

The proof of the mixed type-`A` products in `W12Ax/MLinear.lean` (`cubic:mixed-powers`: split the
two natural positions by `(1 ± (12))/2`; the contraction kernels `Kp`, `Km` of the symmetric and
alternating summands are simple modulo a copy of the natural module) uses the characteristic only
through `2 ≠ 0` and through the diagonal torus, which separates the weights of the product when
`|K| ≥ 5`. So it applies verbatim in characteristic `3` when `|K| ≥ 9`
(`cubic_witness_linear_mixed_q`); this file restates `GroupIso.W12Ax.witness_cube` and
`GroupIso.W12Ax.cubic_witness_linear_mixed` with these hypotheses in place of `p > 3`. For
`K = F_3` the torus `{±1}` does not separate the weights, and the case remains in the residual
axiom `steinberg_cubic_witness_eqTwist_rest` (removed in wave 22).
-/

namespace GroupIso.W16Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The witness from coordinates of the cubic product** (`|K| ≥ 5`, `2 ≠ 0`). -/
theorem witness_cube_q (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0) (hn : 64 ≤ n)
    (s₁ s₂ s₃ s : Slot 1)
    (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (Idx n → K))
    (he : ∀ g x, e (cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃) g x) =
        actM (Hm p s.2.1 s.2.2 g) (e x)) :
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
  classical
  intro ρT N P hs hnd
  refine witness_coords (by omega) hq h2 ρT
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s) e
    (Hm p s.2.1 s.2.2) he (fun g => det_phi _ _ (g 0).2) ?_ ?_ (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT s hs h) hs hnd
  · intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) s.2.1 s.2.2 hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  · intro g v
    rw [sRep_eq_Hm (Nat.ModEq.refl _)]
    rfl

/-- **The mixed products of `SL_n(K)` over a field with `|K| ≥ 5` and `2 ≠ 0`** (`cubic:mixed-powers` for odd `p`, with `cubic:highest-weight-setup` and the socle argument of `cubic:socle-witness`). Let
`D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of odd characteristic with at least `5` elements
(in characteristic `3`: `|K| ≥ 9`), as the one-factor product `KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural and dual modules with exponents
congruent modulo `[K : F_p]`, neither all natural nor all dual. If a simple subquotient `N/P` of
`T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_mixed_q (hq : 5 ≤ Fintype.card K) (h2 : (2 : K) ≠ 0) (hn : 64 ≤ n)
    (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (hmix : ¬(s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2)) :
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
  have h₂₃ : s₂.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)] :=
    h₁₂.symm.trans h₁₃
  have hnot : ∀ a b : Bool, a ≠ b → b = !a := by decide
  by_cases hd₁₂ : s₁.2.2 = s₂.2.2
  · -- the dual or natural odd position is the third
    have hd₃ := hnot _ _ (fun h => hmix ⟨hd₁₂, h⟩)
    refine witness_cube_q hq h2 hn s₁ s₂ s₃ s₁ (basisT n K).equivFun fun g x => ?_
    simp only [cubeRep, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₁₂, sRep_eq_Hm_not hd₃ h₁₃, ← hd₁₂,
      basisT_equivariant3]
    rfl
  · by_cases hd₁₃ : s₁.2.2 = s₃.2.2
    · -- the odd position is the second
      have hd₂ := hnot _ _ hd₁₂
      refine witness_cube_q hq h2 hn s₁ s₂ s₃ s₁
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r23 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm_not hd₂ h₁₂, sRep_eq_Hm h₁₃, ← hd₁₃,
        basisT_equivariant3]
      exact act3_r23 _ _ _ _
    · -- the odd position is the first
      have hd₂₃ : s₂.2.2 = s₃.2.2 := by
        revert hd₁₂ hd₁₃; cases s₁.2.2 <;> cases s₂.2.2 <;> cases s₃.2.2 <;> decide
      have hd₁ : s₁.2.2 = !s₂.2.2 := by
        have := hnot _ _ (Ne.symm hd₁₂); exact this
      refine witness_cube_q hq h2 hn s₁ s₂ s₃ s₂
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r1 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm_not hd₁ h₁₂.symm, sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₂₃, ← hd₂₃,
        basisT_equivariant3]
      exact act3_r1 _ _ _ _

end Main

end GroupIso.W16Ax
