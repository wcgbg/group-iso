import GroupIso.ThreeTensor.Alg3.W12Ax.MWitness

/-!
# Cubes of `SL_n(K)` in characteristic `p > 3`, all positions

* `cubic_witness_linear_mixed`: the mixed type-`A` products (natural and dual positions, in any
  order) of `SL_n(K)`, `n ≥ 64`, characteristic `p > 3`, one twist class (`cubic:mixed-powers`,
  with `cubic:highest-weight-setup` for two dual positions; the symmetric and alternating summands and the socle
  argument of `cubic:socle-witness`);
* `cubic_witness_linear_all`: together with the pure cube (`GroupIso.W11Ax.cubic_witness_linear`,
  `cubic:detection` for `p > 3`), every cubic product of twisted natural or dual modules of
  `SL_n(K)` in one twist class, `p > 3`. This is the case of `Cited.steinberg_cubic_witness_eqTwist`
  (now the theorem `GroupIso.W11Ax.cubic_witness_eqTwist`) for `F = ClForm.linear`, `p > 3`, which
  is therefore excluded from the residual axiom `steinberg_cubic_witness_eqTwist_rest` (removed in wave 22).
-/

namespace GroupIso.W12Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax Matrix
open scoped TensorProduct Kronecker

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem twistDualHom_not (r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    ((twistDualHom p n r (!d) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)⁻¹)ᵀ := by
  cases d with
  | false =>
    simp only [Bool.not_false, twistDualHom, ite_true, MonoidHom.comp_apply]
    change ((((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [Matrix.coe_units_inv]
    rfl
  | true =>
    simp only [Bool.not_true, twistDualHom, ite_true, MonoidHom.comp_apply]
    change ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (((((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ)⁻¹ᵀ
    rw [Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (twistHom p n r g).isUnit

variable (p) in
/-- The matrix of `g` on a twisted natural (`d = false`) or dual (`d = true`) module. -/
noncomputable def Hm (r : ℕ) (d : Bool)
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.linear : ClForm K n))) :
    Matrix (Fin n) (Fin n) K :=
  ((twistDualHom p n r d (g 0).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

theorem sRep_eq_Hm {s : Slot 1} {r : ℕ}
    (hr : r ≡ s.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.linear : ClForm K n))) :
    sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s g =
      Matrix.mulVecLin (Hm p r s.2.2 g) := by
  obtain ⟨i, r', d⟩ := s
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply LinearMap.ext
  intro v
  simp only [sRep, basicRep, matRep_apply, Matrix.mulVecLin_apply, Hm, MonoidHom.comp_apply]
  rw [twistDualHom_eq_of_modEq hr.symm]
  rfl

theorem sRep_eq_Hm_not {s : Slot 1} {r : ℕ} {d : Bool} (hd : s.2.2 = !d)
    (hr : r ≡ s.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (g : KProd K (fun _ : Fin 1 => n) (fun _ => (ClForm.linear : ClForm K n))) :
    sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s g =
      Matrix.mulVecLin ((Hm p r d g)⁻¹)ᵀ := by
  rw [sRep_eq_Hm hr, hd, Hm, twistDualHom_not]
  rfl

/-- **The witness from coordinates of the cubic product.** -/
theorem witness_cube (hp : 3 < p) (hn : 64 ≤ n) (s₁ s₂ s₃ s : Slot 1)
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
  have h2 : (2 : K) ≠ 0 := by
    have := natCast_ne_zero_of_lt (K := K) (p := p) (k := 2) (by norm_num) (by omega)
    exact_mod_cast this
  refine witness_coords (by omega) (card_ge_five hp) h2 ρT
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s) e
    (Hm p s.2.1 s.2.2) he (fun g => det_phi _ _ (g 0).2) ?_ ?_ (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT s hs h) hs hnd
  · intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) s.2.1 s.2.2 hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  · intro g v
    rw [sRep_eq_Hm (Nat.ModEq.refl _)]
    rfl

/-- **The mixed products of `SL_n(K)` in characteristic `p > 3`** (`cubic:mixed-powers` for odd
`p`, with `cubic:highest-weight-setup` and the socle argument of `cubic:socle-witness`). Let `D = SL_n(K)` (`n ≥ 64`) over a
finite field `K` of characteristic `p > 3`, as the one-factor product `KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural and dual modules with exponents
congruent modulo `[K : F_p]`, neither all natural nor all dual. If a simple subquotient `N/P` of
`T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_mixed (hp : 3 < p) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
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
    refine witness_cube hp hn s₁ s₂ s₃ s₁ (basisT n K).equivFun fun g x => ?_
    simp only [cubeRep, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₁₂, sRep_eq_Hm_not hd₃ h₁₃, ← hd₁₂,
      basisT_equivariant3]
    rfl
  · by_cases hd₁₃ : s₁.2.2 = s₃.2.2
    · -- the odd position is the second
      have hd₂ := hnot _ _ hd₁₂
      refine witness_cube hp hn s₁ s₂ s₃ s₁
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
      refine witness_cube hp hn s₁ s₂ s₃ s₂
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r1 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm_not hd₁ h₁₂.symm, sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₂₃, ← hd₂₃,
        basisT_equivariant3]
      exact act3_r1 _ _ _ _

/-- **Cubes of `SL_n(K)` in one twist class, characteristic `p > 3`** (`cubic:socle-witness`, `cubic:detection`, `cubic:mixed-powers` for `p > 3`): the conclusion of
`GroupIso.W11Ax.cubic_witness_eqTwist` for `F = ClForm.linear` and `p > 3`, for every choice of
natural and dual positions. -/
theorem cubic_witness_linear_all (hp : 3 < p) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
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
  by_cases hd : s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2
  · intro ρT N P hs _
    obtain ⟨Q, hQ, hex, hall⟩ := cubic_witness_linear hp hn s₁ s₂ s₃ h₁₂ h₁₃ hd.1 hd.2 N P hs
    exact ⟨Q, hQ, hex, fun N' P' h₁ h₂ => Or.inr (hall N' P' h₁ h₂)⟩
  · exact cubic_witness_linear_mixed hp hn s₁ s₂ s₃ h₁₂ h₁₃ hd

end Main

end GroupIso.W12Ax
