import GroupIso.ThreeTensor.Alg3.W17Ax.SimpleP
import GroupIso.ThreeTensor.Alg3.W12Ax.MLinear

/-!
# Mixed products of `SL_n(K)` in odd characteristic, every finite field

The proof of the mixed type-`A` products in `W12Ax/MWitness.lean` and `W12Ax/MLinear.lean`
(`cubic:mixed-powers`: split the two natural positions by `(1 ± (12))/2`; the contraction kernels
`Kp`, `Km` of the symmetric and alternating summands are the actual submodules, simple modulo a
copy of the natural module) used the diagonal torus, hence `|K| ≥ 5`, only for the simplicity of
`Kp / Ap` and `Km / Am`. These are now proved by root elements and permutation matrices over any
field with `2 ≠ 0` (`GroupIso.W17Ax.simpleP`, `GroupIso.W17Ax.simpleA`), so the argument applies
in characteristic `3` over `F_3` as well (`cubic_witness_linear_mixed_odd`). This file restates
`GroupIso.W12Ax.witness_coords`, `GroupIso.W16Ax.witness_cube_q` and
`GroupIso.W16Ax.cubic_witness_linear_mixed_q` without the hypothesis on `|K|`.
-/

namespace GroupIso.W17Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

section Transfer

variable {K : Type} [Field K] {n : ℕ} {G W : Type*} [Group G]
  [AddCommGroup W] [Module K W]

/-- **The mixed product in coordinates gives the witness**, over any field with `2 ≠ 0`
(`GroupIso.W12Ax.witness_coords` without the hypothesis `|K| ≥ 5`). If a representation `ρ` of `G` is, in
coordinates `e`, the mixed product `V ⊗ V ⊗ V^*` of `SL_n(K)` through a map `H` onto `SL_n(K)`,
and `σ` is the natural module through `H`, then every simple subquotient of `ρ` that is not of
degree type (`Deg`, implied by an isomorphism with a simple subquotient of `σ`) has an actual
submodule witness. -/
theorem witness_coords_any (hn : 8 ≤ n) (h2 : (2 : K) ≠ 0)
    (ρ : Representation K G W) (σ : Representation K G (Fin n → K)) (e : W ≃ₗ[K] (Idx n → K))
    (H : G → Matrix (Fin n) (Fin n) K) (he : ∀ g x, e (ρ g x) = actM (H g) (e x))
    (hdet : ∀ g, (H g).det = 1) (hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h)
    (hσ : ∀ g v, σ g v = H g *ᵥ v) (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have he' : ∀ g y, ρ g (e.symm y) = e.symm (actM (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let c : W →ₗ[K] (Fin n → K) := con ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hc : ∀ g x, c (ρ g x) = σ g (c x) := fun g x => by
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, he, con_actM (hdet g), hσ]
  let π : W →ₗ[K] W := (e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ pm ∘ₗ (e : W →ₗ[K] Idx n → K)
  have hπ : ∀ g x, π (ρ g x) = ρ g (π x) := fun g x => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, he, pm_actM, he']
  have hπker : ∀ x, π x = 0 → x ∈ Tp.comap (e : W →ₗ[K] Idx n → K) := fun x h0 => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact mem_Tp_of_pm h2 h0
  have hπT : ∀ x, π x ∈ Tm.comap (e : W →ₗ[K] Idx n → K) := fun x => by
    change e (e.symm (pm (e x))) ∈ Tm
    rw [LinearEquiv.apply_symm_apply]
    exact pm_mem_Tm _
  have hins : ∀ s : K, ∀ g v, (e.symm : (Idx n → K) →ₗ[K] W) (insS s (σ g v)) =
      ρ g ((e.symm : (Idx n → K) →ₗ[K] W) (insS s v)) := fun s g v => by
    simp only [LinearEquiv.coe_coe, he', hσ, insS_actM (hdet g)]
  have hinj : ∀ s : K, Function.Injective
      ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := fun s =>
    e.symm.injective.comp (insS_injective (by omega) s)
  have hrange : ∀ (s : K) (A : Submodule K (Idx n → K)), A ≤ LinearMap.range (insS s) →
      A.comap (e : W →ₗ[K] Idx n → K) ≤ LinearMap.range ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insS s) := by
    intro s A hA x hx
    obtain ⟨v, hv⟩ := hA hx
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  have Hp : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insP) (Tp.comap (e : W →ₗ[K] Idx n → K)) (Kp.comap (e : W →ₗ[K] Idx n → K))
      (Ap.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Kp, inv_comap e he hdet slInv_Ap,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj 1, hins 1, hrange 1 Ap inf_le_right, ?_⟩
    exact simple_comap e he hsurj (fun Y hY h1 h3 => simpleP h2 hn hY h1 h3)
  have Hm : Half ρ σ c ((e.symm : (Idx n → K) →ₗ[K] W) ∘ₗ insM) (Tm.comap (e : W →ₗ[K] Idx n → K)) (Km.comap (e : W →ₗ[K] Idx n → K))
      (Am.comap (e : W →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_Km, inv_comap e he hdet slInv_Am,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, hinj (-1), hins (-1), hrange (-1) Am inf_le_right, ?_⟩
    exact simple_comap e he hsurj (fun Y hY h1 h3 => by
      rw [← AA_eq_Am h2] at h1 ⊢
      rw [← KA_eq_Km h2] at h3 ⊢
      exact simpleA hn hY h1 h3)
  exact witness_two Deg hDeg hc (inv_comap e he hdet slInv_Tp) π hπ hπker hπT Hp Hm hs hnd

end Transfer

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The witness from coordinates of the cubic product** (`2 ≠ 0`). -/
theorem witness_cube_odd (h2 : (2 : K) ≠ 0) (hn : 64 ≤ n)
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
  refine witness_coords_any (by omega) h2 ρT
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s) e
    (Hm p s.2.1 s.2.2) he (fun g => det_phi _ _ (g 0).2) ?_ ?_ (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT s hs h) hs hnd
  · intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) s.2.1 s.2.2 hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  · intro g v
    rw [sRep_eq_Hm (Nat.ModEq.refl _)]
    rfl

/-- **The mixed products of `SL_n(K)` in odd characteristic** (`cubic:mixed-powers` for odd `p`,
with `cubic:highest-weight-setup` and the socle argument of `cubic:socle-witness`). Let `D = SL_n(K)` (`n ≥ 64`) over a
finite field `K` of odd characteristic (`F_3` included), as the one-factor product
`KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural and dual modules with exponents
congruent modulo `[K : F_p]`, neither all natural nor all dual. If a simple subquotient `N/P` of
`T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_mixed_odd (h2 : (2 : K) ≠ 0) (hn : 64 ≤ n)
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
    refine witness_cube_odd h2 hn s₁ s₂ s₃ s₁ (basisT n K).equivFun fun g x => ?_
    simp only [cubeRep, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₁₂, sRep_eq_Hm_not hd₃ h₁₃, ← hd₁₂,
      basisT_equivariant3]
    rfl
  · by_cases hd₁₃ : s₁.2.2 = s₃.2.2
    · -- the odd position is the second
      have hd₂ := hnot _ _ hd₁₂
      refine witness_cube_odd h2 hn s₁ s₂ s₃ s₁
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
      refine witness_cube_odd h2 hn s₁ s₂ s₃ s₂
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r1 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm_not hd₁ h₁₂.symm, sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₂₃, ← hd₂₃,
        basisT_equivariant3]
      exact act3_r1 _ _ _ _

end Main

end GroupIso.W17Ax
