import GroupIso.ThreeTensor.Alg3.W16Ax.Lower
import GroupIso.ThreeTensor.Alg3.W16Ax.Pos2

/-!
# Simple layers of the tensor cube in characteristic two

For `SL_n(K)` (`n ≥ 8`, any field `K` with `2 = 0`) acting on the tensor cube in coordinates,
the image `Lam2` of the alternating insertion `Λ³V → V^{⊗3}` and the layer `E1 = om(T)` of
`e V^{⊗3}` are simple (`lam2_simple`, `e1_simple`). These are the types `ω₃` and `ω₁ + ω₂` of
`cubic:binary-pure-powers` (the multiplicities `(****)`: `e V^{⊗3}` has two copies of
`L(ω₁ + ω₂)`, `(1 - e) V^{⊗3}` has `L(3ω₁) = V^{[1]} ⊗ V` and the type `ω₃`). As in characteristic
three (`W16Ax/Lower.lean`) the proof uses root elements and permutation matrices only:

* a nonzero invariant subspace contains, after three lowerings into new letters, a vector
  supported on the arrangements of three distinct letters; for `Lam2` it is a multiple of the
  basic symmetric tensor, for `E1` its sum with its image under the transposition of two of the
  letters is a multiple of a basic vector `om(e_a ⊗ e_b ⊗ e_c)` (`e1_pair`);
* basic vectors at index triples with a repeated letter follow from those at distinct letters by
  one more root element (`gen_all`).
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## Generic facts -/

/-- The range of a linear map is spanned by the images of the basis tensors. -/
theorem range_le_span (F : (Idx n → K) →ₗ[K] (Idx n → K)) :
    LinearMap.range F ≤
      Submodule.span K (Set.range fun ι : Idx n => F (tens (ev ι.1) (ev ι.2.1) (ev ι.2.2))) := by
  rintro _ ⟨f, rfl⟩
  rw [← sum_single_eq f, map_sum]
  exact Submodule.sum_mem _ fun ι _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩)

theorem act_perm_tens (σ : Equiv.Perm (Fin n)) (u v w : Fin n → K) :
    act (σ.permMatrix K) (tens u v w) = tens (u ∘ σ) (v ∘ σ) (w ∘ σ) := by
  funext ⟨i, j, k⟩
  rw [act_permMatrix]
  rfl

section Gen

variable (hn : 8 ≤ n) (Gen : (Fin n → K) → (Fin n → K) → (Fin n → K) → (Idx n → K))
  (hadd2 : ∀ u v v' w, Gen u (v + v') w = Gen u v w + Gen u v' w)
  (hadd3 : ∀ u v w w', Gen u v (w + w') = Gen u v w + Gen u v w')
  (hact : ∀ h u v w, act h (Gen u v w) = Gen (h *ᵥ u) (h *ᵥ v) (h *ᵥ w))
  {M : Submodule K (Idx n → K)} (hM : SLInv M)

include hadd3 hact hM in
theorem slot3 {x y a d : Fin n} (hx : x ≠ d) (hy : y ≠ d) (ha : a ≠ d)
    (hG : Gen (ev x) (ev y) (ev d) ∈ M) : Gen (ev x) (ev y) (ev a) ∈ M := by
  have h1 := hM _ (det_transvection_one (K := K) ha) _ hG
  rw [hact, transvection_mulVec_ev, transvection_mulVec_ev, transvection_mulVec_ev] at h1
  simp only [hx, hy, ↓reduceIte, add_zero, one_smul] at h1
  rw [hadd3] at h1
  have := M.sub_mem h1 hG
  rwa [add_sub_cancel_left] at this

include hadd2 hact hM in
theorem slot2 {x z a d : Fin n} (hx : x ≠ d) (hz : z ≠ d) (ha : a ≠ d)
    (hG : Gen (ev x) (ev d) (ev z) ∈ M) : Gen (ev x) (ev a) (ev z) ∈ M := by
  have h1 := hM _ (det_transvection_one (K := K) ha) _ hG
  rw [hact, transvection_mulVec_ev, transvection_mulVec_ev, transvection_mulVec_ev] at h1
  simp only [hx, hz, ↓reduceIte, add_zero, one_smul] at h1
  rw [hadd2] at h1
  have := M.sub_mem h1 hG
  rwa [add_sub_cancel_left] at this

include hn hadd2 hadd3 hact hM in
/-- **Basic vectors at repeated letters from those at distinct letters.** -/
theorem gen_all (hd : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → Gen (ev a) (ev b) (ev c) ∈ M) :
    ∀ a b c : Fin n, Gen (ev a) (ev b) (ev c) ∈ M := by
  have new : ∀ a b : Fin n, ∃ d, a ≠ d ∧ b ≠ d := fun a b => by
    obtain ⟨d, hd⟩ := exists_not_mem [a, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact ⟨d, Ne.symm hd.1, Ne.symm hd.2⟩
  -- the pattern `(x, x, z)`, `x ≠ z`
  have two : ∀ x z : Fin n, x ≠ z → Gen (ev x) (ev x) (ev z) ∈ M := by
    intro x z hxz
    obtain ⟨d, hxd, hzd⟩ := new x z
    exact slot2 Gen hadd2 hact hM hxd hzd hxd (hd x d z hxd hxz (Ne.symm hzd))
  intro a b c
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      obtain ⟨d, had, -⟩ := new a a
      exact slot3 Gen hadd3 hact hM had had had (two a d had)
    · exact two a c hac
  by_cases hac : a = c
  · subst hac
    obtain ⟨d, had, hbd⟩ := new a b
    exact slot3 Gen hadd3 hact hM had hbd had (hd a b d hab had hbd)
  by_cases hbc : b = c
  · subst hbc
    obtain ⟨d, had, hbd⟩ := new a b
    exact slot3 Gen hadd3 hact hM had hbd hbd (hd a b d hab had hbd)
  exact hd a b c hab hac hbc

end Gen

/-! ## Simplicity of `Lam2` -/

section Simple

variable (h2 : (2 : K) = 0) (hn : 8 ≤ n)

theorem ps2_cyc_tens (u v w : Fin n → K) : (ps2 ∘ₗ cyc) (tens u v w) = symv u v w := by
  funext ⟨i, j, k⟩
  simp only [LinearMap.comp_apply, ps2_apply, cyc_apply, tens_apply, symv_apply]
  ring

theorem symv_add3 (u v w w' : Fin n → K) : symv u v (w + w') = symv u v w + symv u v w' := by
  funext ⟨i, j, k⟩; simp only [symv_apply, Pi.add_apply]; ring

include h2 in
theorem lam2_rep {f : Idx n → K} (hf : f ∈ Lam2) (i j : Fin n) : f (i, i, j) = 0 := by
  obtain ⟨g, rfl⟩ := hf
  simp only [LinearMap.comp_apply, ps2_apply, cyc_apply]
  linear_combination (g (i, i, j) + g (j, i, i) + g (i, j, i)) * h2

include h2 hn in
/-- **`Lam2` is simple** for `SL_n(K)`, `n ≥ 8`, `2 = 0` (`cubic:binary-pure-powers`: the summand
`(1 - e) V^{⊗3}` has the single type `ω₃` outside the quadratic list). -/
theorem lam2_simple {M : Submodule K (Idx n → K)} (hM : SLInv M) (hML : M ≤ Lam2) :
    M = ⊥ ∨ M = Lam2 := by
  by_cases hne : M = ⊥
  · exact Or.inl hne
  right
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨a₁, a₂, a₃⟩, hfa⟩ := Function.ne_iff.1 hf0
  simp only [Pi.zero_apply] at hfa
  have hfG : f ∈ Gam3 := lam2_le_gam3 (hML hfM)
  have zr := gam_zero_rep hfG (lam2_rep h2 (hML hfM))
  have h12 : a₁ ≠ a₂ := fun e => hfa (by subst e; exact lam2_rep h2 (hML hfM) a₁ a₃)
  have h13 : a₁ ≠ a₃ := fun e => hfa (by subst e; exact (zr a₂ a₁).2)
  have h23 : a₂ ≠ a₃ := fun e => hfa (by subst e; exact (zr a₁ a₂).1)
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hnew⟩ := exists_three_new hn a₁ a₂ a₃
  obtain ⟨g, hgM, v₁, v₂, v₃, hgv⟩ := lower3 hM hc₁₂ hc₁₃ hc₂₃ hnew hfM
  have hgG : g ∈ Gam3 := lam2_le_gam3 (hML hgM)
  have e := sym_eq_of_support hc₁₂ hc₁₃ hc₂₃ hgG v₁ v₂ v₃
  have hc : g (c₁, c₂, c₃) ≠ 0 := by rw [hgv]; exact hfa
  set l := g (c₁, c₂, c₃) with hl
  have hcM : symv (ev c₁) (ev c₂) (ev c₃) ∈ M := by
    have key : symv (ev c₁) (ev c₂) (ev c₃) = l⁻¹ • g := by
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [key]
    exact M.smul_mem _ hgM
  have hdist : ∀ b₁ b₂ b₃ : Fin n, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      symv (ev b₁) (ev b₂) (ev b₃) ∈ M := by
    intro b₁ b₂ b₃ e₁₂ e₁₃ e₂₃
    obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := exists_perm3 (K := K) hn e₁₂ e₁₃ e₂₃ hc₁₂ hc₁₃ hc₂₃
    have := hM _ hσ _ hcM
    rwa [act_perm_symv, h₁, h₂, h₃] at this
  have hall := gen_all hn symv symv_add2 symv_add3 act_symv hM hdist
  refine le_antisymm hML ((range_le_span _).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨b₁, b₂, b₃⟩, rfl⟩
  simp only [SetLike.mem_coe, ps2_cyc_tens]
  exact hall b₁ b₂ b₃

/-! ## Simplicity of `E1` -/

/-- The basic vectors of `E1`. -/
def omT (u v w : Fin n → K) : Idx n → K := om (tens u v w)

theorem omT_add2 (u v v' w : Fin n → K) : omT u (v + v') w = omT u v w + omT u v' w := by
  funext ⟨i, j, k⟩; simp only [omT, om_apply, tens_apply, Pi.add_apply]; ring

theorem omT_add3 (u v w w' : Fin n → K) : omT u v (w + w') = omT u v w + omT u v w' := by
  funext ⟨i, j, k⟩; simp only [omT, om_apply, tens_apply, Pi.add_apply]; ring

theorem act_omT (h : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    act h (omT u v w) = omT (h *ᵥ u) (h *ᵥ v) (h *ᵥ w) := by
  rw [omT, ← om_act, act_tens]; rfl

theorem act_perm_omT (σ : Equiv.Perm (Fin n)) (u v w : Fin n → K) :
    act (σ.permMatrix K) (omT u v w) = omT (u ∘ σ) (v ∘ σ) (w ∘ σ) := by
  rw [omT, ← om_act, act_perm_tens]; rfl

include h2 in
/-- A vector of `E2 ∩ Tp3` supported on the arrangements of three distinct letters, plus its image
under the transposition of the last two letters, is a multiple of the basic vector. -/
theorem e1_pair {c₁ c₂ c₃ : Fin n} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {τ : Equiv.Perm (Fin n)} (hτ₁ : τ c₁ = c₁) (hτ₂ : τ c₂ = c₃) (hτ₃ : τ c₃ = c₂)
    {g : Idx n → K} (hE : g ∈ E2) (hT : g ∈ Tp3) (v₁ : VOff c₁ g) (v₂ : VOff c₂ g)
    (v₃ : VOff c₃ g) :
    g + act (τ.permMatrix K) g = g (c₁, c₂, c₃) • omT (ev c₁) (ev c₂) (ev c₃) := by
  have hT' := mem_Tp3.1 hT
  have hc : g (c₁, c₂, c₃) + g (c₃, c₁, c₂) + g (c₂, c₃, c₁) = 0 := by
    rw [E2, LinearMap.mem_ker] at hE
    exact congrFun hE (c₁, c₂, c₃)
  have t1 : ∀ x, τ x = c₁ ↔ x = c₁ := fun x => by rw [← hτ₁, τ.injective.eq_iff, hτ₁]
  have t2 : ∀ x, τ x = c₃ ↔ x = c₂ := fun x => by rw [← hτ₂, τ.injective.eq_iff]
  have t3 : ∀ x, τ x = c₂ ↔ x = c₃ := fun x => by rw [← hτ₃, τ.injective.eq_iff]
  have hγ : g (c₃, c₁, c₂) = g (c₁, c₂, c₃) + g (c₂, c₃, c₁) := by
    linear_combination hc - (g (c₁, c₂, c₃) + g (c₂, c₃, c₁)) * h2
  have a1 : g (c₁, c₃, c₂) = g (c₁, c₂, c₃) := hT' c₁ c₂ c₃
  have b1 : g (c₂, c₁, c₃) = g (c₂, c₃, c₁) := hT' c₂ c₃ c₁
  have g1 : g (c₃, c₂, c₁) = g (c₃, c₁, c₂) := hT' c₃ c₁ c₂
  funext ι
  rw [Pi.add_apply, act_permMatrix, Pi.smul_apply, smul_eq_mul]
  by_cases e₁ : Has c₁ ι
  · by_cases e₂ : Has c₂ ι
    · by_cases e₃ : Has c₃ ι
      · rcases has3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hτ₁, hτ₂, hτ₃, omT, om_apply, tens_apply, ev_apply, h₁₂, h₁₃, h₂₃,
            Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃, ↓reduceIte, mul_one, mul_zero,
            add_zero, zero_add, a1, b1, g1, hγ] <;>
          first
          | ring1
          | linear_combination g (c₁, c₂, c₃) * h2
          | linear_combination g (c₂, c₃, c₁) * h2

      · obtain ⟨i, j, k⟩ := ι
        simp only [Has, not_or] at e₃
        rw [v₃ _ (by simp only [Has, not_or]; exact e₃), v₂ _ (by
          simp only [Has, not_or, t3]; exact e₃)]
        simp [omT, om_apply, ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [Has, not_or] at e₂
      rw [v₂ _ (by simp only [Has, not_or]; exact e₂), v₃ _ (by
        simp only [Has, not_or, t2]; exact e₂)]
      simp [omT, om_apply, ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [Has, not_or] at e₁
    rw [v₁ _ (by simp only [Has, not_or]; exact e₁), v₁ _ (by
      simp only [Has, not_or, t1]; exact e₁)]
    simp [omT, om_apply, ev_apply, e₁.1, e₁.2.1, e₁.2.2]

include h2 hn in
/-- **`E1` is simple** for `SL_n(K)`, `n ≥ 8`, `2 = 0` (`cubic:binary-pure-powers`: the summand
`e V^{⊗3}` has only the type `ω₁ + ω₂` outside the quadratic list). -/
theorem e1_simple {M : Submodule K (Idx n → K)} (hM : SLInv M) (hML : M ≤ E1) :
    M = ⊥ ∨ M = E1 := by
  by_cases hne : M = ⊥
  · exact Or.inl hne
  right
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨x, y, z⟩, hfx⟩ := Function.ne_iff.1 hf0
  simp only [Pi.zero_apply] at hfx
  obtain ⟨hfE, hfT⟩ := e1_le h2 (hML hfM)
  have rep := e2tp_rep h2 hfE hfT
  -- a nonzero value at three distinct letters
  obtain ⟨f', hf'M, a₁, a₂, a₃, -, -, -, hfa⟩ : ∃ f' ∈ M, ∃ a₁ a₂ a₃ : Fin n, a₁ ≠ a₂ ∧
      a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ f' (a₁, a₂, a₃) ≠ 0 := by
    have pat : ∀ a b : Fin n, a ≠ b → f (a, a, b) ≠ 0 → ∃ f' ∈ M, ∃ a₁ a₂ a₃ : Fin n,
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ f' (a₁, a₂, a₃) ≠ 0 := by
      intro a b hab hv
      obtain ⟨d, hd⟩ := exists_not_mem [a, b] (by simp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      refine ⟨nop d a f, nop_mem hM hd.1 hfM, d, a, b, hd.1, hd.2, hab, ?_⟩
      rw [nop_eval1 (Ne.symm hd.1) (Ne.symm hd.2)]
      exact hv
    by_cases exy : x = y
    · subst exy
      by_cases exz : x = z
      · subst exz; exact absurd (e2_diag h2 hfE x) hfx
      · exact pat x z exz hfx
    by_cases exz : x = z
    · subst exz
      exact pat x y exy (by rw [← (rep x y).2]; exact hfx)
    by_cases eyz : y = z
    · subst eyz; exact absurd (rep y x).1 hfx
    exact ⟨f, hfM, x, y, z, exy, exz, eyz, hfx⟩
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hnew⟩ := exists_three_new hn a₁ a₂ a₃
  obtain ⟨g, hgM, v₁, v₂, v₃, hgv⟩ := lower3 hM hc₁₂ hc₁₃ hc₂₃ hnew hf'M
  obtain ⟨hgE, hgT⟩ := e1_le h2 (hML hgM)
  obtain ⟨τ, hτ, hτl⟩ := exists_even_perm hn ![c₁, c₂, c₃] ![c₁, c₃, c₂]
    (inj3 hc₁₂ hc₁₃ hc₂₃) (inj3 hc₁₃ hc₁₂ (Ne.symm hc₂₃))
  have e := e1_pair h2 hc₁₂ hc₁₃ hc₂₃ (hτl 0) (hτl 1) (hτl 2) hgE hgT v₁ v₂ v₃
  have hpair : g + act (τ.permMatrix K) g ∈ M :=
    M.add_mem hgM (hM _ (det_permMatrix_even hτ) _ hgM)
  have hc : g (c₁, c₂, c₃) ≠ 0 := by rw [hgv]; exact hfa
  set l := g (c₁, c₂, c₃) with hl
  have hcM : omT (ev c₁) (ev c₂) (ev c₃) ∈ M := by
    have key : omT (ev c₁) (ev c₂) (ev c₃) = l⁻¹ • (g + act (τ.permMatrix K) g) := by
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [key]
    exact M.smul_mem _ hpair
  have hdist : ∀ b₁ b₂ b₃ : Fin n, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      omT (ev b₁) (ev b₂) (ev b₃) ∈ M := by
    intro b₁ b₂ b₃ e₁₂ e₁₃ e₂₃
    obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := exists_perm3 (K := K) hn e₁₂ e₁₃ e₂₃ hc₁₂ hc₁₃ hc₂₃
    have := hM _ hσ _ hcM
    rwa [act_perm_omT, h₁, h₂, h₃] at this
  have hall := gen_all hn omT omT_add2 omT_add3 act_omT hM hdist
  refine le_antisymm hML ((range_le_span _).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨b₁, b₂, b₃⟩, rfl⟩
  exact hall b₁ b₂ b₃

end Simple

end GroupIso.W16Ax
