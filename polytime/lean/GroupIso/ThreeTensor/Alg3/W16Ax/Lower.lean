import GroupIso.ThreeTensor.Alg3.W16Ax.Pos

/-!
# Simple layers of the tensor cube in characteristic three

For `SL_n(K)` (`n ≥ 8`, any field `K` with `3 = 0`) acting on the tensor cube in coordinates
(`GroupIso.W11Ax.act`), the image `Lam3` of the alternating insertion `Λ³V → V^{⊗3}` and the
invariant tensors with zero diagonal `GamP3` (the kernel of `Γ³V → V^{[1]}`) are simple
(`lam3_simple`, `gamP3_simple`). These are the simple types `ω₃` and `ω₁ + ω₂` of `cubic:detection` ("Use the actual invariant-tensor submodule `Γ³V = (V^{⊗3})^{S_3}` and the image of the
alternating insertion `Λ³V ↪ V^{⊗3}`"). The proof uses no weights, so it holds for every finite
field of characteristic `3`, including `F_3`, where the diagonal torus does not separate weights:

* root elements `x = 1 + E_{ca}` lower a letter: `x - 1` kills the index triples without `c` and
  keeps vanishing off a letter other than `a` (`nop_lacks`, `nop_keep`);
* three lowerings `a_m ↦ c_m` into new letters carry a nonzero value at a triple of distinct letters
  `(a₁, a₂, a₃)` to a vector supported on the permutations of `(c₁, c₂, c₃)`, hence a multiple of
  the basic alternating, resp. symmetric, tensor (`lower3`, `alt_eq_of_support`,
  `sym_eq_of_support`);
* even permutation matrices move the letters, and for `Γ³V` one more root element produces the
  basic tensors with a repeated letter (`symv_rep_mem`);
* these basic tensors span `cyc(Tm3)` and `cyc(Tp3)` (`lam3_le_span`, `gamP3_le_span`).
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## Decomposable tensors -/

/-- The tensor `u ⊗ v ⊗ w` in coordinates. -/
def tens (u v w : Fin n → K) : Idx n → K := fun ι => u ι.1 * v ι.2.1 * w ι.2.2

@[simp] theorem tens_apply (u v w : Fin n → K) (i j k : Fin n) :
    tens u v w (i, j, k) = u i * v j * w k := rfl

theorem act_tens (h : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    act h (tens u v w) = tens (h *ᵥ u) (h *ᵥ v) (h *ᵥ w) := by
  funext ⟨i, j, k⟩
  rw [act_apply]
  simp only [tens_apply, mulVec, dotProduct]
  have e3 : ∀ a b, ∑ c, h k c * (u a * v b * w c) = u a * v b * ∑ c, h k c * w c := fun a b => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [e3]
  have e2 : ∀ a, ∑ b, h j b * (u a * v b * ∑ c, h k c * w c) =
      u a * (∑ c, h k c * w c) * ∑ b, h j b * v b := fun a => by
    rw [Finset.mul_sum Finset.univ (fun b => h j b * v b)]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e2]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The basic alternating tensor `cyc(u ⊗ v ⊗ w - u ⊗ w ⊗ v)`. -/
def altv (u v w : Fin n → K) : Idx n → K := cyc (tens u v w - tens u w v)

/-- The basic symmetric tensor `cyc(u ⊗ v ⊗ w + u ⊗ w ⊗ v)`. -/
def symv (u v w : Fin n → K) : Idx n → K := cyc (tens u v w + tens u w v)

theorem altv_apply (u v w : Fin n → K) (i j k : Fin n) :
    altv u v w (i, j, k) = u i * v j * w k - u i * w j * v k + (u k * v i * w j - u k * w i * v j)
      + (u j * v k * w i - u j * w k * v i) := rfl

theorem symv_apply (u v w : Fin n → K) (i j k : Fin n) :
    symv u v w (i, j, k) = u i * v j * w k + u i * w j * v k + (u k * v i * w j + u k * w i * v j)
      + (u j * v k * w i + u j * w k * v i) := rfl

theorem tens_sub_mem_Tm3 (u v w : Fin n → K) : tens u v w - tens u w v ∈ Tm3 :=
  mem_Tm3.2 fun i j k => by simp only [Pi.sub_apply, tens_apply]; ring

theorem tens_add_mem_Tp3 (u v w : Fin n → K) : tens u v w + tens u w v ∈ Tp3 :=
  mem_Tp3.2 fun i j k => by simp only [Pi.add_apply, tens_apply]; ring

theorem altv_mem_lam3 (u v w : Fin n → K) : altv u v w ∈ Lam3 :=
  ⟨_, tens_sub_mem_Tm3 u v w, rfl⟩

theorem symv_mem_gamP3 (u v w : Fin n → K) : symv u v w ∈ GamP3 :=
  ⟨_, tens_add_mem_Tp3 u v w, rfl⟩

theorem act_altv (h : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    act h (altv u v w) = altv (h *ᵥ u) (h *ᵥ v) (h *ᵥ w) := by
  rw [altv, ← cyc_act, map_sub, act_tens, act_tens]
  rfl

theorem act_symv (h : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    act h (symv u v w) = symv (h *ᵥ u) (h *ᵥ v) (h *ᵥ w) := by
  rw [symv, ← cyc_act, map_add, act_tens, act_tens]
  rfl

theorem act_perm_altv (σ : Equiv.Perm (Fin n)) (u v w : Fin n → K) :
    act (σ.permMatrix K) (altv u v w) = altv (u ∘ σ) (v ∘ σ) (w ∘ σ) := by
  funext ⟨i, j, k⟩
  rw [act_permMatrix, altv_apply, altv_apply]
  rfl

theorem act_perm_symv (σ : Equiv.Perm (Fin n)) (u v w : Fin n → K) :
    act (σ.permMatrix K) (symv u v w) = symv (u ∘ σ) (v ∘ σ) (w ∘ σ) := by
  funext ⟨i, j, k⟩
  rw [act_permMatrix, symv_apply, symv_apply]
  rfl

/-- The basis vector `e_a`. -/
abbrev ev (a : Fin n) : Fin n → K := Pi.single a 1

theorem ev_apply (a i : Fin n) : (ev a : Fin n → K) i = if i = a then 1 else 0 := by
  simp [ev, Pi.single_apply]

theorem ev_comp_perm {σ : Equiv.Perm (Fin n)} {a b : Fin n} (h : σ b = a) :
    (ev a : Fin n → K) ∘ σ = ev b := by
  funext x
  simp only [Function.comp_apply, ev_apply, ← h, σ.injective.eq_iff]

/-! ## Spanning -/

theorem sum_single_eq (f : Idx n → K) : ∑ ι, f ι • tens (ev ι.1) (ev ι.2.1) (ev ι.2.2) = f := by
  conv_rhs => rw [← Finset.univ_sum_single f]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ => ?_
  funext ⟨i, j, k⟩
  simp only [Pi.smul_apply, tens_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : k = c <;> simp [h1, h2, h3]

theorem sw_tens (u v w : Fin n → K) : sw (tens u v w) = tens u w v := by
  funext ⟨i, j, k⟩
  simp only [sw_apply, tens_apply]
  ring

/-- **The basic alternating tensors span `cyc(Tm3)`** (`2 ≠ 0`). -/
theorem lam3_le_span (h2 : (2 : K) ≠ 0) :
    (Lam3 : Submodule K (Idx n → K)) ≤
      Submodule.span K (Set.range fun ι : Idx n => altv (ev ι.1) (ev ι.2.1) (ev ι.2.2)) := by
  rintro _ ⟨f, hf, rfl⟩
  have hsw : sw f = -f := by
    funext ⟨i, j, k⟩
    simp [mem_Tm3.1 hf i j k]
  have key : f = (2 : K)⁻¹ • ∑ ι, f ι • (tens (ev ι.1) (ev ι.2.1) (ev ι.2.2) -
      tens (ev ι.1) (ev ι.2.2) (ev ι.2.1)) := by
    have e1 : ∑ ι, f ι • tens (ev ι.1) (ev ι.2.2) (ev ι.2.1) = sw f := by
      conv_rhs => rw [← sum_single_eq f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [map_smul, sw_tens]
    have key2 : ∑ ι, f ι • (tens (ev ι.1) (ev ι.2.1) (ev ι.2.2) -
        tens (ev ι.1) (ev ι.2.2) (ev ι.2.1)) = (2 : K) • f := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sum_single_eq, e1, hsw, sub_neg_eq_add, two_smul]
    rw [key2, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [key, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ι _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩)

/-- **The basic symmetric tensors span `cyc(Tp3)`** (`2 ≠ 0`). -/
theorem gamP3_le_span (h2 : (2 : K) ≠ 0) :
    (GamP3 : Submodule K (Idx n → K)) ≤
      Submodule.span K (Set.range fun ι : Idx n => symv (ev ι.1) (ev ι.2.1) (ev ι.2.2)) := by
  rintro _ ⟨f, hf, rfl⟩
  have hsw : sw f = f := by
    funext ⟨i, j, k⟩
    simp [mem_Tp3.1 hf i j k]
  have key : f = (2 : K)⁻¹ • ∑ ι, f ι • (tens (ev ι.1) (ev ι.2.1) (ev ι.2.2) +
      tens (ev ι.1) (ev ι.2.2) (ev ι.2.1)) := by
    have e1 : ∑ ι, f ι • tens (ev ι.1) (ev ι.2.2) (ev ι.2.1) = sw f := by
      conv_rhs => rw [← sum_single_eq f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [map_smul, sw_tens]
    have key2 : ∑ ι, f ι • (tens (ev ι.1) (ev ι.2.1) (ev ι.2.2) +
        tens (ev ι.1) (ev ι.2.2) (ev ι.2.1)) = (2 : K) • f := by
      simp only [smul_add, Finset.sum_add_distrib]
      rw [sum_single_eq, e1, hsw, two_smul]
    rw [key2, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [key, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ι _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩)

/-! ## Lowering by root elements -/

/-- `x - 1` for the root element `x = 1 + E_{ca}`. -/
noncomputable def nop (c a : Fin n) (g : Idx n → K) : Idx n → K :=
  act (transvection c a (1 : K)) g - g

/-- The letter `c` occurs in the index triple. -/
def Has (c : Fin n) (ι : Idx n) : Prop := ι.1 = c ∨ ι.2.1 = c ∨ ι.2.2 = c

/-- `g` vanishes at the index triples without the letter `c`. -/
def VOff (c : Fin n) (g : Idx n → K) : Prop := ∀ ι, ¬Has c ι → g ι = 0

theorem nop_mem {M : Submodule K (Idx n → K)} (hM : SLInv M) {c a : Fin n} (hca : c ≠ a)
    {g : Idx n → K} (hg : g ∈ M) : nop c a g ∈ M :=
  M.sub_mem (hM _ (det_transvection_one hca) g hg) hg

theorem nop_lacks (c a : Fin n) (g : Idx n → K) : VOff c (nop c a g) := by
  rintro ⟨i, j, k⟩ h
  simp only [Has, not_or] at h
  simp [nop, act_transvection, h.1, h.2.1, h.2.2]

theorem nop_keep {c a e : Fin n} (hae : a ≠ e) {g : Idx n → K} (hg : VOff e g) :
    VOff e (nop c a g) := by
  rintro ⟨i, j, k⟩ h
  simp only [Has, not_or] at h
  obtain ⟨hi, hj, hk⟩ := h
  have z : ∀ x y z : Fin n, x ≠ e → y ≠ e → z ≠ e → g (x, y, z) = 0 := fun x y z hx hy hz =>
    hg _ (by simp only [Has, not_or]; exact ⟨hx, hy, hz⟩)
  simp only [nop, Pi.sub_apply, act_transvection]
  rw [z i j k hi hj hk, z i j a hi hj hae, z i a k hi hae hk, z i a a hi hae hae,
    z a j k hae hj hk, z a j a hae hj hae, z a a k hae hae hk, z a a a hae hae hae]
  simp

theorem nop_eval1 {c a j k : Fin n} (hj : j ≠ c) (hk : k ≠ c) (g : Idx n → K) :
    nop c a g (c, j, k) = g (a, j, k) := by
  simp [nop, act_transvection, hj, hk]

theorem nop_eval2 {c a i k : Fin n} (hi : i ≠ c) (hk : k ≠ c) (g : Idx n → K) :
    nop c a g (i, c, k) = g (i, a, k) := by
  simp [nop, act_transvection, hi, hk]

theorem nop_eval3 {c a i j : Fin n} (hi : i ≠ c) (hj : j ≠ c) (g : Idx n → K) :
    nop c a g (i, j, c) = g (i, j, a) := by
  simp [nop, act_transvection, hi, hj]

/-- **Three lowerings** `a_m ↦ c_m` into new letters. -/
theorem lower3 {M : Submodule K (Idx n → K)} (hM : SLInv M) {a₁ a₂ a₃ c₁ c₂ c₃ : Fin n}
    (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃)
    (ha : ∀ m ∈ [c₁, c₂, c₃], m ≠ a₁ ∧ m ≠ a₂ ∧ m ≠ a₃) {f : Idx n → K} (hf : f ∈ M) :
    ∃ g ∈ M, VOff c₁ g ∧ VOff c₂ g ∧ VOff c₃ g ∧ g (c₁, c₂, c₃) = f (a₁, a₂, a₃) := by
  obtain ⟨h11, h12, h13⟩ := ha c₁ (by simp)
  obtain ⟨h21, h22, h23⟩ := ha c₂ (by simp)
  obtain ⟨h31, h32, h33⟩ := ha c₃ (by simp)
  refine ⟨nop c₁ a₁ (nop c₂ a₂ (nop c₃ a₃ f)),
    nop_mem hM h11 (nop_mem hM h22 (nop_mem hM h33 hf)), nop_lacks _ _ _,
    nop_keep (Ne.symm h21) (nop_lacks _ _ _),
    nop_keep (Ne.symm h31) (nop_keep (Ne.symm h32) (nop_lacks _ _ _)), ?_⟩
  rw [nop_eval1 (Ne.symm hc₁₂) (Ne.symm hc₁₃), nop_eval2 (Ne.symm h21) (Ne.symm hc₂₃),
    nop_eval3 (Ne.symm h31) (Ne.symm h32)]

/-- An index triple containing three distinct letters is one of their six arrangements. -/
theorem has3 {c₁ c₂ c₃ : Fin n} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) {ι : Idx n}
    (h₁ : Has c₁ ι) (h₂ : Has c₂ ι) (h₃ : Has c₃ ι) :
    ι = (c₁, c₂, c₃) ∨ ι = (c₁, c₃, c₂) ∨ ι = (c₂, c₁, c₃) ∨ ι = (c₂, c₃, c₁) ∨
      ι = (c₃, c₁, c₂) ∨ ι = (c₃, c₂, c₁) := by
  obtain ⟨i, j, k⟩ := ι
  simp only [Has] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> simp_all

theorem alt_vals {g : Idx n → K} (hg : g ∈ Alt3) (a b c : Fin n) :
    g (a, c, b) = -g (a, b, c) ∧ g (b, a, c) = -g (a, b, c) ∧ g (b, c, a) = g (a, b, c) ∧
      g (c, a, b) = g (a, b, c) ∧ g (c, b, a) = -g (a, b, c) := by
  obtain ⟨h1, h2⟩ := mem_Alt3.1 hg
  refine ⟨h1 a b c, ?_, (h2 b c a).symm, h2 a b c, ?_⟩
  · rw [h1 b c a, ← h2 b c a]
  · rw [h1 c a b, h2 a b c]

theorem sym_vals {g : Idx n → K} (hg : g ∈ Gam3) (a b c : Fin n) :
    g (a, c, b) = g (a, b, c) ∧ g (b, a, c) = g (a, b, c) ∧ g (b, c, a) = g (a, b, c) ∧
      g (c, a, b) = g (a, b, c) ∧ g (c, b, a) = g (a, b, c) := by
  obtain ⟨h1, h2⟩ := mem_Gam3.1 hg
  refine ⟨h1 a b c, ?_, (h2 b c a).symm, h2 a b c, ?_⟩
  · rw [h1 b c a, ← h2 b c a]
  · rw [h1 c a b, h2 a b c]

/-- **An alternating tensor supported on the arrangements of three distinct letters** is a
multiple of the basic alternating tensor. -/
theorem alt_eq_of_support {c₁ c₂ c₃ : Fin n} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : Idx n → K} (hg : g ∈ Alt3) (v₁ : VOff c₁ g) (v₂ : VOff c₂ g) (v₃ : VOff c₃ g) :
    g = g (c₁, c₂, c₃) • altv (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : Has c₁ ι
  · by_cases e₂ : Has c₂ ι
    · by_cases e₃ : Has c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hg c₁ c₂ c₃
        rcases has3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [altv_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [Has, not_or] at e₃
        rw [v₃ _ (by simp only [Has, not_or]; exact e₃)]
        simp [altv_apply, ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [Has, not_or] at e₂
      rw [v₂ _ (by simp only [Has, not_or]; exact e₂)]
      simp [altv_apply, ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [Has, not_or] at e₁
    rw [v₁ _ (by simp only [Has, not_or]; exact e₁)]
    simp [altv_apply, ev_apply, e₁.1, e₁.2.1, e₁.2.2]

/-- **A symmetric tensor supported on the arrangements of three distinct letters** is a multiple
of the basic symmetric tensor. -/
theorem sym_eq_of_support {c₁ c₂ c₃ : Fin n} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : Idx n → K} (hg : g ∈ Gam3) (v₁ : VOff c₁ g) (v₂ : VOff c₂ g) (v₃ : VOff c₃ g) :
    g = g (c₁, c₂, c₃) • symv (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : Has c₁ ι
  · by_cases e₂ : Has c₂ ι
    · by_cases e₃ : Has c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := sym_vals hg c₁ c₂ c₃
        rcases has3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [symv_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [Has, not_or] at e₃
        rw [v₃ _ (by simp only [Has, not_or]; exact e₃)]
        simp [symv_apply, ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [Has, not_or] at e₂
      rw [v₂ _ (by simp only [Has, not_or]; exact e₂)]
      simp [symv_apply, ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [Has, not_or] at e₁
    rw [v₁ _ (by simp only [Has, not_or]; exact e₁)]
    simp [symv_apply, ev_apply, e₁.1, e₁.2.1, e₁.2.2]

/-! ## Moving the letters -/

/-- Three new letters. -/
theorem exists_three_new (hn : 8 ≤ n) (a₁ a₂ a₃ : Fin n) :
    ∃ c₁ c₂ c₃ : Fin n, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
      ∀ m ∈ [c₁, c₂, c₃], m ≠ a₁ ∧ m ≠ a₂ ∧ m ≠ a₃ := by
  obtain ⟨c₁, h₁⟩ := exists_not_mem [a₁, a₂, a₃] (by simp; omega)
  obtain ⟨c₂, h₂⟩ := exists_not_mem [a₁, a₂, a₃, c₁] (by simp; omega)
  obtain ⟨c₃, h₃⟩ := exists_not_mem [a₁, a₂, a₃, c₁, c₂] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁ h₂ h₃
  refine ⟨c₁, c₂, c₃, Ne.symm h₂.2.2.2, Ne.symm h₃.2.2.2.1, Ne.symm h₃.2.2.2.2, ?_⟩
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨h₁.1, h₁.2.1, h₁.2.2⟩
  · exact ⟨h₂.1, h₂.2.1, h₂.2.2.1⟩
  · exact ⟨h₃.1, h₃.2.1, h₃.2.2.1⟩

theorem inj3 {b₁ b₂ b₃ : Fin n} (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃) :
    Function.Injective ![b₁, b₂, b₃] := by
  intro i k h
  fin_cases i <;> fin_cases k <;> simp_all [eq_comm]

/-- An even permutation matrix carries the basic tensor of one triple of distinct letters to that
of another. -/
theorem exists_perm3 (hn : 8 ≤ n) {b₁ b₂ b₃ c₁ c₂ c₃ : Fin n} (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃)
    (hb₂₃ : b₂ ≠ b₃) (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃) :
    ∃ σ : Equiv.Perm (Fin n), (σ.permMatrix K).det = 1 ∧
      (ev c₁ : Fin n → K) ∘ σ = ev b₁ ∧ (ev c₂ : Fin n → K) ∘ σ = ev b₂ ∧
      (ev c₃ : Fin n → K) ∘ σ = ev b₃ := by
  obtain ⟨σ, hσ, hσl⟩ := exists_even_perm hn ![b₁, b₂, b₃] ![c₁, c₂, c₃]
    (inj3 hb₁₂ hb₁₃ hb₂₃) (inj3 hc₁₂ hc₁₃ hc₂₃)
  refine ⟨σ, det_permMatrix_even hσ, ev_comp_perm (hσl 0), ev_comp_perm (hσl 1),
    ev_comp_perm (hσl 2)⟩

/-! ## Simplicity of `Lam3` -/

section Simple

variable (hn : 8 ≤ n)
include hn

/-- A nonzero `SL_n(K)`-invariant subspace of `Lam3` contains a basic alternating tensor. -/
theorem lam3_basic {M : Submodule K (Idx n → K)} (hM : SLInv M) (hML : M ≤ Lam3) (hne : M ≠ ⊥) :
    ∃ c₁ c₂ c₃ : Fin n, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ altv (ev c₁) (ev c₂) (ev c₃) ∈ M := by
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨a₁, a₂, a₃⟩, hfa⟩ := Function.ne_iff.1 hf0
  simp only [Pi.zero_apply] at hfa
  obtain ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃, hnew⟩ := exists_three_new hn a₁ a₂ a₃
  obtain ⟨g, hgM, v₁, v₂, v₃, hgv⟩ := lower3 hM h₁₂ h₁₃ h₂₃ hnew hfM
  have hgA : g ∈ Alt3 := lam3_le_alt3 (hML hgM)
  have e := alt_eq_of_support h₁₂ h₁₃ h₂₃ hgA v₁ v₂ v₃
  refine ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃, ?_⟩
  have hc : g (c₁, c₂, c₃) ≠ 0 := by rw [hgv]; exact hfa
  set l := g (c₁, c₂, c₃) with hl
  have key : altv (ev c₁) (ev c₂) (ev c₃) = l⁻¹ • g := by
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [key]
  exact M.smul_mem _ hgM

omit hn in
theorem altv_rep23 (u v : Fin n → K) : altv u v v = 0 := by
  funext ⟨i, j, k⟩; simp only [altv_apply, Pi.zero_apply]; ring

omit hn in
theorem altv_rep12 (u w : Fin n → K) : altv u u w = 0 := by
  funext ⟨i, j, k⟩; simp only [altv_apply, Pi.zero_apply]; ring

omit hn in
theorem altv_rep13 (u v : Fin n → K) : altv u v u = 0 := by
  funext ⟨i, j, k⟩; simp only [altv_apply, Pi.zero_apply]; ring

/-- **`Lam3` is simple** for `SL_n(K)`, `n ≥ 8`, `2 ≠ 0` (`cubic:ternary-pure-powers`: the image of the
alternating insertion has the single type `ω₃`). -/
theorem lam3_simple (h2 : (2 : K) ≠ 0) {M : Submodule K (Idx n → K)} (hM : SLInv M)
    (hML : M ≤ Lam3) : M = ⊥ ∨ M = Lam3 := by
  by_cases hne : M = ⊥
  · exact Or.inl hne
  right
  refine le_antisymm hML ((lam3_le_span h2).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨b₁, b₂, b₃⟩, rfl⟩
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hcM⟩ := lam3_basic hn hM hML hne
  simp only [SetLike.mem_coe]
  by_cases e₁₂ : b₁ = b₂
  · subst e₁₂; rw [altv_rep12]; exact M.zero_mem
  by_cases e₁₃ : b₁ = b₃
  · subst e₁₃; rw [altv_rep13]; exact M.zero_mem
  by_cases e₂₃ : b₂ = b₃
  · subst e₂₃; rw [altv_rep23]; exact M.zero_mem
  obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := exists_perm3 (K := K) hn e₁₂ e₁₃ e₂₃ hc₁₂ hc₁₃ hc₂₃
  have := hM _ hσ _ hcM
  rwa [act_perm_altv, h₁, h₂, h₃] at this

/-! ## Simplicity of `GamP3` -/

/-- A nonzero `SL_n(K)`-invariant subspace of `GamP3` has a vector with a nonzero value at three
distinct letters. -/
theorem gamP3_distinct (h3 : (3 : K) = 0) {M : Submodule K (Idx n → K)} (hM : SLInv M)
    (hML : M ≤ GamP3) (hne : M ≠ ⊥) :
    ∃ g ∈ M, ∃ a₁ a₂ a₃ : Fin n, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ g (a₁, a₂, a₃) ≠ 0 := by
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨x, y, z⟩, hfx⟩ := Function.ne_iff.1 hf0
  simp only [Pi.zero_apply] at hfx
  obtain ⟨f', hf'T, rfl⟩ := hML hfM
  have hG : cyc f' ∈ Gam3 := cyc_mem_Gam3 hf'T
  -- a value at a letter pattern `(a, a, b)` gives one at three distinct letters
  have rep : ∀ a b : Fin n, a ≠ b → cyc f' (a, a, b) ≠ 0 →
      ∃ g ∈ M, ∃ a₁ a₂ a₃ : Fin n, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ g (a₁, a₂, a₃) ≠ 0 := by
    intro a b hab hv
    obtain ⟨d, hd⟩ := exists_not_mem [a, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    refine ⟨nop d a (cyc f'), nop_mem hM hd.1 hfM, d, a, b, hd.1, hd.2, hab, ?_⟩
    rw [nop_eval1 (Ne.symm hd.1) (Ne.symm hd.2)]
    exact hv
  have sv := sym_vals hG
  by_cases exy : x = y
  · subst exy
    by_cases exz : x = z
    · subst exz; exact absurd (cyc_diag h3 x) hfx
    · exact rep x z exz hfx
  by_cases exz : x = z
  · subst exz
    exact rep x y exy (by rw [← (sv x x y).1]; exact hfx)
  by_cases eyz : y = z
  · subst eyz
    exact rep y x (Ne.symm exy) (by rw [← (sv y y x).2.2.2.1]; exact hfx)
  exact ⟨cyc f', hfM, x, y, z, exy, exz, eyz, hfx⟩

/-- A nonzero `SL_n(K)`-invariant subspace of `GamP3` contains a basic symmetric tensor. -/
theorem gamP3_basic (h3 : (3 : K) = 0) {M : Submodule K (Idx n → K)} (hM : SLInv M)
    (hML : M ≤ GamP3) (hne : M ≠ ⊥) :
    ∃ c₁ c₂ c₃ : Fin n, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ symv (ev c₁) (ev c₂) (ev c₃) ∈ M := by
  obtain ⟨f, hfM, a₁, a₂, a₃, -, -, -, hfa⟩ := gamP3_distinct hn h3 hM hML hne
  obtain ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃, hnew⟩ := exists_three_new hn a₁ a₂ a₃
  obtain ⟨g, hgM, v₁, v₂, v₃, hgv⟩ := lower3 hM h₁₂ h₁₃ h₂₃ hnew hfM
  have hgG : g ∈ Gam3 := gamP3_le_gam3 (hML hgM)
  have e := sym_eq_of_support h₁₂ h₁₃ h₂₃ hgG v₁ v₂ v₃
  refine ⟨c₁, c₂, c₃, h₁₂, h₁₃, h₂₃, ?_⟩
  have hc : g (c₁, c₂, c₃) ≠ 0 := by rw [hgv]; exact hfa
  set l := g (c₁, c₂, c₃) with hl
  have key : symv (ev c₁) (ev c₂) (ev c₃) = l⁻¹ • g := by
    rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [key]
  exact M.smul_mem _ hgM

omit hn in
theorem transvection_mulVec_ev (c a k : Fin n) (t : K) :
    transvection c a t *ᵥ ev k = ev k + if k = a then t • ev c else 0 := by
  funext i
  simp only [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec, dotProduct, Matrix.single_apply, ev, Pi.single_apply]
  by_cases hk : k = a <;> by_cases hi : i = c <;> simp [hi, hk] <;> intro h <;>
    simp_all [eq_comm]

omit hn in
theorem symv_add2 (u v v' w : Fin n → K) : symv u (v + v') w = symv u v w + symv u v' w := by
  funext ⟨i, j, k⟩; simp only [symv_apply, Pi.add_apply]; ring

omit hn in
theorem symv_swap23 (u v w : Fin n → K) : symv u v w = symv u w v := by
  funext ⟨i, j, k⟩; simp only [symv_apply]; ring

omit hn in
theorem symv_rot (u v w : Fin n → K) : symv u v w = symv v w u := by
  funext ⟨i, j, k⟩; simp only [symv_apply]; ring

omit hn in
theorem symv_triple (h3 : (3 : K) = 0) (u : Fin n → K) : symv u u u = 0 := by
  funext ⟨i, j, k⟩
  simp only [symv_apply, Pi.zero_apply]
  linear_combination 2 * u i * u j * u k * h3

/-- **`GamP3` is simple** for `SL_n(K)`, `n ≥ 8`, `3 = 0` (`cubic:binary-pure-powers`: `Γ³V` has the
single type `ω₁ + ω₂` outside the quadratic list, carried by the kernel of `Γ³V → V^{[1]}`). -/
theorem gamP3_simple (h3 : (3 : K) = 0) {M : Submodule K (Idx n → K)} (hM : SLInv M)
    (hML : M ≤ GamP3) : M = ⊥ ∨ M = GamP3 := by
  by_cases hne : M = ⊥
  · exact Or.inl hne
  right
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hcM⟩ := gamP3_basic hn h3 hM hML hne
  have hdist : ∀ b₁ b₂ b₃ : Fin n, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      symv (ev b₁) (ev b₂) (ev b₃) ∈ M := by
    intro b₁ b₂ b₃ e₁₂ e₁₃ e₂₃
    obtain ⟨σ, hσ, h₁, h₂, h₃⟩ := exists_perm3 (K := K) hn e₁₂ e₁₃ e₂₃ hc₁₂ hc₁₃ hc₂₃
    have := hM _ hσ _ hcM
    rwa [act_perm_symv, h₁, h₂, h₃] at this
  have hrep : ∀ a b : Fin n, a ≠ b → symv (ev a) (ev a) (ev b) ∈ M := by
    intro a b hab
    obtain ⟨d, hd⟩ := exists_not_mem [a, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    have hS := hdist a d b (Ne.symm hd.1) hab hd.2
    have hx := hM _ (det_transvection_one (K := K) (Ne.symm hd.1)) _ hS
    rw [act_symv, transvection_mulVec_ev, transvection_mulVec_ev, transvection_mulVec_ev] at hx
    simp only [show a ≠ d from Ne.symm hd.1, show b ≠ d from Ne.symm hd.2, ↓reduceIte,
      add_zero, one_smul] at hx
    rw [symv_add2] at hx
    have := M.sub_mem hx hS
    rwa [add_sub_cancel_left] at this
  refine le_antisymm hML ((gamP3_le_span (two_ne_zero_of h3)).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨b₁, b₂, b₃⟩, rfl⟩
  simp only [SetLike.mem_coe]
  by_cases e₁₂ : b₁ = b₂
  · subst e₁₂
    by_cases e₁₃ : b₁ = b₃
    · subst e₁₃; rw [symv_triple h3]; exact M.zero_mem
    · exact hrep b₁ b₃ e₁₃
  by_cases e₁₃ : b₁ = b₃
  · subst e₁₃; rw [symv_swap23]; exact hrep b₁ b₂ e₁₂
  by_cases e₂₃ : b₂ = b₃
  · subst e₂₃; rw [symv_rot]; exact hrep b₂ b₁ (Ne.symm e₁₂)
  exact hdist b₁ b₂ b₃ e₁₂ e₁₃ e₂₃

end Simple

end GroupIso.W16Ax
