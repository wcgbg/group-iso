import GroupIso.ThreeTensor.Alg3.W18Ax.Low

/-!
# Lowering on a tensor cube over a general letter type

For the cube `V^{⊗3}`, `V = K^L`, in the coordinates `L × L × L → K` and a matrix `M` acting by
`kr M M M`:

* `RowId M x`: the row `x` of `M` is the identity row; at a triple of such letters
  `kr M M M` acts trivially (`kr_eval0`), and with two such letters it reads off one row
  (`kr_eval1`, `kr_eval2`, `kr_eval3`);
* `VOff c g` (`g` vanishes at the triples without the letter `c`) is kept by `kr M M M` when the
  column `c` of `M` is the identity column (`voff_kr`), and similarly `VOff2` for a pair of
  letters;
* if `g` vanishes at the triples containing `r` and the rows of `M` other than `p` are the identity
  off the column `r`, then `kr M M M` fixes `g` at the triples without `p` (`kr_eq_of_vhas`);
* an alternating, resp. symmetric, tensor supported on the arrangements of three distinct letters
  is a multiple of the basic alternating, resp. symmetric, tensor (`alt_eq_of_support`,
  `sym_eq_of_support`);
* with an injective rank function, an alternating tensor vanishing at the increasing triples is
  zero (`alt_inc_zero`).

These are the general-letter versions of `GroupIso.W18Ax` (`W18Ax/Low.lean`), used for the
orthogonal cube in characteristic three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

/-! ## Identity rows -/

/-- The row `x` of `M` is the identity row. -/
def RowId (M : Matrix L L K) (x : L) : Prop := ∀ u, M x u = if x = u then 1 else 0

theorem sum_rowId {M : Matrix L L K} {x : L} (h : RowId M x) (F : L → K) :
    ∑ u, M x u * F u = F x := by
  have e : ∀ u, M x u * F u = if x = u then F u else 0 := fun u => by
    rw [h u]; split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem kr_eval0 {M : Matrix L L K} {i j k : L} (hi : RowId M i) (hj : RowId M j) (hk : RowId M k)
    (f : I3 L → K) : (kr M M M *ᵥ f) (i, j, k) = f (i, j, k) := by
  rw [kr_nested, sum_rowId hi]
  simp only [sum_rowId hj, sum_rowId hk]

theorem kr_eval1 {M : Matrix L L K} {j k : L} (hj : RowId M j) (hk : RowId M k)
    (f : I3 L → K) (i : L) : (kr M M M *ᵥ f) (i, j, k) = ∑ u, M i u * f (u, j, k) := by
  rw [kr_nested]
  simp only [sum_rowId hj, sum_rowId hk]

theorem kr_eval2 {M : Matrix L L K} {i k : L} (hi : RowId M i) (hk : RowId M k)
    (f : I3 L → K) (j : L) : (kr M M M *ᵥ f) (i, j, k) = ∑ v, M j v * f (i, v, k) := by
  rw [kr_nested, sum_rowId hi]
  simp only [sum_rowId hk]

theorem kr_eval3 {M : Matrix L L K} {i j : L} (hi : RowId M i) (hj : RowId M j)
    (f : I3 L → K) (k : L) : (kr M M M *ᵥ f) (i, j, k) = ∑ t, M k t * f (i, j, t) := by
  rw [kr_nested, sum_rowId hi, sum_rowId hj]

theorem kr_eval12 {M : Matrix L L K} {k : L} (hk : RowId M k) (f : I3 L → K) (i j : L) :
    (kr M M M *ᵥ f) (i, j, k) = ∑ u, M i u * ∑ v, M j v * f (u, v, k) := by
  rw [kr_nested]
  simp only [sum_rowId hk]

/-! ## Vanishing off a letter -/

/-- The triple contains the letter `c`. -/
def HasX (c : L) (ι : I3 L) : Prop := ι.1 = c ∨ ι.2.1 = c ∨ ι.2.2 = c

/-- `g` vanishes at the triples without the letter `c`. -/
def VOff (c : L) (g : I3 L → K) : Prop := ∀ ι, ¬HasX c ι → g ι = 0

/-- `g` vanishes at the triples without the letters `c` and `c'`. -/
def VOff2 (c c' : L) (g : I3 L → K) : Prop := ∀ ι, ¬HasX c ι → ¬HasX c' ι → g ι = 0

/-- `g` vanishes at the triples containing the letter `r`. -/
def VHas (r : L) (g : I3 L → K) : Prop := ∀ ι, HasX r ι → g ι = 0

omit [Fintype L] [DecidableEq L] in
theorem voff_sub {c : L} {g h : I3 L → K} (hg : VOff c g) (hh : VOff c h) : VOff c (g - h) :=
  fun ι hι => by rw [Pi.sub_apply, hg ι hι, hh ι hι, sub_zero]

omit [Fintype L] [DecidableEq L] in
theorem voff2_sub {c c' : L} {g h : I3 L → K} (hg : VOff2 c c' g) (hh : VOff2 c c' h) :
    VOff2 c c' (g - h) :=
  fun ι hι hι' => by rw [Pi.sub_apply, hg ι hι hι', hh ι hι hι', sub_zero]

theorem voff_kr {M : Matrix L L K} {c : L} (hcol : ∀ x, x ≠ c → M x c = 0) {g : I3 L → K}
    (hg : VOff c g) : VOff c (kr M M M *ᵥ g) := by
  rintro ⟨i, j, k⟩ hι
  simp only [HasX, not_or] at hι
  rw [kr_nested]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = c
  · rw [hu, hcol i hι.1, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
  by_cases hv : v = c
  · rw [hv, hcol j hι.2.1, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  by_cases ht : t = c
  · rw [ht, hcol k hι.2.2, zero_mul]
  rw [hg (u, v, t) (by simp only [HasX, not_or]; exact ⟨hu, hv, ht⟩), mul_zero]

theorem voff2_kr {M : Matrix L L K} {c c' : L} (hcol : ∀ x, x ≠ c → M x c = 0)
    (hcol' : ∀ x, x ≠ c' → M x c' = 0) {g : I3 L → K}
    (hg : VOff2 c c' g) : VOff2 c c' (kr M M M *ᵥ g) := by
  rintro ⟨i, j, k⟩ hι hι'
  simp only [HasX, not_or] at hι hι'
  rw [kr_nested]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = c
  · rw [hu, hcol i hι.1, zero_mul]
  by_cases hu' : u = c'
  · rw [hu', hcol' i hι'.1, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
  by_cases hv : v = c
  · rw [hv, hcol j hι.2.1, zero_mul]
  by_cases hv' : v = c'
  · rw [hv', hcol' j hι'.2.1, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  by_cases ht : t = c
  · rw [ht, hcol k hι.2.2, zero_mul]
  by_cases ht' : t = c'
  · rw [ht', hcol' k hι'.2.2, zero_mul]
  rw [hg (u, v, t) (by simp only [HasX, not_or]; exact ⟨hu, hv, ht⟩)
    (by simp only [HasX, not_or]; exact ⟨hu', hv', ht'⟩), mul_zero]

/-- The triples without the active letters `p`, `q` are fixed by `kr M M M`. -/
theorem voff2_nop {M : Matrix L L K} {p q : L} (hrow : ∀ x, x ≠ p → x ≠ q → RowId M x)
    (g : I3 L → K) : VOff2 p q (kr M M M *ᵥ g - g) := by
  rintro ⟨i, j, k⟩ hι hι'
  simp only [HasX, not_or] at hι hι'
  rw [Pi.sub_apply, kr_eval0 (hrow i hι.1 hι'.1) (hrow j hι.2.1 hι'.2.1) (hrow k hι.2.2 hι'.2.2),
    sub_self]

theorem sum_row_vhas {M : Matrix L L K} {x r : L} (hrow : ∀ u, u ≠ r → M x u = if x = u then 1 else 0)
    {F : L → K} (hF : F r = 0) : ∑ u, M x u * F u = F x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), hF, mul_zero, add_zero]
  by_cases hx : x = r
  · subst hx
    rw [hF]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [hrow u (Finset.ne_of_mem_erase hu)]
    have : x ≠ u := fun e => Finset.ne_of_mem_erase hu e.symm
    simp [this]
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)]
    · rw [hrow x hx]; simp
    · intro u hu hux
      rw [hrow u (Finset.ne_of_mem_erase hu)]
      simp [Ne.symm hux]

/-- If `g` vanishes at the triples containing `r` and the rows of `M` other than `p` are the
identity off the column `r`, then `kr M M M` fixes `g` at the triples without `p`. -/
theorem kr_eq_of_vhas {M : Matrix L L K} {p r : L}
    (hrow : ∀ x, x ≠ p → ∀ u, u ≠ r → M x u = if x = u then 1 else 0) {g : I3 L → K}
    (hg : VHas r g) : VOff p (kr M M M *ᵥ g - g) := by
  rintro ⟨i, j, k⟩ hι
  simp only [HasX, not_or] at hι
  rw [Pi.sub_apply, kr_nested]
  have e3 : ∀ u v, ∑ t, M k t * g (u, v, t) = g (u, v, k) := fun u v =>
    sum_row_vhas (hrow k hι.2.2) (hg _ (Or.inr (Or.inr rfl)))
  simp only [e3]
  have e2 : ∀ u, ∑ v, M j v * g (u, v, k) = g (u, j, k) := fun u =>
    sum_row_vhas (hrow j hι.2.1) (hg _ (Or.inr (Or.inl rfl)))
  simp only [e2]
  rw [sum_row_vhas (hrow i hι.1) (hg _ (Or.inl rfl)), sub_self]

/-! ## Arrangements of three letters -/

omit [Fintype L] [DecidableEq L] in
theorem hasX3 {c₁ c₂ c₃ : L} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {ι : I3 L} (h₁ : HasX c₁ ι) (h₂ : HasX c₂ ι) (h₃ : HasX c₃ ι) :
    ι = (c₁, c₂, c₃) ∨ ι = (c₁, c₃, c₂) ∨ ι = (c₂, c₁, c₃) ∨ ι = (c₂, c₃, c₁) ∨
      ι = (c₃, c₁, c₂) ∨ ι = (c₃, c₂, c₁) := by
  obtain ⟨i, j, k⟩ := ι
  simp only [HasX] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> simp_all

omit [Fintype L] [DecidableEq L] in
/-- A triple containing three distinct letters contains no fourth letter. -/
theorem not_hasX_of3 {c₁ c₂ c₃ r : L} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    (hr₁ : r ≠ c₁) (hr₂ : r ≠ c₂) (hr₃ : r ≠ c₃) {ι : I3 L} (h₁ : HasX c₁ ι) (h₂ : HasX c₂ ι)
    (h₃ : HasX c₃ ι) : ¬HasX r ι := by
  rcases hasX3 h₁₂ h₁₃ h₂₃ h₁ h₂ h₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [HasX, Ne.symm hr₁, Ne.symm hr₂, Ne.symm hr₃]

omit [Fintype L] in
theorem altT_ev_apply (x y z i j k : L) :
    altT (ev x : L → K) (ev y) (ev z) (i, j, k) =
      (if i = x ∧ j = y ∧ k = z then 1 else 0) - (if i = x ∧ j = z ∧ k = y then 1 else 0) -
        (if i = y ∧ j = x ∧ k = z then 1 else 0) + (if i = y ∧ j = z ∧ k = x then 1 else 0) +
        (if i = z ∧ j = x ∧ k = y then 1 else 0) - (if i = z ∧ j = y ∧ k = x then 1 else 0) := by
  simp only [altT, Pi.add_apply, Pi.sub_apply, t3_ev_apply]

omit [Fintype L] in
theorem symT_ev_apply (x y z i j k : L) :
    symT (ev x : L → K) (ev y) (ev z) (i, j, k) =
      (if i = x ∧ j = y ∧ k = z then 1 else 0) + (if i = x ∧ j = z ∧ k = y then 1 else 0) +
        (if i = y ∧ j = x ∧ k = z then 1 else 0) + (if i = y ∧ j = z ∧ k = x then 1 else 0) +
        (if i = z ∧ j = x ∧ k = y then 1 else 0) + (if i = z ∧ j = y ∧ k = x then 1 else 0) := by
  simp only [symT, Pi.add_apply, t3_ev_apply]

omit [Fintype L] in
/-- **An alternating tensor supported on the arrangements of three distinct letters** is a
multiple of the basic alternating tensor. -/
theorem alt_eq_of_support {c₁ c₂ c₃ : L} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : I3 L → K} (hg : g ∈ Alt) (v₁ : VOff c₁ g) (v₂ : VOff c₂ g) (v₃ : VOff c₃ g) :
    g = g (c₁, c₂, c₃) • altT (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : HasX c₁ ι
  · by_cases e₂ : HasX c₂ ι
    · by_cases e₃ : HasX c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hg c₁ c₂ c₃
        rcases hasX3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [altT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasX, not_or] at e₃
        rw [v₃ _ (by simp only [HasX, not_or]; exact e₃)]
        simp [altT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasX, not_or] at e₂
      rw [v₂ _ (by simp only [HasX, not_or]; exact e₂)]
      simp [altT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasX, not_or] at e₁
    rw [v₁ _ (by simp only [HasX, not_or]; exact e₁)]
    simp [altT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

omit [Fintype L] in
/-- **A symmetric tensor supported on the arrangements of three distinct letters** is a multiple
of the basic symmetric tensor. -/
theorem sym_eq_of_support {c₁ c₂ c₃ : L} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃)
    {g : I3 L → K} (hg : g ∈ Gam) (v₁ : VOff c₁ g) (v₂ : VOff c₂ g) (v₃ : VOff c₃ g) :
    g = g (c₁, c₂, c₃) • symT (ev c₁) (ev c₂) (ev c₃) := by
  funext ι
  by_cases e₁ : HasX c₁ ι
  · by_cases e₂ : HasX c₂ ι
    · by_cases e₃ : HasX c₃ ι
      · obtain ⟨s1, s2, s3, s4, s5⟩ := gam_vals hg c₁ c₂ c₃
        rcases hasX3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [symT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            s1, s2, s3, s4, s5]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasX, not_or] at e₃
        rw [v₃ _ (by simp only [HasX, not_or]; exact e₃)]
        simp [symT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasX, not_or] at e₂
      rw [v₂ _ (by simp only [HasX, not_or]; exact e₂)]
      simp [symT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasX, not_or] at e₁
    rw [v₁ _ (by simp only [HasX, not_or]; exact e₁)]
    simp [symT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

theorem mem_of_smul_mem' {M : Type*} [AddCommGroup M] [Module K M] {Y : Submodule K M} {s : K}
    (hs : s ≠ 0) {y : M} (h : s • y ∈ Y) : y ∈ Y := by
  have := Y.smul_mem s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-! ## Increasing triples -/

section Inc

variable (rk : L → ℕ)

/-- The triple is strictly increasing for the rank `rk`. -/
def IncR (ι : I3 L) : Prop := rk ι.1 < rk ι.2.1 ∧ rk ι.2.1 < rk ι.2.2

variable {rk}

omit [Fintype L] [DecidableEq L] in
/-- An alternating tensor vanishing at the strictly increasing triples is zero. -/
theorem alt_inc_zero (hrk : Function.Injective rk) {h : I3 L → K} (hA : h ∈ Alt)
    (hinc : ∀ ι, IncR rk ι → h ι = 0) : h = 0 := by
  funext ⟨x, y, z⟩
  rw [Pi.zero_apply]
  obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hA x y z
  have rep : ∀ a c : L, h (a, a, c) = 0 ∧ h (a, c, a) = 0 ∧ h (c, a, a) = 0 := fun a c => by
    have h1 := (mem_Alt.1 hA).2.2 c a
    have h2 := (alt_vals hA c a a).2.2.1
    have h3 := (alt_vals hA c a a).2.2.2.1
    rw [h1] at h2 h3
    exact ⟨h2, h3, h1⟩
  rcases lt_trichotomy (rk x) (rk y) with hxy | hxy | hxy <;>
    rcases lt_trichotomy (rk y) (rk z) with hyz | hyz | hyz <;>
    rcases lt_trichotomy (rk x) (rk z) with hxz | hxz | hxz
  all_goals first
    | (exfalso; omega)
    | (obtain rfl := hrk hxy; exact (rep _ _).1)
    | (obtain rfl := hrk hyz; exact (rep _ _).2.2)
    | (obtain rfl := hrk hxz; exact (rep _ _).2.1)
    | exact hinc (x, y, z) ⟨hxy, hyz⟩
    | (have h' := hinc (x, z, y) ⟨hxz, hyz⟩; linear_combination s1 - h')
    | (have h' := hinc (y, x, z) ⟨hxy, hxz⟩; linear_combination s2 - h')
    | (have h' := hinc (y, z, x) ⟨hyz, hxz⟩; linear_combination h' - s3)
    | (have h' := hinc (z, x, y) ⟨hxz, hxy⟩; linear_combination h' - s4)
    | (have h' := hinc (z, y, x) ⟨hyz, hxy⟩; linear_combination s5 - h')

end Inc

end GroupIso.W20Ax
