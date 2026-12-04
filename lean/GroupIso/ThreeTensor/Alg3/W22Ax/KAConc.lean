import GroupIso.ThreeTensor.Alg3.W22Ax.Mix

/-!
# Concentration on the mixed product for `SU(σ, Hs ι)`

`concAM`: if `Y` is a subspace of the alternating mixed tensors `W17Ax.Alt` (alternating in the two
natural positions) invariant under `SU(σ, Hs ι)`, and `f ∈ Y` has a nonzero value at a triple
`(x, y, w)` of hyperbolic letters of distinct classes, then `Y` contains a basic tensor
`e_a ∧ e_b ⊗ e_c^*` with `a, b, c` hyperbolic of distinct classes. Three long root elements carry
`f` to a vector supported on six triples, and a torus element `tor μ c d` (`σ μ ≠ μ`), which acts by
`σ μ` on the dual letter `ι c` and by `μ` on the natural letter `c`, separates the wanted triple
(over `F_4` the torus does not separate the letters of a class in the natural positions, but it
does between a natural and a dual position). `concHM`, `conc_mixed`: a value at any triple of
three distinct letters is first moved to three distinct classes by short root elements and root
elements through the anisotropic letter. Helpers for the simple layer `KA / AA` (`cubic:mixed-powers`). All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax
  Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## Diagonal matrices -/

section Diag

variable {σ : K ≃+* K} {ι : Fin n → Fin n}

theorem ct_diagonal (t : Fin n → K) : ct σ (diagonal t) = diagonal fun p => σ (t p) := by
  ext p q
  simp only [ct_apply, diagonal_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Ne.symm h]

theorem ug_diag {t : Fin n → K} (ht : ∀ p, σ (t p) * t (ι p) = 1) (hd : ∏ p, t p = 1) :
    UG σ ι (diagonal t) := by
  refine ⟨?_, by rw [det_diagonal, hd]⟩
  rw [ct_diagonal]
  ext p q
  simp only [diagonal_mul, mul_diagonal, Hs]
  by_cases h : q = ι p
  · subst h; simp [ht p]
  · simp [h]

theorem dl_diagonal (hι : Function.Involutive ι) (t : Fin n → K) :
    dl σ ι (diagonal t) = diagonal fun p => σ (t (ι p)) := by
  ext p q
  simp only [dl, Matrix.of_apply, diagonal_apply, hι.injective.eq_iff]
  split_ifs <;> simp

theorem kr_diag_apply (t t' : Fin n → K) (g : I3 (Fin n) → K) (κ : I3 (Fin n)) :
    (kr (diagonal t) (diagonal t) (diagonal t') *ᵥ g) κ = t κ.1 * t κ.2.1 * t' κ.2.2 * g κ := by
  obtain ⟨i, j, k⟩ := κ
  rw [krM_nested]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The torus element scaling `c, ι c, d, ι d` by `μ, σ(μ)⁻¹, μ⁻¹, σ μ`. -/
def tor (σ : K ≃+* K) (ι : Fin n → Fin n) (μ : K) (c d : Fin n) : Fin n → K := fun p =>
  if p = c then μ else if p = ι c then (σ μ)⁻¹ else if p = d then μ⁻¹ else if p = ι d then σ μ
  else 1

theorem ug_tor (hσ : ∀ x, σ (σ x) = x) (hι : Function.Involutive ι) {μ : K} (hμ : μ ≠ 0)
    {c d : Fin n} (hc : ι c ≠ c) (hd : ι d ≠ d) (hcd : c ≠ d) (hcd' : c ≠ ι d) :
    UG σ ι (diagonal (tor σ ι μ c d)) := by
  have hσμ : σ μ ≠ 0 := (map_ne_zero σ).2 hμ
  have h1 : ι c ≠ d := ne_iota hι hcd'
  have h2 : ι c ≠ ι d := iota_ne hι hcd
  have tc : tor σ ι μ c d c = μ := by simp [tor]
  have tic : tor σ ι μ c d (ι c) = (σ μ)⁻¹ := by simp [tor, hc]
  have td : tor σ ι μ c d d = μ⁻¹ := by simp [tor, Ne.symm hcd, Ne.symm h1]
  have tid : tor σ ι μ c d (ι d) = σ μ := by
    simp [tor, Ne.symm hcd', Ne.symm h2, hd]
  have toth : ∀ p, p ≠ c → p ≠ ι c → p ≠ d → p ≠ ι d → tor σ ι μ c d p = 1 := by
    intro p a1 a2 a3 a4; simp [tor, a1, a2, a3, a4]
  refine ug_diag (fun p => ?_) ?_
  · by_cases e1 : p = c
    · subst e1; rw [tc, tic]; exact mul_inv_cancel₀ hσμ
    by_cases e2 : p = ι c
    · subst e2; rw [hι c, tic, tc, map_inv₀, hσ]; exact inv_mul_cancel₀ hμ
    by_cases e3 : p = d
    · subst e3; rw [td, tid, map_inv₀]; exact inv_mul_cancel₀ hσμ
    by_cases e4 : p = ι d
    · subst e4; rw [hι d, tid, td, hσ]; exact mul_inv_cancel₀ hμ
    have f1 : ι p ≠ c := fun e => e2 (by rw [← e, hι p])
    have f2 : ι p ≠ ι c := fun e => e1 (hι.injective e)
    have f3 : ι p ≠ d := fun e => e4 (by rw [← e, hι p])
    have f4 : ι p ≠ ι d := fun e => e3 (hι.injective e)
    rw [toth p e1 e2 e3 e4, toth (ι p) f1 f2 f3 f4, map_one, one_mul]
  · classical
    have hsub : ({c, ι c, d, ι d} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun p _ hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact toth p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)]
    rw [Finset.prod_insert (by simp [Ne.symm hc, hcd, hcd']),
      Finset.prod_insert (by simp [h1, h2]), Finset.prod_pair (Ne.symm hd), tc, tic, td, tid]
    field_simp

end Diag

/-! ## The action on the mixed product -/

/-- Invariance under `kr h h (dl σ ι h)` for `h ∈ SU(σ, Hs ι)`. -/
def SUK (σ : K ≃+* K) (ι : Fin n → Fin n) (Y : Submodule K (I3 (Fin n) → K)) : Prop :=
  ∀ h, UG σ ι h → ∀ y ∈ Y, kr h h (dl σ ι h) *ᵥ y ∈ Y

theorem suK_of {σ : K ≃+* K} {ι : Fin n → Fin n} (hι : Function.Involutive ι)
    {Y : Submodule K (Idx n → K)} (hY : SUInvM σ ι Y) : SUK σ ι Y := fun h hh y hy => by
  have := hY h hh y hy
  rwa [actM_eq hι hh] at this

theorem col_one_add_single {L : Type*} [Fintype L] [DecidableEq L] {r c w : L} (v : K)
    (hw : w ≠ c) : ∀ x, x ≠ w → (1 + single r c v : Matrix L L K) x w = 0 := fun x hx => by
  simp [hx, Ne.symm hw]

theorem rowId_one_add_single {L : Type*} [Fintype L] [DecidableEq L] {r c x : L} (v : K)
    (hx : x ≠ r) : RowId (1 + single r c v : Matrix L L K) x :=
  rowId_one_add fun u => by simp [Ne.symm hx]

theorem sum_one_add_single {L : Type*} [Fintype L] [DecidableEq L] (r c : L) (v : K)
    (F : L → K) : ∑ u, (1 + single r c v : Matrix L L K) r u * F u = F r + v * F c := by
  rw [sum_add_row, sum_one_row, sum_single_row, ite_eq_left rfl]

/-- An alternating mixed tensor supported on `(a, b, c)` and `(b, a, c)`. -/
theorem altM_eq_of_support {a b c : Fin n} (hab : a ≠ b) {g : I3 (Fin n) → K}
    (hg : g ∈ (W17Ax.Alt : Submodule K (Idx n → K)))
    (hs : ∀ κ : I3 (Fin n), κ ≠ (a, b, c) → κ ≠ (b, a, c) → g κ = 0) :
    g = g (a, b, c) • bt (ev a : Fin n → K) (ev b) (ev c) := by
  obtain ⟨h1, -⟩ := W17Ax.mem_Alt.1 hg
  funext ⟨i, j, k⟩
  rw [Pi.smul_apply, bt_ev_apply, smul_eq_mul]
  by_cases e1 : (i, j, k) = (a, b, c)
  · simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl⟩ := e1
    simp [Ne.symm hab]
  by_cases e2 : (i, j, k) = (b, a, c)
  · simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl, rfl⟩ := e2
    rw [h1]; simp [hab]
  rw [hs _ e1 e2]
  simp only [Prod.mk.injEq] at e1 e2
  simp [e1, e2]

section LowerM

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) {ι : Fin n → Fin n} (hι : Function.Involutive ι)
  {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
include hσ hι hY

omit hσ in
/-- **Three long root elements on the mixed product.** -/
theorem lower3M {l : K} (hl : σ l = -l) {x y w : Fin n} (ht : Tri ι x y w) {f : I3 (Fin n) → K}
    (hf : f ∈ Y) : ∃ g ∈ Y, VOffM (ι x) x g ∧ VOffM (ι y) y g ∧ VOffM w (ι w) g ∧
      g (ι x, ι y, ι w) = l * (l * (σ l * f (x, y, w))) := by
  obtain ⟨hx, hy, hw, h1, h2, h3, h4, h5, h6⟩ := ht
  have d1 : dl σ ι (xL ι l w) = 1 + single (ι w) w (σ l) := dl_xL hι l w
  have d2 : dl σ ι (xL ι l (ι y)) = 1 + single y (ι y) (σ l) := by rw [dl_xL hι, hι]
  have d3 : dl σ ι (xL ι l (ι x)) = 1 + single x (ι x) (σ l) := by rw [dl_xL hι, hι]
  obtain ⟨g1, m1, hg1⟩ : ∃ g ∈ Y, g = kr (xL ι l w) (xL ι l w)
      (1 + single (ι w) w (σ l)) *ᵥ f - f :=
    ⟨_, Y.sub_mem (d1 ▸ hY _ (ug_xL hι hl hw) f hf) hf, rfl⟩
  obtain ⟨g2, m2, hg2⟩ : ∃ g ∈ Y, g = kr (xL ι l (ι y)) (xL ι l (ι y))
      (1 + single y (ι y) (σ l)) *ᵥ g1 - g1 :=
    ⟨_, Y.sub_mem (d2 ▸ hY _ (ug_xL hι hl (hyp_iota hι hy)) g1 m1) m1, rfl⟩
  obtain ⟨g3, m3, hg3⟩ : ∃ g ∈ Y, g = kr (xL ι l (ι x)) (xL ι l (ι x))
      (1 + single x (ι x) (σ l)) *ᵥ g2 - g2 :=
    ⟨_, Y.sub_mem (d3 ▸ hY _ (ug_xL hι hl (hyp_iota hι hx)) g2 m2) m2, rfl⟩
  have v1 : VOffM w (ι w) g1 := hg1 ▸ voffM_nop (fun x hx => rowId_xL hx)
    (fun x hx => rowId_one_add_single _ hx) f
  have v2 : VOffM (ι y) y g2 := hg2 ▸ voffM_nop (fun x hx => rowId_xL hx)
    (fun x hx => rowId_one_add_single _ hx) g1
  have v3 : VOffM (ι x) x g3 := hg3 ▸ voffM_nop (fun x hx => rowId_xL hx)
    (fun x hx => rowId_one_add_single _ hx) g2
  have v2w : VOffM w (ι w) g2 := by
    rw [hg2]
    exact voffM_sub (voffM_kr (col_xL (ι := ι) (l := l) (a := ι y) (by rw [hι]; exact Ne.symm h5))
      (col_one_add_single _ (iota_ne hι (Ne.symm h5))) v1) v1
  have v3w : VOffM w (ι w) g3 := by
    rw [hg3]
    exact voffM_sub (voffM_kr (col_xL (ι := ι) (l := l) (a := ι x) (by rw [hι]; exact Ne.symm h3))
      (col_one_add_single _ (iota_ne hι (Ne.symm h3))) v2w) v2w
  have v3y : VOffM (ι y) y g3 := by
    rw [hg3]
    exact voffM_sub (voffM_kr (col_xL (ι := ι) (l := l) (a := ι x) (by rw [hι]; exact Ne.symm h2))
      (col_one_add_single _ (ne_iota' hι h2)) v2) v2
  have e1 : g1 (x, y, ι w) = σ l * f (x, y, w) := by
    rw [hg1, Pi.sub_apply, krM_eval3 (rowId_xL h3) (rowId_xL h5), sum_one_add_single]
    ring
  have e2 : g2 (x, ι y, ι w) = l * g1 (x, y, ι w) := by
    rw [hg2, Pi.sub_apply, krM_eval2 (rowId_xL h2) (rowId_one_add_single _ (Ne.symm h6)),
      sum_xL_a, hι]
    ring
  have e3 : g3 (ι x, ι y, ι w) = l * g2 (x, ι y, ι w) := by
    rw [hg3, Pi.sub_apply, krM_eval1 (rowId_xL (iota_ne hι (Ne.symm h1)))
      (rowId_one_add_single _ (Ne.symm h4)), sum_xL_a, hι]
    ring
  exact ⟨g3, m3, v3, v3y, v3w, by rw [e3, e2, e1]⟩

end LowerM

section ConcA

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
  (hYA : Y ≤ (W17Ax.Alt : Submodule K (Idx n → K)))
include hσ hσ1 hι hfix hn hY hYA

/-- **Step A on the mixed product**: a value at three hyperbolic letters of distinct classes gives
a basic tensor. -/
theorem concAM {f : I3 (Fin n) → K} (hf : f ∈ Y) {x y w : Fin n} (ht : Tri ι x y w)
    (hne : f (x, y, w) ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  obtain ⟨l, hl0, hl⟩ := exists_skew hσ1 hσ
  obtain ⟨g, hg, va, vb, vc, hv⟩ := lower3M hι hY hl ht hf
  obtain ⟨μ, hμ⟩ := exists_moved hσ1
  have hμ0 : μ ≠ 0 := fun e => hμ (by rw [e, map_zero])
  obtain ⟨hx, hy, hw, h1, h2, h3, h4, h5, h6⟩ := ht
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [x, y, w] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _, _⟩ := l1
  obtain ⟨_, _, _⟩ := i1
  have hτ := ug_tor hσ hι hμ0 hw hd (by w22neq hι) (by w22neq hι)
  set t := tor σ ι μ w d
  have toth : ∀ p, p ≠ w → p ≠ ι w → p ≠ d → p ≠ ι d → t p = 1 := by
    intro p a1 a2 a3 a4; simp [t, tor, a1, a2, a3, a4]
  have tw : t w = μ := by simp [t, tor]
  have tiw : t (ι w) = (σ μ)⁻¹ := by simp [t, tor, hw]
  have tix : t (ι x) = 1 := toth _ (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
  have tiy : t (ι y) = 1 := toth _ (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
  have hY' := hY _ hτ g hg
  rw [dl_diagonal hι] at hY'
  have hmem : kr (diagonal t) (diagonal t) (diagonal fun p => σ (t (ι p))) *ᵥ g - μ • g ∈ Y :=
    Y.sub_mem hY' (Y.smul_mem μ hg)
  set h := kr (diagonal t) (diagonal t) (diagonal fun p => σ (t (ι p))) *ᵥ g - μ • g
  have hpt : ∀ κ : I3 (Fin n), h κ = (t κ.1 * t κ.2.1 * σ (t (ι κ.2.2)) - μ) * g κ := by
    intro κ
    simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kr_diag_apply]
    ring
  have hsupp : ∀ κ : I3 (Fin n), κ ≠ (ι x, ι y, ι w) → κ ≠ (ι y, ι x, ι w) → h κ = 0 := by
    rintro ⟨i, j, k⟩ k1 k2
    rw [hpt]
    by_cases hg0 : g (i, j, k) = 0
    · rw [hg0, mul_zero]
    have hA : i = ι x ∨ j = ι x ∨ k = x := by
      by_contra hc; push Not at hc; exact hg0 (va _ hc.1 hc.2.1 hc.2.2)
    have hB : i = ι y ∨ j = ι y ∨ k = y := by
      by_contra hc; push Not at hc; exact hg0 (vb _ hc.1 hc.2.1 hc.2.2)
    have hC : i = w ∨ j = w ∨ k = ι w := by
      by_contra hc; push Not at hc; exact hg0 (vc _ hc.1 hc.2.1 hc.2.2)
    refine mul_eq_zero_of_left (sub_eq_zero.2 ?_) _
    simp only
    rcases hC with rfl | rfl | rfl
    · rcases hA with e | rfl | rfl
      · exact absurd e (by w22neq hι)
      · rcases hB with e | e | rfl
        · exact absurd e (by w22neq hι)
        · exact absurd e (by w22neq hι)
        · rw [tw, tix, toth _ (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι),
            map_one]; ring
      · rcases hB with e | rfl | e
        · exact absurd e (by w22neq hι)
        · rw [tw, tiy, tix, map_one]; ring
        · exact absurd e (by w22neq hι)
    · rcases hA with rfl | e | rfl
      · rcases hB with e | e | rfl
        · exact absurd e (by w22neq hι)
        · exact absurd e (by w22neq hι)
        · rw [tw, tix, toth _ (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι),
            map_one]; ring
      · exact absurd e (by w22neq hι)
      · rcases hB with rfl | e | e
        · rw [tw, tiy, tix, map_one]; ring
        · exact absurd e (by w22neq hι)
        · exact absurd e (by w22neq hι)
    · rcases hA with rfl | rfl | e
      · rcases hB with e | rfl | e
        · exact absurd e (by w22neq hι)
        · exact absurd rfl k1
        · exact absurd e (by w22neq hι)
      · rcases hB with rfl | e | e
        · exact absurd rfl k2
        · exact absurd e (by w22neq hι)
        · exact absurd e (by w22neq hι)
      · exact absurd e (by w22neq hι)
  have hval : h (ι x, ι y, ι w) = (σ μ - μ) * (l * (l * (σ l * f (x, y, w)))) := by
    rw [hpt, ← hv]
    simp only
    rw [tix, tiy, hι, tw]; ring
  have heq := altM_eq_of_support (iota_ne hι h1) (hYA hmem) hsupp
  refine ⟨ι x, ι y, ι w, tri_iota hι ⟨hx, hy, hw, h1, h2, h3, h4, h5, h6⟩,
    mem_of_smul_mem' (s := h (ι x, ι y, ι w)) ?_ (heq ▸ hmem)⟩
  rw [hval]
  exact mul_ne_zero (sub_ne_zero.2 hμ) (mul_ne_zero hl0 (mul_ne_zero hl0
    (mul_ne_zero ((map_ne_zero σ).2 hl0) hne)))

end ConcA

theorem rowId_one_add_ss {L : Type*} [Fintype L] [DecidableEq L] {r₁ c₁ r₂ c₂ x : L} (v₁ v₂ : K)
    (h₁ : x ≠ r₁) (h₂ : x ≠ r₂) :
    RowId (1 + (single r₁ c₁ v₁ - single r₂ c₂ v₂) : Matrix L L K) x :=
  rowId_one_add fun u => by simp [Ne.symm h₁, Ne.symm h₂]

theorem sum_one_add_ss₂ {L : Type*} [Fintype L] [DecidableEq L] {r₁ c₁ r₂ c₂ : L} (v₁ v₂ : K)
    (h : r₂ ≠ r₁) (F : L → K) :
    ∑ u, (1 + (single r₁ c₁ v₁ - single r₂ c₂ v₂) : Matrix L L K) r₂ u * F u =
      F r₂ - v₂ * F c₂ := by
  rw [sum_add_row, sum_one_row, sum_sub_row, sum_single_row, sum_single_row,
    ite_eq_right (Ne.symm h), ite_eq_left rfl]
  ring

section ConcM

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
  (hYA : Y ≤ (W17Ax.Alt : Submodule K (Idx n → K)))
include hσ hσ1 hι hfix hn hY hYA

/-- **Step B1 on the mixed product**: a value at `(a, ι a, y)`. -/
theorem concB1M {f : I3 (Fin n) → K} (hf : f ∈ Y) {a y : Fin n} (ha : ι a ≠ a) (hy : ι y ≠ y)
    (hay : a ≠ y) (hay' : a ≠ ι y) (hne : f (a, ι a, y) ≠ 0)
    (h0 : ∀ p q r, Tri ι p q r → f (p, q, r) = 0) :
    ∃ g ∈ Y, ∃ p q r, Tri ι p q r ∧ g (p, q, r) ≠ 0 := by
  obtain ⟨d, hd, hdl, hidl⟩ := exists_fresh hι hfix [a, ι a, y, ι y] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdl hidl
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdl
  obtain ⟨he1, he2, he3, he4⟩ := hidl
  have hα : f (ι a, a, y) ≠ 0 := by
    rw [(W17Ax.mem_Alt.1 (hYA hf)).1]; exact neg_ne_zero.2 hne
  obtain ⟨c, hc⟩ := exists_c_ne hσ1 (f (d, ι d, y)) hα
  have hM : UG σ ι (xS σ ι c d (ι a)) := ug_xS hσ hι c hd (hyp_iota hι ha) (Ne.symm hd2)
  have hda : d ≠ ι (ι a) := by rw [hι a]; exact hd1
  have hj : ∀ F : Fin n → K, ∑ v, xS σ ι c d (ι a) a v * F v = F a - σ c * F (ι d) := by
    intro F
    have := sum_xS_j (σ := σ) (ι := ι) c (i := d) (j := ι a) hda F
    rwa [hι a] at this
  have t1 : Tri ι d a y := ⟨hd, ha, hy, hd1, hd2, hd3, hd4, hay, hay'⟩
  have t2 : Tri ι (ι a) (ι d) y := ⟨hyp_iota hι ha, hyp_iota hι hd, hy, iota_ne hι (Ne.symm hd1),
    by rw [hι d]; exact Ne.symm hd2, ne_iota hι hay', iota_ne hι hay, ne_iota hι hd4,
    iota_ne hι hd3⟩
  refine ⟨_, hY _ hM f hf, d, a, y, t1, ?_⟩
  rw [dl_xS hι hσ, krM_eval12 (rowId_one_add_ss _ _ (by w22neq hι) (by w22neq hι))]
  have hj' : ∀ u, ∑ v, xS σ ι c d (ι a) a v * f (u, v, y) = f (u, a, y) - σ c * f (u, ι d, y) :=
    fun u => hj (fun v => f (u, v, y))
  simp only [hj']
  rw [sum_xS_i c hda, h0 _ _ _ t1, h0 _ _ _ t2]
  convert hc using 1
  ring

omit hσ1 hYA in
/-- **Step B2 on the mixed product**: a value at `(a, y, ι a)`. -/
theorem concB2M {f : I3 (Fin n) → K} (hf : f ∈ Y) {a y : Fin n} (ha : ι a ≠ a) (hy : ι y ≠ y)
    (hay : a ≠ y) (hay' : a ≠ ι y) (hne : f (a, y, ι a) ≠ 0)
    (h0 : ∀ p q r, Tri ι p q r → f (p, q, r) = 0) :
    ∃ g ∈ Y, ∃ p q r, Tri ι p q r ∧ g (p, q, r) ≠ 0 := by
  obtain ⟨d, hd, hdl, hidl⟩ := exists_fresh hι hfix [a, y] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdl hidl
  obtain ⟨_, _⟩ := hdl
  obtain ⟨_, _⟩ := hidl
  have hM : UG σ ι (xS σ ι 1 (ι a) d) := ug_xS hσ hι 1 (hyp_iota hι ha) hd (by w22neq hι)
  have t1 : Tri ι a y d := ⟨ha, hy, hd, hay, hay', by w22neq hι, by w22neq hι, by w22neq hι,
    by w22neq hι⟩
  refine ⟨_, hY _ hM f hf, a, y, d, t1, ?_⟩
  rw [dl_xS hι hσ, hι, krM_eval3 (rowId_xS (by w22neq hι) (by w22neq hι))
    (rowId_xS (by w22neq hι) (by w22neq hι)), sum_one_add_ss₂ _ _ (by w22neq hι), h0 _ _ _ t1]
  simpa using hne

/-- **A nonzero value at three distinct hyperbolic letters** gives a basic tensor. -/
theorem concHM {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q)
    (hr : ι r ≠ r) (hpq : p ≠ q) (hpr : r ≠ p) (hqr : r ≠ q) (hne : f (p, q, r) ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  have fin : (∃ g ∈ Y, ∃ p q r, Tri ι p q r ∧ g (p, q, r) ≠ 0) →
      ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
    rintro ⟨g, hg, x, y, w, ht, hxyw⟩
    exact concAM hσ hσ1 hι hfix hn hY hYA hg ht hxyw
  by_cases hT : ∃ p q r, Tri ι p q r ∧ f (p, q, r) ≠ 0
  · obtain ⟨x, y, w, ht, hxyw⟩ := hT
    exact concAM hσ hσ1 hι hfix hn hY hYA hf ht hxyw
  push Not at hT
  have h0 : ∀ p q r, Tri ι p q r → f (p, q, r) = 0 := fun p q r h => hT p q r h
  by_cases e1 : q = ι p
  · subst e1
    exact fin <| concB1M hσ hσ1 hι hfix hn hY hYA hf hp hr (Ne.symm hpr) (by w22neq hι) hne h0
  by_cases e2 : r = ι p
  · subst e2
    exact fin <| concB2M hσ hι hfix hn hY hf hp hq hpq (by w22neq hι) hne h0
  by_cases e3 : r = ι q
  · subst e3
    refine fin <| concB2M hσ hι hfix hn hY hf hq hp (Ne.symm hpq) (by w22neq hι) ?_ h0
    rw [(W17Ax.mem_Alt.1 (hYA hf)).1]; exact neg_ne_zero.2 hne
  exact absurd (h0 p q r ⟨hp, hq, hr, hpq, by w22neq hι, Ne.symm hpr, by w22neq hι,
    Ne.symm hqr, by w22neq hι⟩) hne

/-- **Concentration on the mixed product**: a nonzero value at three distinct letters gives a
basic tensor of three distinct classes. -/
theorem conc_mixed {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hpq : p ≠ q) (hpr : r ≠ p)
    (hqr : r ≠ q) (hne : f (p, q, r) ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  by_cases hH : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ f (p, q, r) ≠ 0
  · obtain ⟨x, y, w, hx, hy, hw, a1, a2, a3, hxyw⟩ := hH
    exact concHM hσ hσ1 hι hfix hn hY hYA hf hx hy hw a1 a2 a3 hxyw
  push Not at hH
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  -- a value with the anisotropic letter in the dual position
  have dualZ : ∀ x y z, ι x ≠ x → ι y ≠ y → ι z = z → x ≠ y → f (x, y, z) ≠ 0 →
      ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
    intro x y z hx hy hz hxy hxyz
    have hxz : x ≠ z := fun e => hx (by rw [e, hz])
    have hyz : y ≠ z := fun e => hy (by rw [e, hz])
    obtain ⟨k, hk, hkl, hikl⟩ := exists_fresh hι hfix [x, y, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hkl hikl
    obtain ⟨_, _, hkz⟩ := hkl
    obtain ⟨_, _, _⟩ := hikl
    have hM : UG σ ι (xZ σ ι a₀ 1 k z) := ug_xZ hσ hι ha₀ hk hz
    refine concHM hσ hσ1 hι hfix hn hY hYA (hY _ hM f hf) hx hy (hyp_iota hι hk) hxy
      (by w22neq hι) (by w22neq hι) (r := ι k) ?_
    rw [dl_xZ hι hσ _ _ _ _ hz, krM_eval3 (rowId_xZ (by w22neq hι) hxz)
      (rowId_xZ (by w22neq hι) hyz)]
    rw [sum_add_row, sum_one_row, sum_add_row, sum_sub_row, sum_single_row, sum_single_row,
      sum_single_row, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun e => hkz (by
        have := congrArg ι e; rw [hι, hz] at this; exact this.symm)),
      hH x y k hx hy hk hxy (by w22neq hι) (by w22neq hι),
      hH x y (ι k) hx hy (hyp_iota hι hk) hxy (by w22neq hι) (by w22neq hι)]
    simpa using hxyz
  -- a value with the anisotropic letter in the first position
  have natZ : ∀ z y w, ι y ≠ y → ι w ≠ w → ι z = z → w ≠ y → f (z, y, w) ≠ 0 →
      ∃ a b c, Tri ι a b c ∧ bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
    intro z y w hy hw hz hwy hzyw
    have hyz : y ≠ z := fun e => hy (by rw [e, hz])
    have hwz : w ≠ z := fun e => hw (by rw [e, hz])
    obtain ⟨k, hk, hkl, hikl⟩ := exists_fresh hι hfix [y, w, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hkl hikl
    obtain ⟨_, _, hkz⟩ := hkl
    obtain ⟨_, _, _⟩ := hikl
    have hM : UG σ ι (xZ σ ι a₀ 1 k z) := ug_xZ hσ hι ha₀ hk hz
    refine concHM hσ hσ1 hι hfix hn hY hYA (hY _ hM f hf) hk hy hw (by w22neq hι)
      (by w22neq hι) hwy (p := k) ?_
    have hrow : RowId (dl σ ι (xZ σ ι a₀ 1 k z)) w := by
      rw [dl_xZ hι hσ _ _ _ _ hz]
      exact rowId_one_add fun u => by
        simp [show ι k ≠ w by w22neq hι, Ne.symm hwz]
    rw [krM_eval1 (rowId_xZ (by w22neq hι) hyz) hrow, sum_xZ_k a₀ 1 hkz,
      hH k y w hk hy hw (by w22neq hι) (by w22neq hι) hwy,
      hH (ι k) y w (hyp_iota hι hk) hy hw (by w22neq hι) (by w22neq hι) hwy, map_one]
    simpa using hzyw
  have hA := hYA hf
  obtain ⟨halt, -⟩ := W17Ax.mem_Alt.1 hA
  by_cases hp : ι p = p
  · have hq : ι q ≠ q := fun e => hpq (hfix p q hp e)
    have hr : ι r ≠ r := fun e => hpr (hfix r p e hp)
    exact natZ p q r hq hr hp hqr hne
  by_cases hq : ι q = q
  · have hr : ι r ≠ r := fun e => hqr (hfix r q e hq)
    refine natZ q p r hp hr hq hpr ?_
    rw [halt]; exact neg_ne_zero.2 hne
  by_cases hr : ι r = r
  · exact dualZ p q r hp hq hr hpq hne
  exact absurd (hH p q r hp hq hr hpq hpr hqr) hne

end ConcM

end GroupIso.W22Ax
