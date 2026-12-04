import GroupIso.ThreeTensor.Alg3.W22Ax.GamConc

/-!
# `GamP3` is simple for `SU(σ, Hs ι)` in characteristic three

`gam_simple`: in the standard unitary coordinates of `W22Ax/Std.lean` with `3 = 0`, a subspace of
`GamP3` (`GroupIso.W16Ax.GamP3`, the invariant tensors with zero diagonal) invariant under
`SU(σ, Hs ι)` is zero or all of `GamP3`. This is the type `ω₁ + ω₂` of `cubic:ternary-pure-powers` for the
special unitary groups in characteristic three over every finite field, in particular over `F_9`.
From a basic symmetric tensor of three distinct classes (`conc_gam`), short root elements move the
letters, the relations `c X - σ(c) Z` give the tensors with a pair of partner letters, one more
root element the tensors with a repeated letter, and root elements through the anisotropic letter
the tensors with `z`; the basic symmetric tensors span `GamP3` (`GroupIso.W16Ax.gamP3_le_span`).
All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

section Gen

variable (h3 : (3 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
include hσ hι hY

/-- **Moving a letter** of a basic symmetric tensor. -/
theorem mvS {a b c i : Fin n} (h : symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (ha : ι a ≠ a) (hai : a ≠ i) (hai' : a ≠ ι i) (hba : b ≠ a) (hca : c ≠ a) (hbi : b ≠ ι i)
    (hci : c ≠ ι i) : symT (ev i : Fin n → K) (ev b) (ev c) ∈ Y := by
  have hM := hY _ (ug_xS hσ hι (1 : K) hi ha hai) _ h
  rw [kr_symT, xS_ev, xS_ev, xS_ev] at hM
  simp only [hba, hca, hbi, hci, hai', ↓reduceIte, sub_zero, add_zero, one_smul,
    symT_add1] at hM
  simpa using Y.sub_mem hM h

include hfix hn in
/-- **All basic symmetric tensors of three distinct classes** from one. -/
theorem gen_triS {a b c : Fin n} (habc : Tri ι a b c)
    (h : symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) {x y w : Fin n} (hxyw : Tri ι x y w) :
    symT (ev x : Fin n → K) (ev y) (ev w) ∈ Y := by
  have m2 : ∀ {a b c i : Fin n}, symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y → ι i ≠ i →
      ι b ≠ b → b ≠ i → b ≠ ι i → a ≠ b → c ≠ b → a ≠ ι i → c ≠ ι i →
      symT (ev a : Fin n → K) (ev i) (ev c) ∈ Y := by
    intro a b c i h hi hb h1 h2 h3 h4 h5 h6
    rw [symT_swap12] at h ⊢
    exact mvS hσ hι hY h hi hb h1 h2 h3 h4 h5 h6
  have m3 : ∀ {a b c i : Fin n}, symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y → ι i ≠ i →
      ι c ≠ c → c ≠ i → c ≠ ι i → b ≠ c → a ≠ c → b ≠ ι i → a ≠ ι i →
      symT (ev a : Fin n → K) (ev b) (ev i) ∈ Y := by
    intro a b c i h hi hc h1 h2 h3 h4 h5 h6
    rw [symT_swap13] at h ⊢
    exact mvS hσ hι hY h hi hc h1 h2 h3 h4 h5 h6
  obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5, h6⟩ := habc
  obtain ⟨hx, hy, hw, k1, k2, k3, k4, k5, k6⟩ := hxyw
  obtain ⟨d1, hd1, l1, i1⟩ := exists_fresh hι hfix [a, b, c, x, y, w] (by simp; omega)
  obtain ⟨d2, hd2, l2, i2⟩ := exists_fresh hι hfix [a, b, c, x, y, w, d1] (by simp; omega)
  obtain ⟨d3, hd3, l3, i3⟩ := exists_fresh hι hfix [a, b, c, x, y, w, d1, d2] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1 l2 i2 l3 i3
  obtain ⟨_, _, _, _, _, _⟩ := l1
  obtain ⟨_, _, _, _, _, _⟩ := i1
  obtain ⟨_, _, _, _, _, _, _⟩ := l2
  obtain ⟨_, _, _, _, _, _, _⟩ := i2
  obtain ⟨_, _, _, _, _, _, _, _⟩ := l3
  obtain ⟨_, _, _, _, _, _, _, _⟩ := i3
  have s1 := mvS hσ hι hY h hd1 ha (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s2 := m2 s1 hd2 hb (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s3 := m3 s2 hd3 hc (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s4 := mvS hσ hι hY s3 hx hd1 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s5 := m2 s4 hy hd2 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  exact m3 s5 hw hd3 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)

end Gen

section Gen2

variable (h3 : (3 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
  (hall : ∀ x y w, Tri ι x y w → symT (ev x : Fin n → K) (ev y) (ev w) ∈ Y)
include hσ hσ1 hι hfix hn hY hall

theorem gen_pairS {a w : Fin n} (ha : ι a ≠ a) (hw : ι w ≠ w) (haw : a ≠ w) (haw' : a ≠ ι w) :
    symT (ev a : Fin n → K) (ev (ι a)) (ev w) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [a, w] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have t1 : Tri ι a d w := ⟨ha, hd, hw, by w22neq hι, by w22neq hι, haw, haw', by w22neq hι,
    by w22neq hι⟩
  have t2 : Tri ι (ι d) (ι a) w := ⟨hyp_iota hι hd, hyp_iota hι ha, hw, by w22neq hι,
    by rw [hι]; w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι⟩
  refine mem_of_forall_c hσ1 (B := symT (ev (ι d)) (ev d) (ev w)) fun c => ?_
  have hM := hY _ (ug_xS hσ hι c (hyp_iota hι ha) hd (by w22neq hι)) _ (hall a d w t1)
  rw [kr_symT, xS_ev, xS_ev, xS_ev] at hM
  have e1 : (a = d) = False := eq_false (by w22neq hι)
  have e2 : (a = ι (ι a)) = True := eq_true (hι a).symm
  have e3 : (d = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  have e4 : (w = d) = False := eq_false (by w22neq hι)
  have e5 : (w = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hM
  have := Y.add_mem (Y.sub_mem hM (hall a d w t1)) (Y.smul_mem (σ c * c) (hall _ _ w t2))
  convert this using 1
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right,
    add_zero, sub_zero]
  module

theorem gen_hypS {p q r : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hr : ι r ≠ r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : symT (ev p : Fin n → K) (ev q) (ev r) ∈ Y := by
  by_cases e1 : q = ι p
  · subst e1
    exact gen_pairS hσ hσ1 hι hfix hn hY hall hp hr hpr (by w22neq hι)
  by_cases e2 : r = ι p
  · subst e2
    rw [symT_swap23]
    exact gen_pairS hσ hσ1 hι hfix hn hY hall hp hq hpq (by w22neq hι)
  by_cases e3 : r = ι q
  · subst e3
    rw [symT_swap12, symT_swap23]
    exact gen_pairS hσ hσ1 hι hfix hn hY hall hq hp (Ne.symm hpq) (by w22neq hι)
  exact hall p q r ⟨hp, hq, hr, hpq, by w22neq hι, hpr, by w22neq hι, hqr, by w22neq hι⟩

theorem gen_zS {p q z : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hz : ι z = z) (hpq : p ≠ q) :
    symT (ev p : Fin n → K) (ev q) (ev z) ∈ Y := by
  have hpz : p ≠ z := fun e => hp (by rw [e, hz])
  have hqz : q ≠ z := fun e => hq (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, q, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _, hkz⟩ := l1
  obtain ⟨_, _, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have h1 := gen_hypS hσ hσ1 hι hfix hn hY hall hp hq (hyp_iota hι hk) hpq (by w22neq hι)
    (by w22neq hι)
  have h2 := gen_hypS hσ hσ1 hι hfix hn hY hall hp hq hk hpq (by w22neq hι) (by w22neq hι)
  have hx := hY _ (ug_xZ hσ hι ha₀ hk hz) _ h1
  rw [kr_symT, xZ_ev, xZ_ev, xZ_ev] at hx
  have e1 : (p = ι k) = False := eq_false (by w22neq hι)
  have e2 : (q = ι k) = False := eq_false (by w22neq hι)
  have e3 : (p = z) = False := eq_false hpz
  have e4 : (q = z) = False := eq_false hqz
  have e5 : (ι k = z) = False := eq_false (by w22neq hι)
  simp only [e1, e2, e3, e4, e5, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
  have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem a₀ h2)
  convert this using 1
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
    t3_smul_right]
  module

theorem gen_WS {p q : Fin n} (hp : ι p ≠ p) (hpq : p ≠ q) :
    symT (ev p : Fin n → K) (ev p) (ev q) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  -- the basic tensor `symT e_d e_p e_q` with distinct letters
  have base : ∀ r, r ≠ p → r ≠ d → symT (ev d : Fin n → K) (ev p) (ev r) ∈ Y := by
    intro r hrp hrd
    by_cases hr : ι r = r
    · exact gen_zS hσ hσ1 hι hfix hn hY hall hd hp hr (by w22neq hι)
    · exact gen_hypS hσ hσ1 hι hfix hn hY hall hd hp hr (by w22neq hι) (Ne.symm hrd)
        (Ne.symm hrp)
  by_cases hq : q = ι p
  · subst hq
    have h1 := base (ι p) (by w22neq hι) (by w22neq hι)
    have h3 := base (ι d) (by w22neq hι) (by w22neq hι)
    have hx := hY _ (ug_xS hσ hι (1 : K) hp hd (by w22neq hι)) _ h1
    rw [kr_symT, xS_ev, xS_ev, xS_ev] at hx
    have e1 : (p = d) = False := eq_false (by w22neq hι)
    have e2 : (p = ι p) = False := eq_false (Ne.symm hp)
    have e3 : (d = ι p) = False := eq_false (by w22neq hι)
    have e4 : (ι p = d) = False := eq_false (by w22neq hι)
    simp only [e1, e2, e3, e4, ↓reduceIte, map_one, one_smul] at hx
    -- `symT e_p e_p e_{ι d}` with `ι d` of another class
    have h4 : symT (ev p : Fin n → K) (ev p) (ev (ι d)) ∈ Y := by
      have g1 := base (ι d) (by w22neq hι) (by w22neq hι)
      have hx' := hY _ (ug_xS hσ hι (1 : K) hp hd (by w22neq hι)) _ g1
      rw [kr_symT, xS_ev, xS_ev, xS_ev] at hx'
      have f1 : (ι d = d) = False := eq_false (hyp_iota hι hd |> fun _ => hd)
      have f2 : (ι d = ι p) = False := eq_false (by w22neq hι)
      simp only [e1, e2, e3, f1, f2, ↓reduceIte, one_smul, sub_zero, add_zero, symT_add1] at hx'
      convert Y.sub_mem hx' g1 using 1
      abel
    have := Y.add_mem (Y.add_mem (Y.sub_mem hx h1) h3) h4
    convert this using 1
    simp only [symT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
      t3_zero_left, t3_zero_mid, t3_zero_right, add_zero, sub_zero]
    module
  · have g1 := base q (Ne.symm hpq) (by w22neq hι)
    have hx' := hY _ (ug_xS hσ hι (1 : K) hp hd (by w22neq hι)) _ g1
    rw [kr_symT, xS_ev, xS_ev, xS_ev] at hx'
    have e1 : (p = d) = False := eq_false (by w22neq hι)
    have e2 : (p = ι p) = False := eq_false (Ne.symm hp)
    have f1 : (q = d) = False := eq_false (by w22neq hι)
    have f2 : (q = ι p) = False := eq_false hq
    have e3 : (d = ι p) = False := eq_false (by w22neq hι)
    simp only [e1, e2, e3, f1, f2, ↓reduceIte, one_smul, sub_zero, add_zero, symT_add1] at hx'
    convert Y.sub_mem hx' g1 using 1
    abel

theorem gen_ZZS {z p : Fin n} (hz : ι z = z) (hp : ι p ≠ p) :
    symT (ev z : Fin n → K) (ev z) (ev p) ∈ Y := by
  have hpz : p ≠ z := fun e => hp (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, hkz⟩ := l1
  obtain ⟨_, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have h1 : symT (ev (ι k) : Fin n → K) (ev z) (ev p) ∈ Y := by
    rw [symT_swap23]; exact gen_zS hσ hσ1 hι hfix hn hY hall (hyp_iota hι hk) hp hz (by w22neq hι)
  have h2 : symT (ev (ι k) : Fin n → K) (ev k) (ev p) ∈ Y :=
    gen_hypS hσ hσ1 hι hfix hn hY hall (hyp_iota hι hk) hk hp (by w22neq hι) (by w22neq hι)
      (by w22neq hι)
  have h4 : symT (ev k : Fin n → K) (ev z) (ev p) ∈ Y := by
    rw [symT_swap23]; exact gen_zS hσ hσ1 hι hfix hn hY hall hk hp hz (by w22neq hι)
  have h5 : symT (ev k : Fin n → K) (ev k) (ev p) ∈ Y :=
    gen_WS hσ hσ1 hι hfix hn hY hall hk (by w22neq hι)
  have hx := hY _ (ug_xZ hσ hι ha₀ hk hz) _ h1
  rw [kr_symT, xZ_ev, xZ_ev, xZ_ev] at hx
  have e1 : (p = ι k) = False := eq_false (by w22neq hι)
  have e3 : (p = z) = False := eq_false hpz
  have e5 : (ι k = z) = False := eq_false (by w22neq hι)
  have e6 : (z = ι k) = False := eq_false (by w22neq hι)
  simp only [e1, e3, e5, e6, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
  have := Y.add_mem (Y.add_mem (Y.sub_mem (Y.add_mem (Y.sub_mem hx h1) (Y.smul_mem (σ 1) h2))
    (Y.smul_mem a₀ h4)) (Y.smul_mem (a₀ * σ 1) h5)) (Y.smul_mem (σ 1) h4)
  convert this using 1
  simp only [symT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right]
  module

include h3 in
/-- **All basic symmetric tensors.** -/
theorem gen_allS (a b c : Fin n) : symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  have hW : ∀ p q, p ≠ q → symT (ev p : Fin n → K) (ev p) (ev q) ∈ Y := by
    intro p q hpq
    by_cases hp : ι p = p
    · have hq : ι q ≠ q := fun e => hpq (hfix p q hp e)
      exact gen_ZZS hσ hσ1 hι hfix hn hY hall hp hq
    exact gen_WS hσ hσ1 hι hfix hn hY hall hp hpq
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have e : symT (ev a : Fin n → K) (ev a) (ev a) = (6 : K) • t3 (ev a) (ev a) (ev a) := by
        simp only [symT]; module
      rw [e, show (6 : K) = 0 by linear_combination 2 * h3, zero_smul]
      exact Y.zero_mem
    exact hW a c hac
  by_cases hac : a = c
  · subst hac; rw [← symT_swap23]; exact hW a b hab
  by_cases hbc : b = c
  · subst hbc; rw [← symT_swap13]; exact hW b a (Ne.symm hab)
  by_cases ha : ι a = a
  · have hb : ι b ≠ b := fun e => hab (hfix a b ha e)
    have hc : ι c ≠ c := fun e => hac (hfix a c ha e)
    rw [← symT_swap13]
    exact gen_zS hσ hσ1 hι hfix hn hY hall hc hb ha (Ne.symm hbc)
  by_cases hb : ι b = b
  · have hc : ι c ≠ c := fun e => hbc (hfix b c hb e)
    rw [← symT_swap23]
    exact gen_zS hσ hσ1 hι hfix hn hY hall ha hc hb hac
  by_cases hc : ι c = c
  · exact gen_zS hσ hσ1 hι hfix hn hY hall ha hb hc hab
  exact gen_hypS hσ hσ1 hι hfix hn hY hall ha hb hc hab hac hbc

end Gen2

/-- **`GamP3` is simple for `SU(σ, Hs ι)`** in characteristic three (the type `ω₁ + ω₂`,
`cubic:ternary-pure-powers`, for the special unitary groups over every finite field of characteristic
three). -/
theorem gam_simple (h3 : (3 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {ι : Fin n → Fin n} (hι : Function.Involutive ι)
    (hfix : ∀ z w, ι z = z → ι w = w → z = w) (hn : 64 ≤ n) {Y : Submodule K (Idx n → K)}
    (hY : SUInv σ ι Y) (hYG : Y ≤ W16Ax.GamP3) : Y = ⊥ ∨ Y = W16Ax.GamP3 := by
  by_cases h : Y = ⊥
  · exact Or.inl h
  right
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a, b, c, ht, hb⟩ := conc_gam h3 hσ hσ1 hι hfix hn hY hYG hf hne
  have hall := fun x y w (h : Tri ι x y w) => gen_triS hσ hι hfix hn hY ht hb h
  refine le_antisymm hYG ((W16Ax.gamP3_le_span (W16Ax.two_ne_zero_of h3)).trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨i, j, k⟩, rfl⟩
  change W16Ax.symv _ _ _ ∈ Y
  rw [symv_eq_symT]
  exact gen_allS h3 hσ hσ1 hι hfix hn hY hall i j k

end GroupIso.W22Ax
