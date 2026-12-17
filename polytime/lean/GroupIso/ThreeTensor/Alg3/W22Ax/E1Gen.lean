import GroupIso.ThreeTensor.Alg3.W22Ax.E1Conc

/-!
# `E1` is simple for `SU(σ, Hs ι)` in characteristic two

`e1_simple`: in the standard unitary coordinates of `W22Ax/Std.lean` with `2 = 0`, a subspace of
the layer `E1 = om(V^{⊗3})` of `e V^{⊗3}` (`GroupIso.W16Ax.E1`) invariant under `SU(σ, Hs ι)` is
zero or all of `E1`. This is the type `ω₁ + ω₂` of `cubic:binary-pure-powers` for the special unitary
groups in characteristic two over every finite field, in particular over `F_4` (where `SU` has
more invariant subspaces than `SL_n(4)` on the cube, but not inside `E1`). From a vector
`W(b; a) = uT e_b e_b e_a` (`conc_e1`), short root elements `1 + c E_{ip} - σ(c) E_{ι p, ι i}`
give the vectors `W(p; q)` and `uT e_r e_s e_t` of distinct classes (from `c L + c² W'`), the
relations `c X - σ(c) Z` give those with a pair of partner letters, one more root element gives
`W(p; ι p)`, and root elements through the anisotropic letter the vectors with `z`; these are the
vectors `om(e_a ⊗ e_b ⊗ e_c)`, which span `E1`. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- `c L + c² W ∈ Y` for all `c` gives `L, W ∈ Y`. -/
theorem mem_of_quad {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K) {M : Type*} [AddCommGroup M]
    [Module K M] {Y : Submodule K M} {A B : M} (h : ∀ c : K, c • A + c ^ 2 • B ∈ Y) :
    A ∈ Y ∧ B ∈ Y := by
  obtain ⟨μ, hμ⟩ := exists_moved hσ1
  have hμ0 : μ ≠ 0 := fun e => hμ (by rw [e, map_zero])
  have hμ1 : μ ≠ 1 := fun e => hμ (by rw [e, map_one])
  have h1 := h 1
  have h2 := h μ
  rw [one_smul, one_pow, one_smul] at h1
  have hB : (μ - μ ^ 2) • B ∈ Y := by
    convert Y.sub_mem (Y.smul_mem μ h1) h2 using 1
    module
  have hne : μ - μ ^ 2 ≠ 0 := by
    rw [show μ - μ ^ 2 = μ * (1 - μ) by ring]
    exact mul_ne_zero hμ0 (sub_ne_zero.2 (Ne.symm hμ1))
  have hB' := mem_of_smul_mem' hne hB
  refine ⟨?_, hB'⟩
  convert Y.sub_mem h1 hB' using 1
  abel

section Gen

variable (h2 : (2 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
include h2 hσ hσ1 hι hY

/-- `W(p; q) ↦ W(i; q)` and `uT e_q e_i e_p`. -/
theorem mvW1 {p q i : Fin n} (h : uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y) (hi : ι i ≠ i)
    (hp : ι p ≠ p) (hpi : p ≠ i) (hpi' : p ≠ ι i) (hqp : q ≠ p) (hqi : q ≠ ι i) :
    uT (ev i : Fin n → K) (ev i) (ev q) ∈ Y ∧ uT (ev q : Fin n → K) (ev i) (ev p) ∈ Y := by
  have key : ∀ c : K, c • uT (ev q : Fin n → K) (ev i) (ev p) + c ^ 2 • uT (ev i) (ev i) (ev q)
      ∈ Y := by
    intro c
    have hx := Y.sub_mem (hY _ (ug_xS hσ hι c hi hp hpi) _ h) h
    rw [kr_uT, xS_ev, xS_ev] at hx
    have e1 : (q = p) = False := eq_false hqp
    have e2 : (q = ι i) = False := eq_false hqi
    have e3 : (p = ι i) = False := eq_false hpi'
    simp only [e1, e2, e3, ↓reduceIte, sub_zero, add_zero] at hx
    convert hx using 1
    rw [uT_third h2 (ev i) (ev p) (ev q)]
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
      t3_smul_right]
    module
  exact (mem_of_quad hσ1 key).symm

omit h2 hσ1 in
/-- `W(p; q) ↦ W(p; i)`. -/
theorem mvW2 {p q i : Fin n} (h : uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y) (hi : ι i ≠ i)
    (hq : ι q ≠ q) (hqi : q ≠ i) (hqi' : q ≠ ι i) (hpq : p ≠ q) (hpi : p ≠ ι i) :
    uT (ev p : Fin n → K) (ev p) (ev i) ∈ Y := by
  have hx := Y.sub_mem (hY _ (ug_xS hσ hι (1 : K) hi hq hqi) _ h) h
  rw [kr_uT, xS_ev, xS_ev] at hx
  have e1 : (p = q) = False := eq_false hpq
  have e2 : (p = ι i) = False := eq_false hpi
  have e3 : (q = ι i) = False := eq_false hqi'
  simp only [e1, e2, e3, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
  convert hx using 1
  rw [uT_add3]; abel

include hfix hn in
/-- **All `W(p; q)` of distinct hyperbolic classes, and all `uT e_r e_s e_t` of three distinct
classes**, from one `W(b; a)`. -/
theorem gen_W {b a : Fin n} (hb : ι b ≠ b) (ha : ι a ≠ a) (hba : b ≠ a) (_hba' : b ≠ ι a)
    (h : uT (ev b : Fin n → K) (ev b) (ev a) ∈ Y) :
    (∀ p q, ι p ≠ p → ι q ≠ q → p ≠ q → p ≠ ι q → uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y) ∧
    (∀ r s t, Tri ι r s t → uT (ev r : Fin n → K) (ev s) (ev t) ∈ Y) := by
  have hW : ∀ p q, ι p ≠ p → ι q ≠ q → p ≠ q → p ≠ ι q →
      uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y := by
    intro p q hp hq hpq hpq'
    obtain ⟨d1, hd1, l1, i1⟩ := exists_fresh hι hfix [a, b, p, q] (by simp; omega)
    obtain ⟨d2, hd2, l2, i2⟩ := exists_fresh hι hfix [a, b, p, q, d1] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1 l2 i2
    obtain ⟨_, _, _, _⟩ := l1
    obtain ⟨_, _, _, _⟩ := i1
    obtain ⟨_, _, _, _, _⟩ := l2
    obtain ⟨_, _, _, _, _⟩ := i2
    have s1 := mvW2 hσ hι hY h hd2 ha (by w22neq hι) (by w22neq hι) hba (by w22neq hι)
    have s2 := (mvW1 h2 hσ hσ1 hι hY s1 hd1 hb (by w22neq hι) (by w22neq hι) (by w22neq hι)
      (by w22neq hι)).1
    have s3 := mvW2 hσ hι hY s2 hq hd2 (by w22neq hι) (by w22neq hι) (by w22neq hι)
      (by w22neq hι)
    exact (mvW1 h2 hσ hσ1 hι hY s3 hp hd1 (by w22neq hι) (by w22neq hι) (by w22neq hι)
      (by w22neq hι)).1
  refine ⟨hW, fun r s t ht => ?_⟩
  obtain ⟨hr, hs, htt, h1, h1', h3, h3', h5, h5'⟩ := ht
  exact (mvW1 h2 hσ hσ1 hι hY (hW t r htt hr (Ne.symm h3) (by w22neq hι)) hs htt
    (Ne.symm h5) (by w22neq hι) h3 (by w22neq hι)).2

end Gen

section Gen2

variable (h2 : (2 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
  (hWall : ∀ p q, ι p ≠ p → ι q ≠ q → p ≠ q → p ≠ ι q → uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y)
  (hTall : ∀ r s t, Tri ι r s t → uT (ev r : Fin n → K) (ev s) (ev t) ∈ Y)
include h2 hσ hσ1 hι hfix hn hY hWall hTall

omit h2 hWall in
/-- `uT e_w e_a e_{ι a}` and `uT e_{ι a} e_a e_w`. -/
theorem gen_pairE {a w : Fin n} (ha : ι a ≠ a) (hw : ι w ≠ w) (haw : a ≠ w) (haw' : a ≠ ι w) :
    uT (ev w : Fin n → K) (ev a) (ev (ι a)) ∈ Y ∧ uT (ev (ι a) : Fin n → K) (ev a) (ev w) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [a, w] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have e1 : (a = d) = False := eq_false (by w22neq hι)
  have e2 : (a = ι (ι a)) = True := eq_true (hι a).symm
  have e3 : (d = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  have e4 : (w = d) = False := eq_false (by w22neq hι)
  have e5 : (w = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  refine ⟨mem_of_forall_c hσ1 (B := uT (ev w) (ev (ι d)) (ev d)) fun c => ?_,
    mem_of_forall_c hσ1 (B := uT (ev d) (ev (ι d)) (ev w)) fun c => ?_⟩
  · have t1 : Tri ι w a d := ⟨hw, ha, hd, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι,
      by w22neq hι, by w22neq hι⟩
    have t2 : Tri ι w (ι d) (ι a) := ⟨hw, hyp_iota hι hd, hyp_iota hι ha, by w22neq hι,
      by rw [hι]; w22neq hι, by w22neq hι, by rw [hι]; w22neq hι, by w22neq hι,
      by rw [hι]; w22neq hι⟩
    have hx := hY _ (ug_xS hσ hι c (hyp_iota hι ha) hd (by w22neq hι)) _ (hTall w a d t1)
    rw [kr_uT, xS_ev, xS_ev, xS_ev] at hx
    simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hx
    have := Y.add_mem (Y.sub_mem hx (hTall w a d t1)) (Y.smul_mem (σ c * c) (hTall _ _ _ t2))
    convert this using 1
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
      t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right,
      add_zero, sub_zero]
    module
  · have t1 : Tri ι d a w := ⟨hd, ha, hw, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι,
      haw, haw'⟩
    have t2 : Tri ι (ι a) (ι d) w := ⟨hyp_iota hι ha, hyp_iota hι hd, hw, by w22neq hι,
      by rw [hι]; w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι⟩
    have hx := hY _ (ug_xS hσ hι c (hyp_iota hι ha) hd (by w22neq hι)) _ (hTall d a w t1)
    rw [kr_uT, xS_ev, xS_ev, xS_ev] at hx
    simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hx
    have := Y.add_mem (Y.sub_mem hx (hTall d a w t1)) (Y.smul_mem (σ c * c) (hTall _ _ _ t2))
    convert this using 1
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
      t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right,
      add_zero, sub_zero]
    module

omit h2 hWall in
/-- **All `uT e_r e_s e_t` at three distinct hyperbolic letters.** -/
theorem gen_hypE {r s t : Fin n} (hr : ι r ≠ r) (hs : ι s ≠ s) (ht : ι t ≠ t) (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) : uT (ev r : Fin n → K) (ev s) (ev t) ∈ Y := by
  by_cases e1 : t = ι s
  · subst e1
    exact (gen_pairE hσ hσ1 hι hfix hn hY hTall hs hr (Ne.symm hrs) (by w22neq hι)).1
  by_cases e2 : s = ι r
  · subst e2
    have := (gen_pairE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hr) ht (by w22neq hι)
      (by w22neq hι)).2
    rwa [hι] at this
  by_cases e3 : t = ι r
  · subst e3
    have := (gen_pairE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hr) hs (by w22neq hι)
      (by w22neq hι)).2
    rw [hι, uT_swap23] at this
    exact this
  exact hTall r s t ⟨hr, hs, ht, hrs, by w22neq hι, hrt, by w22neq hι, hst, by w22neq hι⟩

omit h2 in
/-- **`W(p; ι p)`.** -/
theorem gen_Wpair {p : Fin n} (hp : ι p ≠ p) : uT (ev p : Fin n → K) (ev p) (ev (ι p)) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l1 i1
  have h1 := gen_hypE hσ hσ1 hι hfix hn hY hTall hp hd (hyp_iota hι hp) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have h3 := gen_hypE hσ hσ1 hι hfix hn hY hTall hp hd (hyp_iota hι hd) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have h4 := hWall p (ι d) hp (hyp_iota hι hd) (by w22neq hι) (by rw [hι]; w22neq hι)
  have hx := hY _ (ug_xS hσ hι (1 : K) hp hd (by w22neq hι)) _ h1
  rw [kr_uT, xS_ev, xS_ev, xS_ev] at hx
  have e1 : (p = d) = False := eq_false (by w22neq hι)
  have e2 : (p = ι p) = False := eq_false (Ne.symm hp)
  have e3 : (d = ι p) = False := eq_false (by w22neq hι)
  have e4 : (ι p = d) = False := eq_false (by w22neq hι)
  simp only [e1, e2, e3, e4, ↓reduceIte, map_one, one_smul] at hx
  have := Y.add_mem (Y.add_mem (Y.sub_mem hx h1) h3) h4
  convert this using 1
  simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_zero_left, t3_zero_mid, t3_zero_right, add_zero, sub_zero]
  module

omit h2 hWall in
/-- **The vectors with the anisotropic letter.** -/
theorem gen_zE {p q z : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hz : ι z = z) (hpq : p ≠ q) :
    uT (ev z : Fin n → K) (ev p) (ev q) ∈ Y ∧ uT (ev p : Fin n → K) (ev z) (ev q) ∈ Y := by
  have hpz : p ≠ z := fun e => hp (by rw [e, hz])
  have hqz : q ≠ z := fun e => hq (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, q, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _, hkz⟩ := l1
  obtain ⟨_, _, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hM := ug_xZ hσ hι ha₀ hk hz
  have hikz : ι k ≠ z := by w22neq hι
  have e1 : (p = ι k) = False := eq_false (by w22neq hι)
  have e2 : (q = ι k) = False := eq_false (by w22neq hι)
  have e3 : (p = z) = False := eq_false hpz
  have e4 : (q = z) = False := eq_false hqz
  have e5 : (ι k = z) = False := eq_false hikz
  refine ⟨?_, ?_⟩
  · have h1 := gen_hypE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hk) hp hq (by w22neq hι)
      (by w22neq hι) hpq
    have h3 := gen_hypE hσ hσ1 hι hfix hn hY hTall hk hp hq (by w22neq hι)
      (by w22neq hι) hpq
    have hx := hY _ hM _ h1
    rw [kr_uT, xZ_ev, xZ_ev, xZ_ev] at hx
    simp only [e1, e2, e3, e4, e5, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
    have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem a₀ h3)
    convert this using 1
    simp only [uT, t3_add_mid, t3_add_right, t3_smul_mid,
      t3_smul_right]
    module
  · have h1 := gen_hypE hσ hσ1 hι hfix hn hY hTall hp (hyp_iota hι hk) hq (by w22neq hι)
      hpq (by w22neq hι)
    have h3 := gen_hypE hσ hσ1 hι hfix hn hY hTall hp hk hq (by w22neq hι) hpq
      (by w22neq hι)
    have hx := hY _ hM _ h1
    rw [kr_uT, xZ_ev, xZ_ev, xZ_ev] at hx
    simp only [e1, e2, e3, e4, e5, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
    have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem a₀ h3)
    convert this using 1
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
      t3_smul_right]
    module

omit h2 in
/-- **`W(p; z)` and `W(z; p)`.** -/
theorem gen_WzE {p z : Fin n} (hp : ι p ≠ p) (hz : ι z = z) :
    uT (ev p : Fin n → K) (ev p) (ev z) ∈ Y ∧ uT (ev z : Fin n → K) (ev z) (ev p) ∈ Y := by
  have hpz : p ≠ z := fun e => hp (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, hkz⟩ := l1
  obtain ⟨_, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hM := ug_xZ hσ hι ha₀ hk hz
  have hikz : ι k ≠ z := by w22neq hι
  have e1 : (p = ι k) = False := eq_false (by w22neq hι)
  have e3 : (p = z) = False := eq_false hpz
  have e5 : (ι k = z) = False := eq_false hikz
  refine ⟨?_, ?_⟩
  · have h1 := hWall p (ι k) hp (hyp_iota hι hk) (by w22neq hι) (by rw [hι]; w22neq hι)
    have h3 := hWall p k hp hk (by w22neq hι) (by w22neq hι)
    have hx := hY _ hM _ h1
    rw [kr_uT] at hx
    simp only [xZ_ev] at hx
    simp only [e1, e3, e5, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
    have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem a₀ h3)
    convert this using 1
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
      t3_smul_right]
    module
  · have h1 := hWall (ι k) p (hyp_iota hι hk) hp (by w22neq hι) (by w22neq hι)
    have h3 := hWall k p hk hp (by w22neq hι) (by w22neq hι)
    have q1 := (gen_pairE hσ hσ1 hι hfix hn hY hTall hk hp (by w22neq hι)
      (by w22neq hι)).2
    have q2 := (gen_pairE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hk) hp (by w22neq hι)
      (by w22neq hι)).2
    rw [hι] at q2
    have z1 := (gen_zE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hk) hp hz
      (by w22neq hι)).1
    have z2 := (gen_zE hσ hσ1 hι hfix hn hY hTall (hyp_iota hι hk) hp hz
      (by w22neq hι)).2
    have z3 := (gen_zE hσ hσ1 hι hfix hn hY hTall hk hp hz (by w22neq hι)).1
    have z4 := (gen_zE hσ hσ1 hι hfix hn hY hTall hk hp hz (by w22neq hι)).2
    have hx := hY _ hM _ h1
    rw [kr_uT] at hx
    simp only [xZ_ev] at hx
    simp only [e1, e3, e5, ↓reduceIte, sub_zero, add_zero, one_smul] at hx
    have := Y.sub_mem (Y.sub_mem (Y.sub_mem (Y.sub_mem (Y.sub_mem (Y.sub_mem (Y.sub_mem hx h1)
      (Y.smul_mem (a₀ * a₀) h3)) (Y.smul_mem a₀ q1)) (Y.smul_mem a₀ q2)) (Y.add_mem z1 z2))
      (Y.smul_mem a₀ z3)) (Y.smul_mem a₀ z4)
    convert this using 1
    simp only [uT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
      t3_smul_right]
    module

/-- **All the vectors `uT e_a e_b e_c`.** -/
theorem gen_allE (a b c : Fin n) : uT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  have hW : ∀ p q, p ≠ q → uT (ev p : Fin n → K) (ev p) (ev q) ∈ Y := by
    intro p q hpq
    by_cases hp : ι p = p
    · have hq : ι q ≠ q := fun e => hpq (hfix p q hp e)
      exact (gen_WzE hσ hσ1 hι hfix hn hY hWall hTall hq hp).2
    by_cases hq : ι q = q
    · exact (gen_WzE hσ hσ1 hι hfix hn hY hWall hTall hp hq).1
    by_cases e : q = ι p
    · subst e; exact gen_Wpair hσ hσ1 hι hfix hn hY hWall hTall hp
    exact hWall p q hp hq hpq (by w22neq hι)
  by_cases hbc : b = c
  · subst hbc; rw [uT_rep h2]; exact Y.zero_mem
  by_cases hab : a = b
  · subst hab; exact hW a c hbc
  by_cases hac : a = c
  · subst hac; rw [← uT_swap23]; exact hW a b hab
  by_cases ha : ι a = a
  · exact (gen_zE hσ hσ1 hι hfix hn hY hTall (fun e => hab (hfix a b ha e))
      (fun e => hac (hfix a c ha e)) ha hbc).1
  by_cases hb : ι b = b
  · exact (gen_zE hσ hσ1 hι hfix hn hY hTall ha (fun e => hbc (hfix b c hb e)) hb hac).2
  by_cases hc : ι c = c
  · rw [← uT_swap23]
    exact (gen_zE hσ hσ1 hι hfix hn hY hTall ha hb hc hab).2
  exact gen_hypE hσ hσ1 hι hfix hn hY hTall ha hb hc hab hac hbc

end Gen2


/-- **`E1` is simple for `SU(σ, Hs ι)`** in characteristic two (the type `ω₁ + ω₂`, `cubic:binary-pure-powers`, for the special unitary groups over every finite field of characteristic two). -/
theorem e1_simple (h2 : (2 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {ι : Fin n → Fin n} (hι : Function.Involutive ι)
    (hfix : ∀ z w, ι z = z → ι w = w → z = w) (hn : 64 ≤ n) {Y : Submodule K (Idx n → K)}
    (hY : SUInv σ ι Y) (hYE : Y ≤ W16Ax.E1) : Y = ⊥ ∨ Y = W16Ax.E1 := by
  by_cases h : Y = ⊥
  · exact Or.inl h
  right
  have hYZ : Y ≤ (Zp : Submodule K (I3 (Fin n) → K)) := by rw [← e1_eq_zp h2]; exact hYE
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨b, a, hb, ha, hba, hba', hW⟩ := conc_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf hne
  obtain ⟨hWall, hTall⟩ := gen_W h2 hσ hσ1 hι hfix hn hY hb ha hba hba' hW
  refine le_antisymm hYE ((W16Ax.range_le_span W16Ax.om).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨i, j, k⟩, rfl⟩
  change W16Ax.omT _ _ _ ∈ Y
  rw [omT_eq_uT h2]
  exact gen_allE h2 hσ hσ1 hι hfix hn hY hWall hTall i j k

end GroupIso.W22Ax
