import GroupIso.ThreeTensor.Alg3.W22Ax.KAConc

/-!
# Generation of `KA` for `SU(σ, Hs ι)`

From one basic tensor `e_a ∧ e_b ⊗ e_c^*` (three hyperbolic letters of distinct classes) in a
subspace `Y` of the mixed product invariant under `SU(σ, Hs ι)`:

* short root elements move the natural letters and the dual letter (`mvN1`, `mvD`), so all basic
  tensors of three distinct classes lie in `Y` (`gen_triM`);
* the relations `c X - σ(c) Z` give `e_a ∧ e_{ι a} ⊗ e_w^*`, a dual move gives
  `e_a ∧ e_y ⊗ e_{ι a}^*`, and root elements through the anisotropic letter the basic tensors with
  `z` (`gen_allM`);
* the differences `e_i ∧ e_k ⊗ e_k^* - e_i ∧ e_j ⊗ e_j^*` lie in `Y` (`delta_all`).

Helpers for the simple layer `KA / AA` (`cubic:mixed-powers`). All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax
  Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem bt_mem_swap {Y : Submodule K (I3 (Fin n) → K)} {u v w : Fin n → K} (h : bt u v w ∈ Y) :
    bt v u w ∈ Y := by
  rw [bt_swap]; exact Y.neg_mem h

section Moves

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) {ι : Fin n → Fin n} (hι : Function.Involutive ι)
  {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
include hσ hι hY

/-- **Moving the first natural letter** `a ↦ i`. -/
theorem mvN1 {a b c i : Fin n} (h : bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (ha : ι a ≠ a) (hai : a ≠ i) (hai' : a ≠ ι i) (hba : b ≠ a) (hbi : b ≠ ι i) (hca : c ≠ ι a)
    (hci : c ≠ i) : bt (ev i : Fin n → K) (ev b) (ev c) ∈ Y := by
  have hM := hY _ (ug_xS hσ hι (1 : K) hi ha hai) _ h
  rw [kr_bt, dl_xS hι hσ, xS_ev, xS_ev, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
    single_mulVec_ev, single_mulVec_ev] at hM
  simp only [hba, hbi, hai', hca, hci, ite_true, ite_false, sub_zero, add_zero, one_smul,
    bt_add1] at hM
  simpa using Y.sub_mem hM h

theorem mvN2 {a b c i : Fin n} (h : bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (hb : ι b ≠ b) (hbi : b ≠ i) (hbi' : b ≠ ι i) (hab : a ≠ b) (hai : a ≠ ι i) (hcb : c ≠ ι b)
    (hci : c ≠ i) : bt (ev a : Fin n → K) (ev i) (ev c) ∈ Y :=
  bt_mem_swap (mvN1 hσ hι hY (bt_mem_swap h) hi hb hbi hbi' hab hai hcb hci)

/-- **Moving the dual letter** `c ↦ c'`. -/
theorem mvD {a b c c' : Fin n} (h : bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hc : ι c ≠ c)
    (hc' : ι c' ≠ c') (hcc : c ≠ c') (hcc' : c ≠ ι c') (hac : a ≠ ι c) (hac' : a ≠ c')
    (hbc : b ≠ ι c) (hbc' : b ≠ c') : bt (ev a : Fin n → K) (ev b) (ev c') ∈ Y := by
  have hM := hY _ (ug_xS hσ hι (1 : K) (hyp_iota hι hc') (hyp_iota hι hc)
    (iota_ne hι hcc)) _ h
  rw [kr_bt, dl_xS hι hσ, hι, hι, xS_ev, xS_ev, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.sub_mulVec, single_mulVec_ev, single_mulVec_ev, hι] at hM
  simp only [hac, hac', hbc, hbc', hcc', ite_true, ite_false, sub_zero, add_zero, one_smul,
    map_one, bt_add3] at hM
  simpa using Y.sub_mem hM h

end Moves

section Gen

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
include hσ hι hfix hn hY

/-- **All basic tensors of three distinct classes** from one. -/
theorem gen_triM {a b c : Fin n} (habc : Tri ι a b c)
    (h : bt (ev a : Fin n → K) (ev b) (ev c) ∈ Y) {x y w : Fin n} (hxyw : Tri ι x y w) :
    bt (ev x : Fin n → K) (ev y) (ev w) ∈ Y := by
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
  have s1 := mvN1 hσ hι hY h hd1 ha (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s2 := mvN2 hσ hι hY s1 hd2 hb (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s3 := mvD hσ hι hY s2 hc hd3 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s4 := mvN1 hσ hι hY s3 hx hd1 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s5 := mvN2 hσ hι hY s4 hy hd2 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  exact mvD hσ hι hY s5 hd3 hw (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)

variable (hall : ∀ x y w, Tri ι x y w → bt (ev x : Fin n → K) (ev y) (ev w) ∈ Y)
include hσ1 hall

/-- **The basic tensors `e_a ∧ e_{ι a} ⊗ e_w^*`.** -/
theorem gen_pair1 {a w : Fin n} (ha : ι a ≠ a) (hw : ι w ≠ w) (haw : a ≠ w) (haw' : a ≠ ι w) :
    bt (ev a : Fin n → K) (ev (ι a)) (ev w) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [a, w] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have t1 : Tri ι a d w := ⟨ha, hd, hw, by w22neq hι, by w22neq hι, haw, haw', by w22neq hι,
    by w22neq hι⟩
  have t2 : Tri ι (ι d) (ι a) w := ⟨hyp_iota hι hd, hyp_iota hι ha, hw, by w22neq hι,
    by rw [hι]; w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι⟩
  refine mem_of_forall_c hσ1 (B := bt (ev (ι d)) (ev d) (ev w)) fun c => ?_
  have hM := hY _ (ug_xS hσ hι c (hyp_iota hι ha) hd (by w22neq hι)) _ (hall a d w t1)
  rw [kr_bt, dl_xS hι hσ, hι, xS_ev, xS_ev, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.sub_mulVec, single_mulVec_ev, single_mulVec_ev] at hM
  have e1 : (a = d) = False := eq_false (by w22neq hι)
  have e2 : (a = ι (ι a)) = True := eq_true (hι a).symm
  have e3 : (d = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  have e4 : (w = ι d) = False := eq_false (by w22neq hι)
  have e5 : (w = ι a) = False := eq_false (by w22neq hι)
  simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hM
  have := Y.add_mem (Y.sub_mem hM (hall a d w t1)) (Y.smul_mem (σ c * c) (hall _ _ w t2))
  convert this using 1
  simp only [bt, t3_add_left, t3_add_mid, t3_sub_left, t3_sub_mid, t3_smul_left, t3_smul_mid,
      t3_zero_left, t3_zero_mid, add_zero, sub_zero]
  module

/-- **All basic tensors at three distinct hyperbolic letters.** -/
theorem gen_hypM {p q r : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hr : ι r ≠ r) (hpq : p ≠ q)
    (hrp : r ≠ p) (hrq : r ≠ q) : bt (ev p : Fin n → K) (ev q) (ev r) ∈ Y := by
  by_cases e1 : q = ι p
  · subst e1
    exact gen_pair1 hσ hσ1 hι hfix hn hY hall hp hr (Ne.symm hrp) (by w22neq hι)
  by_cases e2 : r = ι p
  · subst e2
    obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, _⟩ := l1
    obtain ⟨_, _⟩ := i1
    exact mvD hσ hι hY (hall p q d ⟨hp, hq, hd, hpq, by w22neq hι, by w22neq hι, by w22neq hι,
      by w22neq hι, by w22neq hι⟩) hd (hyp_iota hι hp) (by w22neq hι) (by rw [hι]; w22neq hι)
      (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
  by_cases e3 : r = ι q
  · subst e3
    obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, _⟩ := l1
    obtain ⟨_, _⟩ := i1
    exact mvD hσ hι hY (hall p q d ⟨hp, hq, hd, hpq, by w22neq hι, by w22neq hι, by w22neq hι,
      by w22neq hι, by w22neq hι⟩) hd (hyp_iota hι hq) (by w22neq hι) (by rw [hι]; w22neq hι)
      (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
  exact hall p q r ⟨hp, hq, hr, hpq, by w22neq hι, Ne.symm hrp, by w22neq hι, Ne.symm hrq,
    by w22neq hι⟩

/-- **The basic tensors with the anisotropic letter.** -/
theorem gen_zM {p q z : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hz : ι z = z) (hpq : p ≠ q) :
    bt (ev p : Fin n → K) (ev q) (ev z) ∈ Y ∧ bt (ev z : Fin n → K) (ev p) (ev q) ∈ Y := by
  have hpz : p ≠ z := fun e => hp (by rw [e, hz])
  have hqz : q ≠ z := fun e => hq (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, q, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _, hkz⟩ := l1
  obtain ⟨_, _, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hM := ug_xZ hσ hι ha₀ hk hz
  have hikz : ι k ≠ z := by w22neq hι
  refine ⟨?_, ?_⟩
  · have h1 := gen_hypM hσ hσ1 hι hfix hn hY hall hp hq hk hpq (by w22neq hι) (by w22neq hι)
    have h2 := gen_hypM hσ hσ1 hι hfix hn hY hall hp hq (hyp_iota hι hk) hpq (by w22neq hι)
      (by w22neq hι)
    have hx := hY _ hM _ h1
    rw [kr_bt, dl_xZ hι hσ _ _ _ _ hz, xZ_ev, xZ_ev, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, Matrix.sub_mulVec, single_mulVec_ev, single_mulVec_ev,
      single_mulVec_ev] at hx
    have e1 : (p = ι k) = False := eq_false (by w22neq hι)
    have e2 : (q = ι k) = False := eq_false (by w22neq hι)
    have e3 : (p = z) = False := eq_false hpz
    have e4 : (q = z) = False := eq_false hqz
    have e5 : (k = z) = False := eq_false hkz
    simp only [e1, e2, e3, e4, e5, ↓reduceIte, map_one] at hx
    have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem (σ a₀) h2)
    convert this using 1
    simp only [bt, t3_add_right, t3_smul_right, add_zero, sub_zero, one_smul]
    module
  · have h1 := gen_hypM hσ hσ1 hι hfix hn hY hall (hyp_iota hι hk) hp hq (by w22neq hι)
      (by w22neq hι) (by w22neq hι)
    have h2 := gen_hypM hσ hσ1 hι hfix hn hY hall hk hp hq (by w22neq hι) (by w22neq hι)
      (by w22neq hι)
    have hx := hY _ hM _ h1
    rw [kr_bt, dl_xZ hι hσ _ _ _ _ hz, xZ_ev, xZ_ev, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, Matrix.sub_mulVec, single_mulVec_ev, single_mulVec_ev,
      single_mulVec_ev] at hx
    have e1 : (p = ι k) = False := eq_false (by w22neq hι)
    have e2 : (q = k) = False := eq_false (by w22neq hι)
    have e3 : (p = z) = False := eq_false hpz
    have e4 : (q = z) = False := eq_false hqz
    have e5 : (ι k = z) = False := eq_false hikz
    simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hx
    have := Y.sub_mem (Y.sub_mem hx h1) (Y.smul_mem a₀ h2)
    convert this using 1
    simp only [bt, t3_add_left, t3_add_mid, t3_smul_left, t3_smul_mid, add_zero, sub_zero, one_smul]
    module

/-- **All basic tensors at three distinct letters.** -/
theorem gen_allM {p q r : Fin n} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    bt (ev p : Fin n → K) (ev q) (ev r) ∈ Y := by
  by_cases hp : ι p = p
  · have hq : ι q ≠ q := fun e => hpq (hfix p q hp e)
    have hr : ι r ≠ r := fun e => hrp (hfix r p e hp)
    exact (gen_zM hσ hσ1 hι hfix hn hY hall hq hr hp (Ne.symm hrq)).2
  by_cases hq : ι q = q
  · have hr : ι r ≠ r := fun e => hrq (hfix r q e hq)
    exact bt_mem_swap (gen_zM hσ hσ1 hι hfix hn hY hall hp hr hq (Ne.symm hrp)).2
  by_cases hr : ι r = r
  · exact (gen_zM hσ hσ1 hι hfix hn hY hall hp hq hr hpq).1
  exact gen_hypM hσ hσ1 hι hfix hn hY hall hp hq hr hpq hrp hrq

end Gen

end GroupIso.W22Ax
