import GroupIso.ThreeTensor.Alg3.W20Ax.OConc

/-!
# Generation of the alternating tensors of the orthogonal cube by root elements of `Ω`

In the standard orthogonal coordinates (`GroupIso.W15Ax`, `2 ≠ 0`, at least nine hyperbolic
classes), let `Y` be an `Ω`-invariant subspace of the cube containing one basic alternating tensor
`e_{e₁} ∧ e_{e₂} ∧ e_{e₃}` at hyperbolic letters of distinct classes. Then `Y` contains all the
alternating tensors (`alt_le_of_one`):

* the root element `xR u x` maps `e_x` to `e_x + e_u`, which moves one letter (`aT_moveH`); so all
  the basic tensors at hyperbolic letters of distinct classes lie in `Y` (`aT_good`);
* `xZ c e z` maps `e_{c'}` to `e_{c'} - d_z⁻¹ e_z - e_e - gz e_{e'}`, which brings in anisotropic
  letters (`aT_aniso`);
* `xR b' a` maps `e_a` to `e_a + e_{b'}` and `e_b` to `e_b - e_{a'}`, which gives the sums
  `e_a ∧ e_{a'} ∧ e_w + e_b ∧ e_{b'} ∧ e_w` (`aT_pair_sum`), hence, with three classes and
  `2 ≠ 0`, each `e_a ∧ e_{a'} ∧ e_w` (`aT_pair`);
* the basic alternating tensors at the increasing triples (for a rank of the letters) span the
  alternating tensors (`alt_le_of_basis`).

This is the generation step of the type `ω₃` (the image of `Λ³V`, `cubic:ternary-pure-powers`) for the
orthogonal groups in characteristic three, by group elements only. All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The basic alternating tensor. -/
abbrev aT (x y z : OL m k) : I3 (OL m k) → K := altT (ev x) (ev y) (ev z)

section Swap

variable {Y : Submodule K (I3 (OL m k) → K)}

theorem mem_aT_12 {x y z : OL m k} : aT y x z ∈ Y ↔ aT x y z ∈ Y := by
  rw [aT, altT_swap12, Y.neg_mem_iff]
theorem mem_aT_23 {x y z : OL m k} : aT x z y ∈ Y ↔ aT x y z ∈ Y := by
  rw [aT, altT_swap23, Y.neg_mem_iff]
theorem mem_aT_13 {x y z : OL m k} : aT z y x ∈ Y ↔ aT x y z ∈ Y := by
  rw [aT, altT_swap13, Y.neg_mem_iff]

end Swap

/-! ## Rank of the letters -/

/-- An injective rank of the letters. -/
def rkO : OL m k → ℕ
  | .inl a => 2 * a.1.val + if a.2 then 1 else 0
  | .inr z => 2 * m + z.val

theorem rkO_inj : Function.Injective (rkO : OL m k → ℕ) := by
  intro x y h
  rcases x with ⟨i, s⟩ | z <;> rcases y with ⟨j, t⟩ | w
  · have hi := i.2; have hj := j.2
    cases s <;> cases t <;> simp only [rkO, Bool.false_eq_true, ite_true, ite_false] at h
    · rw [Fin.ext (by omega : i.val = j.val)]
    · omega
    · omega
    · rw [Fin.ext (by omega : i.val = j.val)]
  · have hi := i.2
    cases s <;> simp only [rkO, Bool.false_eq_true, ite_true, ite_false] at h <;> omega
  · have hj := j.2
    cases t <;> simp only [rkO, Bool.false_eq_true, ite_true, ite_false] at h <;> omega
  · simp only [rkO] at h; rw [Fin.ext (by omega : z.val = w.val)]

/-! ## Spanning -/

theorem aT_supp {x y z : OL m k} {κ : I3 (OL m k)} (h : (aT x y z : I3 (OL m k) → K) κ ≠ 0) :
    κ = (x, y, z) ∨ κ = (x, z, y) ∨ κ = (y, x, z) ∨ κ = (y, z, x) ∨ κ = (z, x, y) ∨
      κ = (z, y, x) := by
  obtain ⟨i, j, l⟩ := κ
  rw [aT, altT_ev_apply] at h
  by_cases c1 : i = x ∧ j = y ∧ l = z
  · obtain ⟨rfl, rfl, rfl⟩ := c1; exact Or.inl rfl
  by_cases c2 : i = x ∧ j = z ∧ l = y
  · obtain ⟨rfl, rfl, rfl⟩ := c2; exact Or.inr (Or.inl rfl)
  by_cases c3 : i = y ∧ j = x ∧ l = z
  · obtain ⟨rfl, rfl, rfl⟩ := c3; exact Or.inr (Or.inr (Or.inl rfl))
  by_cases c4 : i = y ∧ j = z ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c4; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  by_cases c5 : i = z ∧ j = x ∧ l = y
  · obtain ⟨rfl, rfl, rfl⟩ := c5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  by_cases c6 : i = z ∧ j = y ∧ l = x
  · obtain ⟨rfl, rfl, rfl⟩ := c6; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [c1, c2, c3, c4, c5, c6, ite_false, sub_zero, add_zero] at h
  exact absurd rfl h

theorem aT_self {x y z : OL m k} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    (aT x y z : I3 (OL m k) → K) (x, y, z) = 1 := by
  rw [aT, altT_ev_apply]; simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]

/-- **The basic alternating tensors span the alternating tensors.** -/
theorem alt_le_of_basis {Y : Submodule K (I3 (OL m k) → K)}
    (hall : ∀ x y z : OL m k, x ≠ y → x ≠ z → y ≠ z → aT x y z ∈ Y) :
    (Alt : Submodule K (I3 (OL m k) → K)) ≤ Y := by
  classical
  intro f hf
  set f' : I3 (OL m k) → K := ∑ ι, (if IncR rkO ι then f ι else 0) • aT ι.1 ι.2.1 ι.2.2
    with hf'
  have hne : ∀ ι : I3 (OL m k), IncR rkO ι → ι.1 ≠ ι.2.1 ∧ ι.1 ≠ ι.2.2 ∧ ι.2.1 ≠ ι.2.2 :=
    fun ι h => ⟨fun e => by have := h.1; rw [e] at this; omega,
      fun e => by have := h.1.trans h.2; rw [e] at this; omega,
      fun e => by have := h.2; rw [e] at this; omega⟩
  have hmem : f' ∈ Y := Y.sum_mem fun ι _ => by
    split_ifs with h
    · exact Y.smul_mem _ (hall _ _ _ (hne ι h).1 (hne ι h).2.1 (hne ι h).2.2)
    · rw [zero_smul]; exact Y.zero_mem
  have hA : f' ∈ (Alt : Submodule K (I3 (OL m k) → K)) :=
    Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (altT_mem _ _ _)
  have hval : ∀ κ, IncR rkO κ → f' κ = f κ := by
    intro κ hκ
    rw [hf', Finset.sum_apply, Finset.sum_eq_single κ]
    · obtain ⟨x, y, z⟩ := κ
      obtain ⟨h1, h2, h3⟩ := hne _ hκ
      rw [Pi.smul_apply, ite_eq_left_of_eq_true _ _ (eq_true hκ), aT_self h1 h2 h3, smul_eq_mul, mul_one]
    · intro ι _ hικ
      rw [Pi.smul_apply]
      split_ifs with h
      · rw [smul_eq_mul]
        refine mul_eq_zero_of_right _ (by_contra fun h' => ?_)
        obtain ⟨x, y, z⟩ := ι
        obtain ⟨r1, r2⟩ := h
        obtain ⟨r3, r4⟩ := hκ
        simp only at r1 r2
        rcases aT_supp h' with e | e | e | e | e | e <;> rw [e] at r3 r4 <;>
          simp only at r3 r4 <;> first | exact hικ e.symm | omega
      · rw [zero_smul]
    · intro h; exact absurd (Finset.mem_univ κ) h
  have h0 : f - f' = 0 := alt_inc_zero rkO_inj (Submodule.sub_mem _ hf hA) fun κ hκ => by
    rw [Pi.sub_apply, hval κ hκ, sub_self]
  rw [sub_eq_zero.1 h0]
  exact hmem

/-! ## Moves -/

section Moves

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0)

include hd hY h2

/-- `xR u x` replaces the letter `x` by `u` in the first position. -/
theorem aT_move {u x : Lt m} (hux : u.1 ≠ x.1) {y z : OL m k} (hy1 : y ≠ .inl x)
    (hy2 : y ≠ .inl (pt u)) (hz1 : z ≠ .inl x) (hz2 : z ≠ .inl (pt u))
    (h : aT (.inl x) y z ∈ Y) : aT (.inl u) y z ∈ Y := by
  have := pres_xR hd hY h2 hux _ h
  have hx2 : (Sum.inl x : OL m k) ≠ .inl (pt u) := nL (Ne.symm hux)
  rw [aT, kr_altT, xR_ev, xR_ev, xR_ev] at this
  simp only [hy1, hy2, hz1, hz2, hx2, ite_true, ite_false, sub_zero, add_zero] at this
  rw [altT_add1] at this
  exact (Y.add_mem_iff_right h).1 this

theorem aT_moveH {u x y z : Lt m} (hux : u.1 ≠ x.1) (hyx : y.1 ≠ x.1) (hyu : y.1 ≠ u.1)
    (hzx : z.1 ≠ x.1) (hzu : z.1 ≠ u.1) (h : aT (.inl x) (.inl y) (.inl z) ∈ Y) :
    aT (.inl u) (.inl y) (.inl z) ∈ Y :=
  aT_move hd hY h2 hux (nL hyx) (nL hyu) (nL hzx) (nL hzu) h

/-- **All the basic tensors at hyperbolic letters of distinct classes.** -/
theorem aT_good (hm : 9 ≤ m) {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1)
    (h₂₃ : e₂.1 ≠ e₃.1) (he : aT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) {x y z : Lt m}
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    aT (.inl x) (.inl y) (.inl z) ∈ Y := by
  classical
  obtain ⟨j₁, hj₁⟩ := exists_fresh ([e₁.1, e₂.1, e₃.1, x.1, y.1, z.1].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₂, hj₂⟩ := exists_fresh ([e₁.1, e₂.1, e₃.1, x.1, y.1, z.1, j₁].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₃, hj₃⟩ := exists_fresh ([e₁.1, e₂.1, e₃.1, x.1, y.1, z.1, j₁, j₂].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hj₁ hj₂ hj₃
  obtain ⟨n11, n12, n13, n14, n15, n16⟩ := hj₁
  obtain ⟨n21, n22, n23, n24, n25, n26, n27⟩ := hj₂
  obtain ⟨n31, n32, n33, n34, n35, n36, n37, n38⟩ := hj₃
  set f₁ : Lt m := (j₁, false)
  set f₂ : Lt m := (j₂, false)
  set f₃ : Lt m := (j₃, false)
  have q1 : f₁.1 = j₁ := rfl
  have q2 : f₂.1 = j₂ := rfl
  have q3 : f₃.1 = j₃ := rfl
  have s1 : aT (.inl f₁) (.inl e₂) (.inl e₃) ∈ Y :=
    aT_moveH hd hY h2 (by rw [q1]; cls_ne) (by cls_ne) (by rw [q1]; cls_ne) (by cls_ne)
      (by rw [q1]; cls_ne) he
  have s2 : aT (.inl f₁) (.inl f₂) (.inl e₃) ∈ Y := by
    rw [← mem_aT_12] at s1 ⊢
    exact aT_moveH hd hY h2 (by rw [q2]; cls_ne) (by rw [q1]; cls_ne) (by rw [q1, q2]; cls_ne)
      (by cls_ne) (by rw [q2]; cls_ne) s1
  have s3 : aT (.inl f₁) (.inl f₂) (.inl f₃) ∈ Y := by
    rw [← mem_aT_13] at s2 ⊢
    exact aT_moveH hd hY h2 (by rw [q3]; cls_ne) (by rw [q2]; cls_ne) (by rw [q2, q3]; cls_ne)
      (by rw [q1]; cls_ne) (by rw [q1, q3]; cls_ne) s2
  have s4 : aT (.inl x) (.inl f₂) (.inl f₃) ∈ Y :=
    aT_moveH hd hY h2 (by rw [q1]; cls_ne) (by rw [q1, q2]; cls_ne) (by rw [q2]; cls_ne)
      (by rw [q1, q3]; cls_ne) (by rw [q3]; cls_ne) s3
  have s5 : aT (.inl x) (.inl y) (.inl f₃) ∈ Y := by
    rw [← mem_aT_12] at s4 ⊢
    exact aT_moveH hd hY h2 (by rw [q2]; cls_ne) (by cls_ne) (by cls_ne) (by rw [q2, q3]; cls_ne)
      (by rw [q3]; cls_ne) s4
  rw [← mem_aT_13] at s5 ⊢
  exact aT_moveH hd hY h2 (by rw [q3]; cls_ne) (by cls_ne) (by cls_ne) (by cls_ne) (by cls_ne) s5

/-- `xZ c e z` brings in the anisotropic letter `z` in the third position. -/
theorem aT_aniso {c e : Lt m} (hce : e.1 ≠ c.1) (z : Fin k) {x y : OL m k}
    (hx1 : x ≠ .inr z) (hx2 : x ≠ .inl (pt e)) (hx3 : x ≠ .inl e) (hx4 : x ≠ .inl (pt c))
    (hy1 : y ≠ .inr z) (hy2 : y ≠ .inl (pt e)) (hy3 : y ≠ .inl e) (hy4 : y ≠ .inl (pt c))
    (h₁ : aT x y (.inl (pt c)) ∈ Y) (h₂ : aT x y (.inl e) ∈ Y) (h₃ : aT x y (.inl (pt e)) ∈ Y) :
    aT x y (.inr z) ∈ Y := by
  have := pres_xZ (z := z) hd hY h2 hce _ h₁
  have ex : ∀ w : OL m k, w ≠ .inr z → w ≠ .inl (pt e) → w ≠ .inl e → w ≠ .inl (pt c) →
      xZ d c e z *ᵥ (ev w : OL m k → K) = ev w := fun w h1 h2 h3 h4 => by
    rw [xZ_ev, R_ev, R_ev, R_ev]
    simp [h1, h2, h3, h4]
  have hc : xZ d c e z *ᵥ (ev (.inl (pt c)) : OL m k → K) = ev (.inl (pt c)) +
      ((-(d z)⁻¹) • ev (.inr z) + (-1 : K) • ev (.inl e) + (-gz d z) • ev (.inl (pt e))) := by
    have a1 : (Sum.inl (pt c) : OL m k) ≠ .inr z := by simp
    have a2 : (Sum.inl (pt c) : OL m k) ≠ .inl (pt e) := nL (Ne.symm hce)
    have a3 : (Sum.inl (pt c) : OL m k) ≠ .inl e := nL (Ne.symm hce)
    rw [xZ_ev, R_ev, R_ev, R_ev]
    simp only [a1, a2, a3, ite_true, ite_false, ptO_inl, ptO_inr, pt_pt, gs_inl, gs_inr]
    module
  rw [aT, kr_altT, ex x hx1 hx2 hx3 hx4, ex y hy1 hy2 hy3 hy4, hc, altT_add3, altT_add3,
    altT_add3, altT_smul3, altT_smul3, altT_smul3] at this
  have h4 := (Y.add_mem_iff_right h₁).1 this
  have h5 := (Y.add_mem_iff_left (Y.smul_mem (-gz d z) h₃)).1 h4
  have h6 := (Y.add_mem_iff_left (Y.smul_mem (-1 : K) h₂)).1 h5
  exact mem_of_smul_mem' (neg_ne_zero.2 (inv_ne_zero (hd z))) h6

/-- `xR b' a` gives the sums of two partner tensors. -/
theorem aT_pair_sum {a b : Lt m} (hab : a.1 ≠ b.1) {w : OL m k} (hw1 : w ≠ .inl a)
    (hw2 : w ≠ .inl b) (h₁ : aT (.inl a) (.inl b) w ∈ Y)
    (h₂ : aT (.inl (pt b)) (.inl (pt a)) w ∈ Y) :
    aT (.inl a) (.inl (pt a)) w + aT (.inl b) (.inl (pt b)) w ∈ Y := by
  have := pres_xR hd hY h2 (a := pt b) (b := a) (Ne.symm hab) _ h₁
  have a2 : (Sum.inl b : OL m k) ≠ .inl a := nL (Ne.symm hab)
  rw [aT, kr_altT, xR_ev, xR_ev, xR_ev] at this
  have a2' : (Sum.inl a : OL m k) ≠ .inl b := nL hab
  simp only [a2, a2', hw1, hw2, pt_pt, ite_true, ite_false, sub_zero, zero_sub, add_zero,
    ← sub_eq_add_neg] at this
  have e : altT ((ev (.inl a : OL m k) : OL m k → K) + ev (.inl (pt b))) (ev (.inl b) -
      ev (.inl (pt a))) (ev w) =
      aT (.inl a) (.inl b) w - aT (.inl (pt b)) (.inl (pt a)) w -
        (aT (.inl a) (.inl (pt a)) w + aT (.inl b) (.inl (pt b)) w) := by
    simp only [aT, altT, t3_add_left, t3_sub_left, t3_add_mid, t3_sub_mid, t3_add_right,
      t3_sub_right]
    abel
  rw [e] at this
  have h3 := (Y.sub_mem_iff_right (Y.sub_mem h₁ h₂)).1 this
  exact h3

/-- **One partner tensor**, from three classes and `2 ≠ 0`. -/
theorem aT_pair {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {w : OL m k} (hwa : ∀ s, w ≠ .inl (a.1, s)) (hwb : ∀ s, w ≠ .inl (b.1, s))
    (hwc : ∀ s, w ≠ .inl (c.1, s))
    (hfree : ∀ x y : Lt m, x.1 ≠ y.1 → (x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1) →
      (y.1 = a.1 ∨ y.1 = b.1 ∨ y.1 = c.1) → aT (.inl x) (.inl y) w ∈ Y) :
    aT (.inl a) (.inl (pt a)) w ∈ Y := by
  have hw : ∀ x : Lt m, (x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1) → w ≠ .inl x := by
    rintro ⟨i, s⟩ (h | h | h) <;> simp only at h <;> subst h
    exacts [hwa s, hwb s, hwc s]
  have S : ∀ x y : Lt m, x.1 ≠ y.1 → (x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1) →
      (y.1 = a.1 ∨ y.1 = b.1 ∨ y.1 = c.1) →
      aT (.inl x) (.inl (pt x)) w + aT (.inl y) (.inl (pt y)) w ∈ Y := fun x y hxy hx hy =>
    aT_pair_sum hd hY h2 hxy (hw x hx) (hw y hy) (hfree x y hxy hx hy)
      (hfree (pt y) (pt x) (Ne.symm hxy) (by simpa using hy) (by simpa using hx))
  have sab := S a b hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have sac := S a c hac (Or.inl rfl) (Or.inr (Or.inr rfl))
  have sbc := S b c hbc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have e : (2 : K) • (aT (.inl a) (.inl (pt a)) w : I3 (OL m k) → K) =
      (aT (.inl a) (.inl (pt a)) w + aT (.inl b) (.inl (pt b)) w) +
        (aT (.inl a) (.inl (pt a)) w + aT (.inl c) (.inl (pt c)) w) -
        (aT (.inl b) (.inl (pt b)) w + aT (.inl c) (.inl (pt c)) w) := by
    rw [two_smul]; abel
  exact mem_of_smul_mem' h2 (e ▸ Y.sub_mem (Y.add_mem sab sac) sbc)

end Moves

end GroupIso.W20Ax
