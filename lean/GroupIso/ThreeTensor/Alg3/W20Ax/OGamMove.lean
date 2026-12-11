import GroupIso.ThreeTensor.Alg3.W20Ax.OGamBase

/-!
# Moving symmetric tensors of the orthogonal cube by root elements of `Ω`

In the standard orthogonal coordinates (`GroupIso.W15Ax`, `2 ≠ 0`, at least nine hyperbolic
classes), for an `Ω`-invariant subspace `Y` of the cube, with `sT x y z` the symmetrized basis
tensor:

* `sT_moveH`, `sT_good`: `xR u x` moves a letter, so one `sT` at hyperbolic letters of distinct
  classes gives all of them;
* `sT_rep`: `xR a u` gives `sT a a x` from `sT a u x`;
* `sT_aniso`: `xZ c e z` brings in the anisotropic letter `z`;
* `sT_pairH`, `sT_pairZ`, `sT_pairSame`: differences of tensors with a partner pair
  (`e_a e_{a'} e_w - e_b e_{b'} e_w`, `e_c e_{c'} e_w - d_z⁻¹ e_z e_z e_w` and
  `e_w e_{w'} e_w - e_b e_{b'} e_w - e_c e_{c'} e_w`), whose contractions cancel.

These are the moves of the generation of the layer `ω₁ + ω₂` of `Γ³V` for the orthogonal groups
in characteristic three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The symmetrized basis tensor. -/
abbrev sT (x y z : OL m k) : I3 (OL m k) → K := symT (ev x) (ev y) (ev z)

theorem sT_12 (x y z : OL m k) : (sT y x z : I3 (OL m k) → K) = sT x y z := symT_swap12 _ _ _
theorem sT_23 (x y z : OL m k) : (sT x z y : I3 (OL m k) → K) = sT x y z := symT_swap23 _ _ _
theorem sT_13 (x y z : OL m k) : (sT z y x : I3 (OL m k) → K) = sT x y z := symT_swap13 _ _ _

theorem xZ_ev_pc {c e : Lt m} (hce : e.1 ≠ c.1) (z : Fin k) :
    xZ d c e z *ᵥ (ev (.inl (pt c)) : OL m k → K) = ev (.inl (pt c)) +
      ((-(d z)⁻¹) • ev (.inr z) + (-1 : K) • ev (.inl e) + (-gz d z) • ev (.inl (pt e))) := by
  have a1 : (Sum.inl (pt c) : OL m k) ≠ .inr z := by simp
  have a2 : (Sum.inl (pt c) : OL m k) ≠ .inl (pt e) := nL (Ne.symm hce)
  have a3 : (Sum.inl (pt c) : OL m k) ≠ .inl e := nL (Ne.symm hce)
  rw [xZ_ev, R_ev, R_ev, R_ev]
  simp only [a1, a2, a3, ite_true, ite_false, ptO_inl, ptO_inr, pt_pt, gs_inl, gs_inr]
  module

theorem xZ_ev_z {c e : Lt m} (_hce : e.1 ≠ c.1) (z : Fin k) :
    xZ d c e z *ᵥ (ev (.inr z) : OL m k → K) = ev (.inr z) + ev (.inl c) := by
  have a2 : (Sum.inr z : OL m k) ≠ .inl (pt e) := by simp
  have a3 : (Sum.inr z : OL m k) ≠ .inl e := by simp
  have a4 : (Sum.inr z : OL m k) ≠ .inl (pt c) := by simp
  rw [xZ_ev, R_ev, R_ev, R_ev]
  simp [a2, a3, a4]

theorem xZ_ev_id {c e : Lt m} {z : Fin k} {w : OL m k} (h1 : w ≠ .inr z) (h2 : w ≠ .inl (pt e))
    (h3 : w ≠ .inl e) (h4 : w ≠ .inl (pt c)) :
    xZ d c e z *ᵥ (ev w : OL m k → K) = ev w := by
  rw [xZ_ev, R_ev, R_ev, R_ev]
  simp [h1, h2, h3, h4]

section Moves

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0)

include hd hY h2

theorem sT_move {u x : Lt m} (hux : u.1 ≠ x.1) {y z : OL m k} (hy1 : y ≠ .inl x)
    (hy2 : y ≠ .inl (pt u)) (hz1 : z ≠ .inl x) (hz2 : z ≠ .inl (pt u))
    (h : sT (.inl x) y z ∈ Y) : sT (.inl u) y z ∈ Y := by
  have := pres_xR hd hY h2 hux _ h
  have hx2 : (Sum.inl x : OL m k) ≠ .inl (pt u) := nL (Ne.symm hux)
  rw [sT, kr_symT, xR_ev, xR_ev, xR_ev] at this
  simp only [hy1, hy2, hz1, hz2, hx2, ite_true, ite_false, sub_zero, add_zero] at this
  rw [symT_add1] at this
  exact (Y.add_mem_iff_right h).1 this

theorem sT_moveH {u x y z : Lt m} (hux : u.1 ≠ x.1) (hyx : y.1 ≠ x.1) (hyu : y.1 ≠ u.1)
    (hzx : z.1 ≠ x.1) (hzu : z.1 ≠ u.1) (h : sT (.inl x) (.inl y) (.inl z) ∈ Y) :
    sT (.inl u) (.inl y) (.inl z) ∈ Y :=
  sT_move hd hY h2 hux (nL hyx) (nL hyu) (nL hzx) (nL hzu) h

theorem sT_good (hm : 9 ≤ m) {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1)
    (h₂₃ : e₂.1 ≠ e₃.1) (he : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) {x y z : Lt m}
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
    sT (.inl x) (.inl y) (.inl z) ∈ Y := by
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
  have s1 : sT (.inl f₁) (.inl e₂) (.inl e₃) ∈ Y :=
    sT_moveH hd hY h2 (by rw [q1]; cls_ne) (by cls_ne) (by rw [q1]; cls_ne) (by cls_ne)
      (by rw [q1]; cls_ne) he
  have s2 : sT (.inl f₁) (.inl f₂) (.inl e₃) ∈ Y := by
    rw [← sT_12] at s1 ⊢
    exact sT_moveH hd hY h2 (by rw [q2]; cls_ne) (by rw [q1]; cls_ne) (by rw [q1, q2]; cls_ne)
      (by cls_ne) (by rw [q2]; cls_ne) s1
  have s3 : sT (.inl f₁) (.inl f₂) (.inl f₃) ∈ Y := by
    rw [← sT_13] at s2 ⊢
    exact sT_moveH hd hY h2 (by rw [q3]; cls_ne) (by rw [q2]; cls_ne) (by rw [q2, q3]; cls_ne)
      (by rw [q1]; cls_ne) (by rw [q1, q3]; cls_ne) s2
  have s4 : sT (.inl x) (.inl f₂) (.inl f₃) ∈ Y :=
    sT_moveH hd hY h2 (by rw [q1]; cls_ne) (by rw [q1, q2]; cls_ne) (by rw [q2]; cls_ne)
      (by rw [q1, q3]; cls_ne) (by rw [q3]; cls_ne) s3
  have s5 : sT (.inl x) (.inl y) (.inl f₃) ∈ Y := by
    rw [← sT_12] at s4 ⊢
    exact sT_moveH hd hY h2 (by rw [q2]; cls_ne) (by cls_ne) (by cls_ne) (by rw [q2, q3]; cls_ne)
      (by rw [q3]; cls_ne) s4
  rw [← sT_13] at s5 ⊢
  exact sT_moveH hd hY h2 (by rw [q3]; cls_ne) (by cls_ne) (by cls_ne) (by cls_ne) (by cls_ne) s5

/-- `xR a u` gives `sT a a x` from `sT a u x`. -/
theorem sT_rep {a u : Lt m} (hau : a.1 ≠ u.1) {x : OL m k} (hx1 : x ≠ .inl u)
    (hx2 : x ≠ .inl (pt a)) (h : sT (.inl a) (.inl u) x ∈ Y) : sT (.inl a) (.inl a) x ∈ Y := by
  have := pres_xR hd hY h2 hau _ h
  have a1 : (Sum.inl a : OL m k) ≠ .inl u := nL hau
  have a2 : (Sum.inl a : OL m k) ≠ .inl (pt a) := by simp [ne_pt]
  have a3 : (Sum.inl u : OL m k) ≠ .inl (pt a) := nL (Ne.symm hau)
  rw [sT, kr_symT, xR_ev, xR_ev, xR_ev] at this
  simp only [a1, a2, a3, hx1, hx2, ite_true, ite_false, sub_zero, add_zero] at this
  rw [symT_add2] at this
  exact (Y.add_mem_iff_right h).1 this

/-- `xZ c e z` brings in the anisotropic letter `z` in the third position. -/
theorem sT_aniso {c e : Lt m} (hce : e.1 ≠ c.1) (z : Fin k) {x y : OL m k}
    (hx1 : x ≠ .inr z) (hx2 : x ≠ .inl (pt e)) (hx3 : x ≠ .inl e) (hx4 : x ≠ .inl (pt c))
    (hy1 : y ≠ .inr z) (hy2 : y ≠ .inl (pt e)) (hy3 : y ≠ .inl e) (hy4 : y ≠ .inl (pt c))
    (h₁ : sT x y (.inl (pt c)) ∈ Y) (h₂ : sT x y (.inl e) ∈ Y) (h₃ : sT x y (.inl (pt e)) ∈ Y) :
    sT x y (.inr z) ∈ Y := by
  have := pres_xZ (z := z) hd hY h2 hce _ h₁
  rw [sT, kr_symT, xZ_ev_id hx1 hx2 hx3 hx4, xZ_ev_id hy1 hy2 hy3 hy4, xZ_ev_pc hce,
    symT_add3, symT_add3, symT_add3, symT_smul3, symT_smul3, symT_smul3] at this
  have h4 := (Y.add_mem_iff_right h₁).1 this
  have h5 := (Y.add_mem_iff_left (Y.smul_mem (-gz d z) h₃)).1 h4
  have h6 := (Y.add_mem_iff_left (Y.smul_mem (-1 : K) h₂)).1 h5
  exact mem_of_smul_mem' (neg_ne_zero.2 (inv_ne_zero (hd z))) h6

/-- `xR b' a`: the difference of two hyperbolic partner tensors at the same third letter. -/
theorem sT_pairH {a b : Lt m} (hab : a.1 ≠ b.1) {w : OL m k} (hw1 : w ≠ .inl a)
    (hw2 : w ≠ .inl b) (h₁ : sT (.inl a) (.inl b) w ∈ Y)
    (h₂ : sT (.inl (pt b)) (.inl (pt a)) w ∈ Y) :
    sT (.inl b) (.inl (pt b)) w - sT (.inl a) (.inl (pt a)) w ∈ Y := by
  have := pres_xR hd hY h2 (a := pt b) (b := a) (Ne.symm hab) _ h₁
  have a2 : (Sum.inl b : OL m k) ≠ .inl a := nL (Ne.symm hab)
  have a2' : (Sum.inl a : OL m k) ≠ .inl b := nL hab
  rw [sT, kr_symT, xR_ev, xR_ev, xR_ev] at this
  simp only [a2, a2', hw1, hw2, pt_pt, ite_true, ite_false, sub_zero, zero_sub, add_zero,
    ← sub_eq_add_neg] at this
  have e : symT ((ev (.inl a : OL m k) : OL m k → K) + ev (.inl (pt b))) (ev (.inl b) -
      ev (.inl (pt a))) (ev w) =
      sT (.inl a) (.inl b) w - sT (.inl (pt b)) (.inl (pt a)) w +
        (sT (.inl b) (.inl (pt b)) w - sT (.inl a) (.inl (pt a)) w) := by
    simp only [sT, symT, t3_add_left, t3_sub_left, t3_add_mid, t3_sub_mid, t3_add_right,
      t3_sub_right]
    abel
  rw [e] at this
  exact (Y.add_mem_iff_right (Y.sub_mem h₁ h₂)).1 this

/-- `xZ c e z`: an anisotropic partner tensor against a hyperbolic one. -/
theorem sT_pairZ {c e : Lt m} (hce : e.1 ≠ c.1) (z : Fin k) {w : OL m k}
    (hw1 : w ≠ .inr z) (hw2 : w ≠ .inl (pt e)) (hw3 : w ≠ .inl e) (hw4 : w ≠ .inl (pt c))
    (h₁ : sT (.inl (pt c)) (.inr z) w ∈ Y) (h₂ : sT (.inr z) (.inl c) w ∈ Y)
    (h₃ : sT (.inl e) (.inr z) w ∈ Y) (h₄ : sT (.inl e) (.inl c) w ∈ Y)
    (h₅ : sT (.inl (pt e)) (.inr z) w ∈ Y) (h₆ : sT (.inl (pt e)) (.inl c) w ∈ Y) :
    sT (.inl c) (.inl (pt c)) w - (d z)⁻¹ • sT (.inr z) (.inr z) w ∈ Y := by
  have := pres_xZ (z := z) hd hY h2 hce _ h₁
  rw [sT, kr_symT, xZ_ev_id hw1 hw2 hw3 hw4, xZ_ev_pc hce, xZ_ev_z hce] at this
  have e : symT ((ev (.inl (pt c)) : OL m k → K) + ((-(d z)⁻¹) • ev (.inr z) +
      (-1 : K) • ev (.inl e) + (-gz d z) • ev (.inl (pt e)))) (ev (.inr z) + ev (.inl c)) (ev w) =
      sT (.inl (pt c)) (.inr z) w + (-(d z)⁻¹) • sT (.inr z) (.inl c) w +
        (-1 : K) • sT (.inl e) (.inr z) w + (-1 : K) • sT (.inl e) (.inl c) w +
        (-gz d z) • sT (.inl (pt e)) (.inr z) w + (-gz d z) • sT (.inl (pt e)) (.inl c) w +
        (sT (.inl c) (.inl (pt c)) w - (d z)⁻¹ • sT (.inr z) (.inr z) w) := by
    simp only [sT, symT, t3_add_left, t3_add_mid, t3_add_right, t3_smul_left, t3_smul_mid,
      t3_smul_right]
    module
  rw [e] at this
  refine (Y.add_mem_iff_right ?_).1 this
  exact Y.add_mem (Y.add_mem (Y.add_mem (Y.add_mem (Y.add_mem h₁ (Y.smul_mem _ h₂))
    (Y.smul_mem _ h₃)) (Y.smul_mem _ h₄)) (Y.smul_mem _ h₅)) (Y.smul_mem _ h₆)

/-- `xR w b`: the tensor `e_w e_{w'} e_w` against two hyperbolic partner tensors. -/
theorem sT_pairSame {w b c : Lt m} (hwb : w.1 ≠ b.1) (hwc : w.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    (h₁ : sT (.inl b) (.inl (pt w)) (.inl w) - sT (.inl c) (.inl (pt c)) (.inl b) ∈ Y)
    (h₂ : sT (.inl w) (.inl w) (.inl (pt b)) ∈ Y) :
    sT (.inl w) (.inl (pt w)) (.inl w) - sT (.inl b) (.inl (pt b)) (.inl w) -
      sT (.inl c) (.inl (pt c)) (.inl w) ∈ Y := by
  have := pres_xR hd hY h2 hwb _ h₁
  have a1 : (Sum.inl b : OL m k) ≠ .inl (pt w) := nL (Ne.symm hwb)
  have a2 : (Sum.inl (pt w) : OL m k) ≠ .inl b := nL hwb
  have a3 : (Sum.inl w : OL m k) ≠ .inl b := nL hwb
  have a4 : (Sum.inl w : OL m k) ≠ .inl (pt w) := by simp [ne_pt]
  have a5 : (Sum.inl c : OL m k) ≠ .inl b := nL (Ne.symm hbc)
  have a6 : (Sum.inl c : OL m k) ≠ .inl (pt w) := nL (Ne.symm hwc)
  have a7 : (Sum.inl (pt c) : OL m k) ≠ .inl b := nL (Ne.symm hbc)
  have a8 : (Sum.inl (pt c) : OL m k) ≠ .inl (pt w) := nL (Ne.symm hwc)
  rw [Matrix.mulVec_sub, sT, sT, kr_symT, kr_symT] at this
  simp only [xR_ev] at this
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, ite_true, ite_false, sub_zero, zero_sub,
    add_zero, ← sub_eq_add_neg] at this
  have e : symT ((ev (.inl b) : OL m k → K) + ev (.inl w)) (ev (.inl (pt w)) - ev (.inl (pt b)))
      (ev (.inl w)) - symT (ev (.inl c)) (ev (.inl (pt c))) (ev (.inl b) + ev (.inl w)) =
      (sT (.inl b) (.inl (pt w)) (.inl w) - sT (.inl c) (.inl (pt c)) (.inl b)) -
        sT (.inl w) (.inl w) (.inl (pt b)) +
        (sT (.inl w) (.inl (pt w)) (.inl w) - sT (.inl b) (.inl (pt b)) (.inl w) -
          sT (.inl c) (.inl (pt c)) (.inl w)) := by
    simp only [sT, symT, t3_add_left, t3_sub_left, t3_add_mid, t3_sub_mid, t3_add_right,
      t3_sub_right]
    abel
  rw [e] at this
  exact (Y.add_mem_iff_right (Y.sub_mem h₁ h₂)).1 this

end Moves

end GroupIso.W20Ax
