import GroupIso.ThreeTensor.Alg3.W22Ax.Std

/-!
# The alternating tensors are simple for `SU(σ, Hs ι)`

`alt_simple`: in the standard coordinates of `W22Ax/Std.lean` (letters `Fin n` with an involution
`ι` having at most one fixed point, `n ≥ 64`, `σ` a nontrivial involution of the field), a subspace
of the alternating tensors `Alt` (`GroupIso.W18Ax.Alt`, the image of `Λ³V → V^{⊗3}`) invariant
under `SU(σ, Hs ι)` is zero or all of `Alt`. This is the simple type `ω₃` of `cubic:ternary-pure-powers`
(`p = 3`) and `cubic:binary-pure-powers` (`p = 2`), for the special unitary groups over every finite field, in
particular over `F_4` and `F_9`, where the torus and the truncated exponentials do not separate
the weights. The proof uses root elements of `SU` only:

* three long root elements `1 + l E_{a, ι a}` carry a nonzero value at three hyperbolic letters of
  distinct classes to a multiple of a basic alternating tensor (`lower3`, `concA`);
* a short root element `1 + c E_{d, ι a} - σ(c) E_{a, ι d}` moves a value at `(a, ι a, y)` to
  three distinct classes, for a suitable `c` (`concB`), and a root element through the
  anisotropic letter `z` moves a value at `(x, y, z)` to hyperbolic letters (`conc_alt`);
* short root elements move the letters of a basic tensor (`gen_tri`), produce the basic tensors
  `(a, ι a, b)` from the relations `c X - σ(c) Z` (`gen_pair`) and, through `z`, those with the
  letter `z` (`gen_z`); the basic tensors span `Alt` (`alt_le_of_basic`).
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- `kr M M M - 1` on the cube. -/
noncomputable def dop (M : Matrix (Fin n) (Fin n) K) (f : I3 (Fin n) → K) : I3 (Fin n) → K :=
  kr M M M *ᵥ f - f

theorem dop_mem {σ : K ≃+* K} {ι : Fin n → Fin n} {Y : Submodule K (I3 (Fin n) → K)}
    (hY : SUInv σ ι Y) {M : Matrix (Fin n) (Fin n) K} (hM : UG σ ι M) {f : I3 (Fin n) → K}
    (hf : f ∈ Y) : dop M f ∈ Y :=
  Y.sub_mem (hY M hM f hf) hf

theorem voff_dop_self {M : Matrix (Fin n) (Fin n) K} {p : Fin n}
    (hrow : ∀ x, x ≠ p → RowId M x) (f : I3 (Fin n) → K) : VOff p (dop M f) :=
  fun κ h => voff2_nop (fun x hx _ => hrow x hx) f κ h h

theorem voff_dop_keep {M : Matrix (Fin n) (Fin n) K} {c : Fin n}
    (hcol : ∀ x, x ≠ c → M x c = 0) {f : I3 (Fin n) → K} (hf : VOff c f) : VOff c (dop M f) :=
  voff_sub (voff_kr hcol hf) hf

section Letters

variable {ι : Fin n → Fin n} (hι : Function.Involutive ι)
include hι

theorem ne_iota {a b : Fin n} (h : a ≠ ι b) : ι a ≠ b := fun e => h (by rw [← e, hι a])

theorem ne_iota' {a b : Fin n} (h : a ≠ ι b) : b ≠ ι a := fun e => h (by rw [e, hι a])

theorem iota_ne {a b : Fin n} (h : a ≠ b) : ι a ≠ ι b := fun e => h (hι.injective e)

theorem ne_iota_r {a b : Fin n} (h : ι a ≠ b) : a ≠ ι b := fun e => h (by rw [e, hι b])

theorem hyp_iota {a : Fin n} (h : ι a ≠ a) : ι (ι a) ≠ ι a := by rw [hι a]; exact Ne.symm h

end Letters

/-- Proves `x ≠ y`, `x ≠ ι y`, `ι x ≠ y` or `ι x ≠ ι y` from hypotheses of these forms. -/
syntax "w22neq" term : tactic

macro_rules
  | `(tactic| w22neq $h) => `(tactic| first
    | assumption
    | exact Ne.symm (by assumption)
    | exact ne_iota $h (by assumption)
    | exact ne_iota $h (Ne.symm (by assumption))
    | exact ne_iota_r $h (by assumption)
    | exact ne_iota_r $h (Ne.symm (by assumption))
    | exact Ne.symm (ne_iota $h (by assumption))
    | exact Ne.symm (ne_iota $h (Ne.symm (by assumption)))
    | exact Ne.symm (ne_iota_r $h (by assumption))
    | exact Ne.symm (ne_iota_r $h (Ne.symm (by assumption)))
    | exact iota_ne $h (by assumption)
    | exact iota_ne $h (Ne.symm (by assumption))
    | exact hyp_iota $h (by assumption))

/-- Three hyperbolic letters of pairwise distinct classes. -/
def Tri (ι : Fin n → Fin n) (a b c : Fin n) : Prop :=
  ι a ≠ a ∧ ι b ≠ b ∧ ι c ≠ c ∧ a ≠ b ∧ a ≠ ι b ∧ a ≠ c ∧ a ≠ ι c ∧ b ≠ c ∧ b ≠ ι c

section TriL

variable {ι : Fin n → Fin n} (hι : Function.Involutive ι)
include hι

theorem tri_iota {a b c : Fin n} (h : Tri ι a b c) : Tri ι (ι a) (ι b) (ι c) := by
  obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hyp_iota hι ha, hyp_iota hι hb, hyp_iota hι hc, iota_ne hι h1, ?_, iota_ne hι h3, ?_,
    iota_ne hι h5, ?_⟩ <;> rw [hι] <;> apply ne_iota hι <;> assumption

end TriL

section Lower

variable {σ : K ≃+* K} {ι : Fin n → Fin n} (hι : Function.Involutive ι)
  {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
include hι hY

/-- **Three long root elements** concentrate a value at three hyperbolic letters of distinct
classes. -/
theorem lower3 {l : K} (hl : σ l = -l) {a b c : Fin n} (ht : Tri ι a b c) {f : I3 (Fin n) → K}
    (hf : f ∈ Y) : ∃ g ∈ Y, VOff a g ∧ VOff b g ∧ VOff c g ∧
      g (a, b, c) = l ^ 3 * f (ι a, ι b, ι c) := by
  obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5, h6⟩ := ht
  set g1 := dop (xL ι l c) f
  set g2 := dop (xL ι l b) g1
  set g3 := dop (xL ι l a) g2
  have m1 : g1 ∈ Y := dop_mem hY (ug_xL hι hl hc) hf
  have m2 : g2 ∈ Y := dop_mem hY (ug_xL hι hl hb) m1
  have m3 : g3 ∈ Y := dop_mem hY (ug_xL hι hl ha) m2
  have v1 : VOff c g1 := voff_dop_self (fun x hx => rowId_xL hx) f
  have v2c : VOff c g2 := voff_dop_keep (col_xL (ne_iota' hι h6)) v1
  have v2b : VOff b g2 := voff_dop_self (fun x hx => rowId_xL hx) g1
  have e1 : g1 (ι a, ι b, c) = l * f (ι a, ι b, ι c) := by
    show (kr _ _ _ *ᵥ f - f) _ = _
    rw [Pi.sub_apply, kr_eval3 (rowId_xL (ne_iota hι h4)) (rowId_xL (ne_iota hι h6)), sum_xL_a]
    ring
  have e2 : g2 (ι a, b, c) = l * g1 (ι a, ι b, c) := by
    show (kr _ _ _ *ᵥ g1 - g1) _ = _
    rw [Pi.sub_apply, kr_eval2 (rowId_xL (ne_iota hι h2)) (rowId_xL (Ne.symm h5)), sum_xL_a]
    ring
  have e3 : g3 (a, b, c) = l * g2 (ι a, b, c) := by
    show (kr _ _ _ *ᵥ g2 - g2) _ = _
    rw [Pi.sub_apply, kr_eval1 (rowId_xL (Ne.symm h1)) (rowId_xL (Ne.symm h3)), sum_xL_a]
    ring
  refine ⟨g3, m3, voff_dop_self (fun x hx => rowId_xL hx) g2,
    voff_dop_keep (col_xL (ne_iota' hι h2)) v2b, voff_dop_keep (col_xL (ne_iota' hι h4)) v2c, ?_⟩
  rw [e3, e2, e1]
  ring

/-- **Step A**: a nonzero value at three hyperbolic letters of distinct classes gives a basic
alternating tensor. -/
theorem concA (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) (hYA : Y ≤ Alt)
    {f : I3 (Fin n) → K} (hf : f ∈ Y) {x y w : Fin n} (ht : Tri ι x y w) (hne : f (x, y, w) ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  obtain ⟨l, hl0, hl⟩ := exists_skew hσ1 hσ
  have ht' := tri_iota hι ht
  obtain ⟨g, hg, va, vb, vc, hv⟩ := lower3 hι hY hl ht' hf
  rw [hι, hι, hι] at hv
  obtain ⟨-, -, -, h1, -, h3, -, h5, -⟩ := id ht'
  have heq := alt_eq_of_support h1 h3 h5 (hYA hg) va vb vc
  refine ⟨ι x, ι y, ι w, ht', mem_of_smul_mem' (s := g (ι x, ι y, ι w)) ?_ (heq ▸ hg)⟩
  rw [hv]
  exact mul_ne_zero (pow_ne_zero 3 hl0) hne

end Lower

section Conc

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y) (hYA : Y ≤ Alt)
include hσ hσ1 hι hfix hn hY hYA

/-- **Step B**: a value at `(a, ι a, y)` is moved to three distinct classes. -/
theorem concB {f : I3 (Fin n) → K} (hf : f ∈ Y) {a y : Fin n} (ha : ι a ≠ a) (hy : ι y ≠ y)
    (hay : a ≠ y) (hay' : a ≠ ι y) (hne : f (a, ι a, y) ≠ 0)
    (h0 : ∀ p q r, Tri ι p q r → f (p, q, r) = 0) :
    ∃ g ∈ Y, ∃ p q r, Tri ι p q r ∧ g (p, q, r) ≠ 0 := by
  obtain ⟨d, hd, hdl, hidl⟩ := exists_fresh hι hfix [a, ι a, y, ι y] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdl hidl
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdl
  obtain ⟨he1, he2, he3, he4⟩ := hidl
  have hα : f (ι a, a, y) ≠ 0 := by
    have := (alt_vals (hYA hf) a (ι a) y).2.1
    rw [this]; exact neg_ne_zero.2 hne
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
  rw [kr_eval12 (rowId_xS (Ne.symm hd3) (by rw [hι a]; exact hay.symm))]
  have hj' : ∀ u, ∑ v, xS σ ι c d (ι a) a v * f (u, v, y) = f (u, a, y) - σ c * f (u, ι d, y) :=
    fun u => hj (fun v => f (u, v, y))
  simp only [hj']
  rw [sum_xS_i c hda, h0 _ _ _ t1, h0 _ _ _ t2]
  convert hc using 1
  ring

omit hσ hσ1 hι hfix hn hY hYA in
/-- A nonzero value of an alternating tensor is at three distinct letters. -/
theorem alt_dist {f : I3 (Fin n) → K} (hf : f ∈ Alt) {p q r : Fin n} (hne : f (p, q, r) ≠ 0) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  obtain ⟨-, -, h3⟩ := mem_Alt.1 hf
  refine ⟨fun e => hne ?_, fun e => hne ?_, fun e => hne ?_⟩
  · subst e; rw [(alt_vals hf r p p).2.2.1, h3]
  · subst e; rw [(alt_vals hf p p q).1, (alt_vals hf q p p).2.2.1, h3, neg_zero]
  · subst e; exact h3 p q

/-- **A nonzero value at three hyperbolic letters** gives a basic alternating tensor. -/
theorem concH {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q)
    (hr : ι r ≠ r) (hne : f (p, q, r) ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  by_cases hT : ∃ p q r, Tri ι p q r ∧ f (p, q, r) ≠ 0
  · obtain ⟨x, y, w, ht, hxyw⟩ := hT
    exact concA hι hY hσ hσ1 hYA hf ht hxyw
  push Not at hT
  have h0 : ∀ p q r, Tri ι p q r → f (p, q, r) = 0 := fun p q r h => hT p q r h
  have fin : (∃ g ∈ Y, ∃ p q r, Tri ι p q r ∧ g (p, q, r) ≠ 0) →
      ∃ a b c, Tri ι a b c ∧ altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
    rintro ⟨g, hg, x, y, w, ht, hxyw⟩
    exact concA hι hY hσ hσ1 hYA hg ht hxyw
  obtain ⟨hpq, hpr, hqr⟩ := alt_dist (hYA hf) hne
  obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals (hYA hf) p q r
  by_cases e1 : q = ι p
  · subst e1
    exact fin <| concB hσ hσ1 hι hfix hn hY hYA hf hp hr hpr (ne_iota' hι
      (fun e => hqr e.symm)) hne h0
  by_cases e2 : r = ι p
  · subst e2
    refine fin <| concB hσ hσ1 hι hfix hn hY hYA hf hp hq hpq (ne_iota' hι
      (fun e => hqr e)) ?_ h0
    rw [s1]; exact neg_ne_zero.2 hne
  by_cases e3 : r = ι q
  · subst e3
    refine fin <| concB hσ hσ1 hι hfix hn hY hYA hf hq hp (Ne.symm hpq) (ne_iota' hι
      (fun e => hpr e)) ?_ h0
    rw [s3]; exact hne
  exact absurd (h0 p q r ⟨hp, hq, hr, hpq, ne_iota' hι (Ne.symm e1 ∘ Eq.symm), hpr,
    ne_iota' hι (Ne.symm e2 ∘ Eq.symm), hqr, ne_iota' hι (Ne.symm e3 ∘ Eq.symm)⟩) hne

/-- **Concentration**: a nonzero vector of `Y` gives a basic alternating tensor. -/
theorem conc_alt {f : I3 (Fin n) → K} (hf : f ∈ Y) (hne : f ≠ 0) :
    ∃ a b c, Tri ι a b c ∧ altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y := by
  obtain ⟨⟨p, q, r⟩, hpqr⟩ : ∃ κ, f κ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  by_cases hH : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ f (p, q, r) ≠ 0
  · obtain ⟨x, y, w, hx, hy, hw, hxyw⟩ := hH
    exact concH hσ hσ1 hι hfix hn hY hYA hf hx hy hw hxyw
  push Not at hH
  have hA := hYA hf
  obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hA p q r
  obtain ⟨hpq, hpr, hqr⟩ := alt_dist hA hpqr
  -- a triple `(x, y, z)` with `z` anisotropic and a nonzero value
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ : ∃ x y z, ι x ≠ x ∧ ι y ≠ y ∧ ι z = z ∧ f (x, y, z) ≠ 0 := by
    by_cases hp : ι p = p
    · refine ⟨q, r, p, fun e => hpq (hfix p q hp e), fun e => hpr (hfix p r hp e), hp, ?_⟩
      rw [s3]; exact hpqr
    by_cases hq : ι q = q
    · refine ⟨r, p, q, fun e => hqr (hfix q r hq e), hp, hq, ?_⟩
      rw [s4]; exact hpqr
    by_cases hr : ι r = r
    · exact ⟨p, q, r, hp, hq, hr, hpqr⟩
    exact absurd (hH p q r hp hq hr) hpqr
  obtain ⟨hxy, hxz, hyz⟩ := alt_dist hA hxyz
  obtain ⟨k, hk, hkl, hikl⟩ := exists_fresh hι hfix [x, y, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hkl hikl
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hM : UG σ ι (xZ σ ι a₀ 1 k z) := ug_xZ hσ hι ha₀ hk hz
  refine concH hσ hσ1 hι hfix hn hY hYA (hY _ hM f hf) hx hy hk ?_
  rw [kr_eval3 (rowId_xZ (Ne.symm hkl.1) hxz) (rowId_xZ (Ne.symm hkl.2.1) hyz),
    sum_xZ_k a₀ 1 hkl.2.2, hH x y k hx hy hk, hH x y (ι k) hx hy (hyp_iota hι hk), map_one]
  simpa using hxyz

end Conc

section GenAlt

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem altT_mem_12 {Y : Submodule K (I3 L → K)} {u v w : L → K} (h : altT u v w ∈ Y) :
    altT v u w ∈ Y := by
  rw [altT_swap12]; exact Y.neg_mem h

omit [Fintype L] [DecidableEq L] in
theorem altT_mem_13 {Y : Submodule K (I3 L → K)} {u v w : L → K} (h : altT u v w ∈ Y) :
    altT w v u ∈ Y := by
  rw [altT_swap13]; exact Y.neg_mem h

omit [Fintype L] [DecidableEq L] in
theorem altT_mem_23 {Y : Submodule K (I3 L → K)} {u v w : L → K} (h : altT u v w ∈ Y) :
    altT u w v ∈ Y := by
  rw [altT_swap23]; exact Y.neg_mem h

end GenAlt

section Gen

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
include hσ hι hY

/-- **Moving a letter**: `1 + E_{ia} - E_{ι a, ι i}` replaces `a` by `i`. -/
theorem mv1 {a b c i : Fin n} (h : altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (ha : ι a ≠ a) (hai : a ≠ i) (hai' : a ≠ ι i) (hba : b ≠ a) (hca : c ≠ a) (hbi : b ≠ ι i)
    (hci : c ≠ ι i) : altT (ev i : Fin n → K) (ev b) (ev c) ∈ Y := by
  have hM := hY _ (ug_xS hσ hι (1 : K) hi ha hai) _ h
  rw [kr_altT, xS_ev, xS_ev, xS_ev] at hM
  simp only [hba, hca, hbi, hci, hai', ite_true, ite_false, sub_zero, add_zero, one_smul,
    altT_add1] at hM
  simpa using Y.sub_mem hM h

theorem mv2 {a b c i : Fin n} (h : altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (hb : ι b ≠ b) (hbi : b ≠ i) (hbi' : b ≠ ι i) (hab : a ≠ b) (hcb : c ≠ b) (hai : a ≠ ι i)
    (hci : c ≠ ι i) : altT (ev a : Fin n → K) (ev i) (ev c) ∈ Y :=
  altT_mem_12 (mv1 hσ hι hY (altT_mem_12 h) hi hb hbi hbi' hab hcb hai hci)

theorem mv3 {a b c i : Fin n} (h : altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) (hi : ι i ≠ i)
    (hc : ι c ≠ c) (hci : c ≠ i) (hci' : c ≠ ι i) (hbc : b ≠ c) (hac : a ≠ c) (hbi : b ≠ ι i)
    (hai : a ≠ ι i) : altT (ev a : Fin n → K) (ev b) (ev i) ∈ Y :=
  altT_mem_13 (mv1 hσ hι hY (altT_mem_13 h) hi hc hci hci' hbc hac hbi hai)

include hfix hn in
/-- **All basic tensors of three distinct classes** from one. -/
theorem gen_tri {a b c : Fin n} (habc : Tri ι a b c)
    (h : altT (ev a : Fin n → K) (ev b) (ev c) ∈ Y) {x y w : Fin n} (hxyw : Tri ι x y w) :
    altT (ev x : Fin n → K) (ev y) (ev w) ∈ Y := by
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
  have s1 := mv1 hσ hι hY h hd1 ha (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s2 := mv2 hσ hι hY s1 hd2 hb (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s3 := mv3 hσ hι hY s2 hd3 hc (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s4 := mv1 hσ hι hY s3 hx hd1 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  have s5 := mv2 hσ hι hY s4 hy hd2 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)
  exact mv3 hσ hι hY s5 hw hd3 (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι)
    (by w22neq hι) (by w22neq hι)

end Gen


section Gen2

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
  (hall : ∀ x y w, Tri ι x y w → altT (ev x : Fin n → K) (ev y) (ev w) ∈ Y)
include hσ hσ1 hι hfix hn hY hall

/-- **The basic tensors `(a, ι a, b)`**, from the relations `c X - σ(c) Z`. -/
theorem gen_pair {a b : Fin n} (ha : ι a ≠ a) (hb : ι b ≠ b) (hab : a ≠ b) (hab' : a ≠ ι b) :
    altT (ev a : Fin n → K) (ev (ι a)) (ev b) ∈ Y := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [a, b] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have t1 : Tri ι a d b := ⟨ha, hd, hb, by w22neq hι, by w22neq hι, hab, hab', by w22neq hι,
    by w22neq hι⟩
  have t2 : Tri ι (ι d) (ι a) b := ⟨hyp_iota hι hd, hyp_iota hι ha, hb, by w22neq hι,
    by rw [hι]; w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι⟩
  refine mem_of_forall_c hσ1 (B := altT (ev (ι d)) (ev d) (ev b)) fun c => ?_
  have hM := hY _ (ug_xS hσ hι c (hyp_iota hι ha) hd (by w22neq hι)) _ (hall a d b t1)
  rw [kr_altT, xS_ev, xS_ev, xS_ev] at hM
  have e1 : (a = d) = False := eq_false (by w22neq hι)
  have e2 : (a = ι (ι a)) = True := eq_true (hι a).symm
  have e3 : (d = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  have e4 : (b = d) = False := eq_false (by w22neq hι)
  have e5 : (b = ι (ι a)) = False := eq_false (by rw [hι]; w22neq hι)
  simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hM
  have := Y.add_mem (Y.sub_mem hM (hall a d b t1)) (Y.smul_mem (σ c * c) (hall _ _ b t2))
  convert this using 1
  simp only [altT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right]
  module

/-- **All basic tensors at three distinct hyperbolic letters.** -/
theorem gen_hyp {p q r : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q) (hr : ι r ≠ r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : altT (ev p : Fin n → K) (ev q) (ev r) ∈ Y := by
  by_cases e1 : q = ι p
  · subst e1
    exact gen_pair hσ hσ1 hι hfix hn hY hall hp hr hpr (by w22neq hι)
  by_cases e2 : r = ι p
  · subst e2
    exact altT_mem_23 (gen_pair hσ hσ1 hι hfix hn hY hall hp hq hpq (by w22neq hι))
  by_cases e3 : r = ι q
  · subst e3
    exact altT_mem_23 (altT_mem_13 (gen_pair hσ hσ1 hι hfix hn hY hall hq hp (Ne.symm hpq)
      (by w22neq hι)))
  exact hall p q r ⟨hp, hq, hr, hpq, by w22neq hι, hpr, by w22neq hι, hqr, by w22neq hι⟩

/-- **The basic tensors with the anisotropic letter**, through the root element `xZ`. -/
theorem gen_z {x y z : Fin n} (hx : ι x ≠ x) (hy : ι y ≠ y) (hz : ι z = z) (hxy : x ≠ y) :
    altT (ev x : Fin n → K) (ev y) (ev z) ∈ Y := by
  have hxz : x ≠ z := fun e => hx (by rw [e, hz])
  have hyz : y ≠ z := fun e => hy (by rw [e, hz])
  obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [x, y, z] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _, hkz⟩ := l1
  obtain ⟨_, _, _⟩ := i1
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have h1 := gen_hyp hσ hσ1 hι hfix hn hY hall hx hy hk hxy (by w22neq hι) (by w22neq hι)
  have h2 := gen_hyp hσ hσ1 hι hfix hn hY hall hx hy (hyp_iota hι hk) hxy (by w22neq hι)
    (by w22neq hι)
  have hM := hY _ (ug_xZ hσ hι ha₀ (hyp_iota hι hk) hz) _ h1
  rw [kr_altT, xZ_ev, xZ_ev, xZ_ev, hι k] at hM
  have e1 : (x = k) = False := eq_false (by w22neq hι)
  have e2 : (y = k) = False := eq_false (by w22neq hι)
  have e3 : (x = z) = False := eq_false hxz
  have e4 : (y = z) = False := eq_false hyz
  have e5 : (k = z) = False := eq_false hkz
  simp only [e1, e2, e3, e4, e5, ↓reduceIte] at hM
  have := Y.sub_mem (Y.sub_mem hM h1) (Y.smul_mem a₀ h2)
  convert this using 1
  simp only [altT, t3_add_left, t3_add_mid, t3_add_right, t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_smul_left, t3_smul_mid, t3_smul_right, t3_zero_left, t3_zero_mid, t3_zero_right, one_smul]
  module

/-- **All basic tensors at three distinct letters.** -/
theorem gen_all {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    altT (ev p : Fin n → K) (ev q) (ev r) ∈ Y := by
  by_cases hp : ι p = p
  · have hq : ι q ≠ q := fun e => hpq (hfix p q hp e)
    have hr : ι r ≠ r := fun e => hpr (hfix p r hp e)
    exact altT_mem_23 (altT_mem_13 (gen_z hσ hσ1 hι hfix hn hY hall hq hr hp hqr))
  by_cases hq : ι q = q
  · have hr : ι r ≠ r := fun e => hqr (hfix q r hq e)
    exact altT_mem_12 (altT_mem_13 (gen_z hσ hσ1 hι hfix hn hY hall hr hp hq (Ne.symm hpr)))
  by_cases hr : ι r = r
  · exact gen_z hσ hσ1 hι hfix hn hY hall hp hq hr hpq
  exact gen_hyp hσ hσ1 hι hfix hn hY hall hp hq hr hpq hpr hqr

end Gen2

/-- **The basic alternating tensors span `Alt`.** -/
theorem alt_le_of_basic {Y : Submodule K (I3 (Fin n) → K)}
    (hb : ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r → altT (ev p : Fin n → K) (ev q) (ev r) ∈ Y) :
    (Alt : Submodule K (I3 (Fin n) → K)) ≤ Y := by
  classical
  intro f hf
  set S : I3 (Fin n) → K := ∑ κ ∈ Finset.univ.filter (IncR (fun x : Fin n => x.val)),
    f κ • altT (ev κ.1 : Fin n → K) (ev κ.2.1) (ev κ.2.2)
  have hS : S ∈ Y := Y.sum_mem fun κ hκ => by
    obtain ⟨a, b, c⟩ := κ
    have h12 := (Finset.mem_filter.1 hκ).2
    simp only [IncR] at h12
    obtain ⟨h1, h2⟩ := h12
    exact Y.smul_mem _ (hb a b c (fun e => by subst e; omega)
      (fun e => by subst e; omega) (fun e => by subst e; omega))
  have hSA : S ∈ (Alt : Submodule K (I3 (Fin n) → K)) :=
    Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (altT_mem _ _ _)
  have hg : f - S = 0 := by
    refine alt_inc_zero (rk := fun x : Fin n => x.val) Fin.val_injective
      (Submodule.sub_mem _ hf hSA)
      fun κ hκ => ?_
    rw [Pi.sub_apply, sub_eq_zero]
    simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single κ]
    · obtain ⟨a, b, c⟩ := κ
      simp only [IncR] at hκ
      obtain ⟨h1, h2⟩ := hκ
      have hab : a ≠ b := fun e => by subst e; omega
      have hac : a ≠ c := fun e => by subst e; omega
      have hbc : b ≠ c := fun e => by subst e; omega
      simp [altT_ev_apply, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · rintro ⟨i, j, k⟩ hι hne
      obtain ⟨a, b, c⟩ := κ
      simp only [IncR] at hκ
      obtain ⟨h1, h2⟩ := hκ
      have g12 := (Finset.mem_filter.1 hι).2
      simp only [IncR] at g12
      obtain ⟨g1, g2⟩ := g12
      have c1 : ¬(a = i ∧ b = j ∧ c = k) := fun h => hne (by
        obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      have c2 : ¬(a = i ∧ b = k ∧ c = j) := fun h => by
        obtain ⟨rfl, rfl, rfl⟩ := h; omega
      have c3 : ¬(a = j ∧ b = i ∧ c = k) := fun h => by
        obtain ⟨rfl, rfl, rfl⟩ := h; omega
      have c4 : ¬(a = j ∧ b = k ∧ c = i) := fun h => by
        obtain ⟨rfl, rfl, rfl⟩ := h; omega
      have c5 : ¬(a = k ∧ b = i ∧ c = j) := fun h => by
        obtain ⟨rfl, rfl, rfl⟩ := h; omega
      have c6 : ¬(a = k ∧ b = j ∧ c = i) := fun h => by
        obtain ⟨rfl, rfl, rfl⟩ := h; omega
      rw [altT_ev_apply]
      simp [c1, c2, c3, c4, c5, c6]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hκ⟩) h
  rw [sub_eq_zero] at hg
  rw [hg]; exact hS

/-- **The alternating tensors are simple for `SU(σ, Hs ι)`** (the type `ω₃`, `cubic:ternary-pure-powers`, `cubic:binary-pure-powers`, for the special unitary groups over every finite field). -/
theorem alt_simple {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
    (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y) (hYA : Y ≤ Alt) :
    Y = ⊥ ∨ Y = Alt := by
  by_cases h : Y = ⊥
  · exact Or.inl h
  right
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a, b, c, ht, hb⟩ := conc_alt hσ hσ1 hι hfix hn hY hYA hf hne
  exact le_antisymm hYA (alt_le_of_basic fun p q r hpq hpr hqr =>
    gen_all hσ hσ1 hι hfix hn hY (fun x y w hxyw => gen_tri hσ hι hfix hn hY ht hb hxyw)
      hpq hpr hqr)

end GroupIso.W22Ax
