import GroupIso.ThreeTensor.Alg3.W22Ax.E1Conc
import GroupIso.ThreeTensor.Alg3.W16Ax.Lower

/-!
# The layer `GamP3` in characteristic three for `SU(σ, Hs ι)`: concentration

In characteristic three the layer `GamP3 = cyc(Tp3)` (`GroupIso.W16Ax.GamP3`, the invariant tensors
with zero diagonal, the type `ω₁ + ω₂` of `cubic:ternary-pure-powers`) consists of symmetric tensors with
zero diagonal and is spanned by the basic symmetric tensors `symT e_a e_b e_c` (`symv_eq_symT`).
`conc_gam`: a nonzero subspace `Y ≤ GamP3` invariant under `SU(σ, Hs ι)` contains a basic symmetric
tensor of three hyperbolic letters of distinct classes: three long root elements concentrate a
value at three distinct classes (`concA_gam`); values at other triples are moved there by short
root elements and root elements through the anisotropic letter. Helpers for the special unitary
groups over `F_9`. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

theorem gamP_facts (h3 : (3 : K) = 0) {f : Idx n → K} (hf : f ∈ (W16Ax.GamP3 : Submodule K _)) :
    f ∈ (Gam : Submodule K (I3 (Fin n) → K)) ∧ ∀ i, f (i, i, i) = 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := W16Ax.mem_Gam3.1 (W16Ax.gamP3_le_gam3 hf)
    exact mem_Gam.2 ⟨h1, h2⟩
  · obtain ⟨g, -, rfl⟩ := hf
    intro i
    simp only [W16Ax.cyc_apply]
    linear_combination g (i, i, i) * h3

theorem symv_eq_symT (u v w : Fin n → K) : W16Ax.symv u v w = symT u v w := by
  funext ⟨i, j, k⟩
  rw [W16Ax.symv_apply]
  simp only [symT, Pi.add_apply, t3_apply]
  ring

section Conc

variable (h3 : (3 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
  (hYG : Y ≤ (W16Ax.GamP3 : Submodule K (Idx n → K)))
include h3 hσ hσ1 hι hfix hn hY hYG

/-- The conclusion of the concentration: a basic symmetric tensor of three distinct classes. -/
def GoalS (ι : Fin n → Fin n) (Y : Submodule K (I3 (Fin n) → K)) : Prop :=
  ∃ a b c, Tri ι a b c ∧ symT (ev a : Fin n → K) (ev b) (ev c) ∈ Y

omit hfix hn in
/-- **Step A for `GamP3`.** -/
theorem concA_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) {x y w : Fin n} (ht : Tri ι x y w)
    (hne : f (x, y, w) ≠ 0) : GoalS ι Y := by
  obtain ⟨l, hl0, hl⟩ := exists_skew hσ1 hσ
  have ht' := tri_iota hι ht
  obtain ⟨g, hg, va, vb, vc, hv⟩ := lower3 hι hY hl ht' hf
  rw [hι, hι, hι] at hv
  obtain ⟨-, -, -, h1, -, h3', -, h5, -⟩ := id ht'
  have heq := sym_eq_of_support h1 h3' h5 (gamP_facts h3 (hYG hg)).1 va vb vc
  refine ⟨ι x, ι y, ι w, ht', mem_of_smul_mem' (s := g (ι x, ι y, ι w)) ?_ (heq ▸ hg)⟩
  rw [hv]
  exact mul_ne_zero (pow_ne_zero 3 hl0) hne

/-- **A value at `(p, p, q)`.** -/
theorem concW_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q)
    (hpq : p ≠ q) (hpq' : p ≠ ι q) (hne : f (p, p, q) ≠ 0) : GoalS ι Y := by
  by_cases hT : ∃ x y w, Tri ι x y w ∧ f (x, y, w) ≠ 0
  · obtain ⟨x, y, w, ht, h⟩ := hT
    exact concA_gam h3 hσ hσ1 hι hY hYG hf ht h
  push Not at hT
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have t1 : Tri ι d p q := ⟨hd, hp, hq, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι,
    hpq, hpq'⟩
  refine concA_gam h3 hσ hσ1 hι hY hYG (hY _ (ug_xS hσ hι (1 : K) hd hp (by w22neq hι)) f hf) t1 ?_
  rw [kr_eval1 (rowId_xS (by w22neq hι) (by w22neq hι)) (rowId_xS (by w22neq hι) (by w22neq hι)),
    sum_xS_i 1 (by w22neq hι), hT d p q t1]
  simpa using hne

/-- **A value at `(ι a, a, y)`.** -/
theorem concP_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) {a y : Fin n} (ha : ι a ≠ a) (hy : ι y ≠ y)
    (hay : a ≠ y) (hay' : a ≠ ι y) (hne : f (ι a, a, y) ≠ 0) : GoalS ι Y := by
  by_cases hT : ∃ x y w, Tri ι x y w ∧ f (x, y, w) ≠ 0
  · obtain ⟨x, y, w, ht, h⟩ := hT
    exact concA_gam h3 hσ hσ1 hι hY hYG hf ht h
  push Not at hT
  obtain ⟨d, hd, hdl, hidl⟩ := exists_fresh hι hfix [a, ι a, y, ι y] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hdl hidl
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdl
  obtain ⟨he1, he2, he3, he4⟩ := hidl
  obtain ⟨c, hc⟩ := exists_c_ne hσ1 (f (d, ι d, y)) hne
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
  refine concA_gam h3 hσ hσ1 hι hY hYG (hY _ hM f hf) t1 ?_
  rw [kr_eval12 (rowId_xS (Ne.symm hd3) (by rw [hι a]; exact hay.symm))]
  have hj' : ∀ u, ∑ v, xS σ ι c d (ι a) a v * f (u, v, y) = f (u, a, y) - σ c * f (u, ι d, y) :=
    fun u => hj (fun v => f (u, v, y))
  simp only [hj']
  rw [sum_xS_i c hda, hT _ _ _ t1, hT _ _ _ t2]
  convert hc using 1
  ring

/-- **A value at three distinct hyperbolic letters.** -/
theorem concD_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p)
    (hq : ι q ≠ q) (hr : ι r ≠ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hne : f (p, q, r) ≠ 0) : GoalS ι Y := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := gam_vals (gamP_facts h3 (hYG hf)).1 p q r
  by_cases e1 : q = ι p
  · subst e1
    refine concP_gam h3 hσ hσ1 hι hfix hn hY hYG hf (hyp_iota hι hp) hr (by w22neq hι)
      (by w22neq hι) ?_
    rwa [hι]
  by_cases e2 : r = ι p
  · subst e2
    refine concP_gam h3 hσ hσ1 hι hfix hn hY hYG hf hp hq hpq (by w22neq hι) ?_
    rwa [s4]
  by_cases e3 : r = ι q
  · subst e3
    refine concP_gam h3 hσ hσ1 hι hfix hn hY hYG hf hq hp (Ne.symm hpq) (by w22neq hι) ?_
    rwa [s5]
  exact concA_gam h3 hσ hσ1 hι hY hYG hf ⟨hp, hq, hr, hpq, by w22neq hι, hpr, by w22neq hι, hqr,
    by w22neq hι⟩ hne

/-- **A value at three hyperbolic letters.** -/
theorem concH_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p)
    (hq : ι q ≠ q) (hr : ι r ≠ r) (hne : f (p, q, r) ≠ 0) : GoalS ι Y := by
  obtain ⟨hG, hdiag⟩ := gamP_facts h3 (hYG hf)
  by_cases hD : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ f (p, q, r) ≠ 0
  · obtain ⟨a, b, c, ha, hb, hc, h1, h3', h5, h⟩ := hD
    exact concD_gam h3 hσ hσ1 hι hfix hn hY hYG hf ha hb hc h1 h3' h5 h
  push Not at hD
  by_cases hW : ∃ p q, ι p ≠ p ∧ ι q ≠ q ∧ p ≠ q ∧ p ≠ ι q ∧ f (p, p, q) ≠ 0
  · obtain ⟨a, b, ha, hb, h1, h1', h⟩ := hW
    exact concW_gam h3 hσ hσ1 hι hfix hn hY hYG hf ha hb h1 h1' h
  push Not at hW
  -- the value is at `(b, b, ι b)`
  obtain ⟨b, hb, hbne⟩ : ∃ b, ι b ≠ b ∧ f (b, b, ι b) ≠ 0 := by
    obtain ⟨h23, hrot⟩ := mem_Gam.1 hG
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr; exact absurd (hdiag p) hne
      by_cases e : r = ι p
      · subst e; exact ⟨p, hp, hne⟩
      exact absurd (hW p r hp hr hpr (by w22neq hι)) hne
    by_cases hpr : p = r
    · subst hpr
      by_cases e : q = ι p
      · subst e; exact ⟨p, hp, by rw [← h23 p p (ι p)]; exact hne⟩
      exact absurd (by rw [h23 p p q]; exact hW p q hp hq hpq (by w22neq hι)) hne
    by_cases hqr : q = r
    · subst hqr
      by_cases e : p = ι q
      · subst e; exact ⟨q, hq, by rw [← hrot q q (ι q)]; exact hne⟩
      exact absurd (by rw [hrot q q p]; exact hW q p hq hp (Ne.symm hpq) (by w22neq hι)) hne
    exact absurd (hD p q r hp hq hr hpq hpr hqr) hne
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [b] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l1 i1
  have hM := ug_xS hσ hι (1 : K) hd hb (by w22neq hι)
  refine concD_gam h3 hσ hσ1 hι hfix hn hY hYG (hY _ hM f hf) hd hb (hyp_iota hι hb)
    (by w22neq hι) (by w22neq hι) (by w22neq hι) (r := ι b) ?_
  rw [kr_eval13 (rowId_xS (by w22neq hι) (by w22neq hι)), sum_xS_i 1 (by w22neq hι)]
  rw [sum_xS_j 1 (by w22neq hι), sum_xS_j 1 (by w22neq hι),
    hD d b (ι b) hd hb (hyp_iota hι hb) (by w22neq hι) (by w22neq hι) (by w22neq hι),
    hD d b (ι d) hd hb (hyp_iota hι hd) (by w22neq hι) (by w22neq hι) (by w22neq hι),
    hW b (ι d) hb (hyp_iota hι hd) (by w22neq hι) (by rw [hι]; w22neq hι)]
  simpa using hbne

/-- **Concentration for `GamP3`.** -/
theorem conc_gam {f : I3 (Fin n) → K} (hf : f ∈ Y) (hne : f ≠ 0) : GoalS ι Y := by
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have toH : ∀ g ∈ Y, (∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ g (p, q, r) ≠ 0) → GoalS ι Y := by
    rintro g hg ⟨p, q, r, hp, hq, hr, h⟩
    exact concH_gam h3 hσ hσ1 hι hfix hn hY hYG hg hp hq hr h
  have stepZ : ∀ g ∈ Y, ∀ z q r, ι z = z → ι q ≠ q → ι r ≠ r → q ≠ r → g (z, q, r) ≠ 0 →
      GoalS ι Y := by
    intro g hg z q r hz hq hr hqr hv
    by_cases hH : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ g (p, q, r) ≠ 0
    · exact toH g hg hH
    push Not at hH
    have hqz : q ≠ z := fun e => hq (by rw [e, hz])
    have hrz : r ≠ z := fun e => hr (by rw [e, hz])
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [q, r, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, _, hkz⟩ := l1
    obtain ⟨_, _, _⟩ := i1
    refine toH _ (hY _ (ug_xZ hσ hι ha₀ hk hz) g hg) ⟨k, q, r, hk, hq, hr, ?_⟩
    rw [kr_eval1 (rowId_xZ (by w22neq hι) hqz) (rowId_xZ (by w22neq hι) hrz),
      sum_xZ_k a₀ 1 hkz, hH k q r hk hq hr, hH (ι k) q r (hyp_iota hι hk) hq hr, map_one]
    simpa using hv
  by_cases hH : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ f (p, q, r) ≠ 0
  · exact toH f hf hH
  push Not at hH
  obtain ⟨hG, hdiag⟩ := gamP_facts h3 (hYG hf)
  obtain ⟨h23, hrot⟩ := mem_Gam.1 hG
  obtain ⟨⟨p, q, r⟩, hpqr⟩ : ∃ κ, f κ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  -- a value at `(z, z, p)`
  have stepZZ : ∀ z p, ι z = z → ι p ≠ p → f (z, z, p) ≠ 0 → GoalS ι Y := by
    intro z p hz hp hv
    by_cases hD : ∃ q r, ι q ≠ q ∧ ι r ≠ r ∧ q ≠ r ∧ f (z, q, r) ≠ 0
    · obtain ⟨q, r, hq, hr, hqr, h⟩ := hD
      exact stepZ f hf z q r hz hq hr hqr h
    push Not at hD
    have hpz : p ≠ z := fun e => hp (by rw [e, hz])
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, hkz⟩ := l1
    obtain ⟨_, _⟩ := i1
    have hM := ug_xZ hσ hι ha₀ hk hz
    have hgGam := (gamP_facts h3 (hYG (hY _ hM f hf))).1
    refine stepZ _ (hY _ hM f hf) z k p hz hk hp (by w22neq hι) ?_
    rw [← (gam_vals hgGam z k p).2.1, kr_eval12 (rowId_xZ (by w22neq hι) hpz), sum_xZ_k a₀ 1 hkz,
      sum_xZ_z a₀ 1 hkz, sum_xZ_z a₀ 1 hkz, sum_xZ_z a₀ 1 hkz]
    have z1 : f (k, z, p) = 0 := by
      rw [(gam_vals hG z k p).2.1]; exact hD k p hk hp (by w22neq hι)
    have z2 : f (ι k, z, p) = 0 := by
      rw [(gam_vals hG z (ι k) p).2.1]; exact hD (ι k) p (hyp_iota hι hk) hp (by w22neq hι)
    have z3 : f (z, ι k, p) = 0 := hD (ι k) p (hyp_iota hι hk) hp (by w22neq hι)
    rw [z1, z2, z3, hH k (ι k) p hk (hyp_iota hι hk) hp,
      hH (ι k) (ι k) p (hyp_iota hι hk) (hyp_iota hι hk) hp, map_one]
    simpa using hv
  -- a value at `(p, p, z)`
  have stepPPZ : ∀ p z, ι p ≠ p → ι z = z → f (p, p, z) ≠ 0 → GoalS ι Y := by
    intro p z hp hz hv
    have hpz : p ≠ z := fun e => hp (by rw [e, hz])
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, hkz⟩ := l1
    obtain ⟨_, _⟩ := i1
    refine toH _ (hY _ (ug_xZ hσ hι ha₀ hk hz) f hf) ⟨p, p, k, hp, hp, hk, ?_⟩
    rw [kr_eval3 (rowId_xZ (by w22neq hι) hpz) (rowId_xZ (by w22neq hι) hpz),
      sum_xZ_k a₀ 1 hkz, hH p p k hp hp hk, hH p p (ι k) hp hp (hyp_iota hι hk), map_one]
    simpa using hv
  -- classify the value
  by_cases hp : ι p = p
  · by_cases hq : ι q = q
    · have := hfix p q hp hq; subst this
      by_cases hr : ι r = r
      · have := hfix p r hp hr; subst this; exact absurd (hdiag p) hpqr
      · exact stepZZ p r hp hr hpqr
    by_cases hr : ι r = r
    · have := hfix p r hp hr; subst this
      exact stepZZ p q hp hq (by rw [← h23 p p q]; exact hpqr)
    by_cases hqr : q = r
    · subst hqr
      exact stepPPZ q p hq hp (by rw [← hrot q q p]; exact hpqr)
    exact stepZ f hf p q r hp hq hr hqr hpqr
  by_cases hq : ι q = q
  · by_cases hr : ι r = r
    · have := hfix q r hq hr; subst this
      exact stepZZ q p hq hp (by rw [hrot q q p] at hpqr; exact hpqr)
    by_cases hpr : p = r
    · subst hpr
      exact stepPPZ p q hp hq (by rw [← h23 p p q]; exact hpqr)
    exact stepZ f hf q p r hq hp hr hpr (by rw [← (gam_vals hG q p r).2.1]; exact hpqr)
  by_cases hr : ι r = r
  · by_cases hpq : p = q
    · subst hpq; exact stepPPZ p r hp hr hpqr
    exact stepZ f hf r p q hr hp hq hpq (by rw [hrot p q r]; exact hpqr)
  exact absurd (hH p q r hp hq hr) hpqr

end Conc

end GroupIso.W22Ax
