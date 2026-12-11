import GroupIso.ThreeTensor.Alg3.W22Ax.AltS
import GroupIso.ThreeTensor.Alg3.W16Ax.Lower2
import GroupIso.ThreeTensor.Alg3.W18Ax.E1Conc

/-!
# The layer `E1` in characteristic two for `SU(σ, Hs ι)`: concentration

In characteristic two the layer `E1 = om(V^{⊗3})` of `e V^{⊗3}` (`GroupIso.W16Ax.E1`, the type
`ω₁ + ω₂` of `cubic:binary-pure-powers`) is `Zp = Tp ∩ ker cyc` (`e1_eq_zp`), spanned by the vectors
`om(e_a ⊗ e_b ⊗ e_c) = uT e_a e_b e_c` (`omT_eq_uT`). `conc_e1`: a nonzero subspace `Y ≤ Zp`
invariant under `SU(σ, Hs ι)` contains a vector `W(b; a) = uT e_b e_b e_a` with `a, b` hyperbolic of
distinct classes. Three long root elements carry a value at three distinct classes to a vector
supported on their arrangements (`zp_eq_ofSupp`), and a short root element replacing the third
letter by the second gives `W(b; a)` (`concA_e1`); values at the other triples are moved there by
short root elements and root elements through the anisotropic letter. Helpers for the special
unitary groups over `F_4`. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## `E1` as `Zp` -/

theorem e1_eq_zp (h2 : (2 : K) = 0) :
    (W16Ax.E1 : Submodule K (Idx n → K)) = (W18Ax.Zp : Submodule K (I3 (Fin n) → K)) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hE, hT⟩ := W16Ax.e1_le h2 hf
    refine ⟨W18Ax.mem_Tp.2 fun i j k => W16Ax.mem_Tp3.1 hT i j k,
      W18Ax.mem_ker_cyc.2 fun i j k => W16Ax.mem_ker_cyc.1 hE i j k⟩
  · intro f hf
    exact W16Ax.e2tp_le_e1 h2 (W16Ax.mem_ker_cyc.2 fun i j k => W18Ax.mem_ker_cyc.1 hf.2 i j k)
      (W16Ax.mem_Tp3.2 fun i j k => W18Ax.mem_Tp.1 hf.1 i j k)

theorem omT_eq_uT (h2 : (2 : K) = 0) (u v w : Fin n → K) : W16Ax.omT u v w = uT u v w := by
  funext ⟨i, j, k⟩
  simp only [W16Ax.omT, W16Ax.om_apply, W16Ax.tens_apply, uT, Pi.add_apply, t3_apply]
  linear_combination (u i * v j * w k + u i * v k * w j) * h2

/-! ## A vector of `Zp` supported on three letters -/

section Supp

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] in
theorem zp_eq_ofSupp (h2 : (2 : K) = 0) {c₁ c₂ c₃ : L} (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃)
    (h₂₃ : c₂ ≠ c₃) {g : I3 L → K} (hg : g ∈ (Zp : Submodule K _)) (v₁ : VOff c₁ g)
    (v₂ : VOff c₂ g) (v₃ : VOff c₃ g) :
    g = g (c₁, c₂, c₃) • uT (ev c₂ : L → K) (ev c₁) (ev c₃) +
      g (c₂, c₁, c₃) • uT (ev c₁ : L → K) (ev c₂) (ev c₃) := by
  have hp := mem_Tp.1 hg.1
  have hc := mem_ker_cyc.1 hg.2
  have e3 : g (c₃, c₁, c₂) = g (c₁, c₂, c₃) + g (c₂, c₁, c₃) := by
    have := hc c₁ c₂ c₃
    rw [hp c₂ c₁ c₃] at this
    linear_combination this - (g (c₁, c₂, c₃) + g (c₂, c₁, c₃)) * h2
  funext ι
  by_cases e₁ : HasX c₁ ι
  · by_cases e₂ : HasX c₂ ι
    · by_cases e₃ : HasX c₃ ι
      · rcases hasX3 h₁₂ h₁₃ h₂₃ e₁ e₂ e₃ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [uT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃,
            hp, e3]
      · obtain ⟨i, j, k⟩ := ι
        simp only [HasX, not_or] at e₃
        rw [v₃ _ (by simp only [HasX, not_or]; exact e₃)]
        simp [uT, t3_ev_apply, e₃.1, e₃.2.1, e₃.2.2]
    · obtain ⟨i, j, k⟩ := ι
      simp only [HasX, not_or] at e₂
      rw [v₂ _ (by simp only [HasX, not_or]; exact e₂)]
      simp [uT, t3_ev_apply, e₂.1, e₂.2.1, e₂.2.2]
  · obtain ⟨i, j, k⟩ := ι
    simp only [HasX, not_or] at e₁
    rw [v₁ _ (by simp only [HasX, not_or]; exact e₁)]
    simp [uT, t3_ev_apply, e₁.1, e₁.2.1, e₁.2.2]

omit [Fintype L] [DecidableEq L] in
theorem zp_rep (h2 : (2 : K) = 0) {g : I3 L → K} (hg : g ∈ (Zp : Submodule K _)) (i j : L) :
    g (i, j, j) = 0 := by
  have hp := mem_Tp.1 hg.1
  have hc := mem_ker_cyc.1 hg.2 i j j
  rw [hp j i j] at hc
  linear_combination hc - g (j, i, j) * h2

end Supp

theorem kr_eval13 {L : Type*} [Fintype L] [DecidableEq L] {M : Matrix L L K} {j : L}
    (hj : RowId M j) (f : I3 L → K) (i k : L) :
    (kr M M M *ᵥ f) (i, j, k) = ∑ u, M i u * ∑ t, M k t * f (u, j, t) := by
  rw [kr_nested]
  simp only [sum_rowId hj]

/-! ## Concentration -/

section Conc

variable (h2 : (2 : K) = 0) {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUInv σ ι Y)
  (hYZ : Y ≤ (Zp : Submodule K (I3 (Fin n) → K)))
include h2 hσ hσ1 hι hfix hn hY hYZ

/-- The conclusion of the concentration: a vector `W(b; a)`. -/
def GoalW (ι : Fin n → Fin n) (Y : Submodule K (I3 (Fin n) → K)) : Prop :=
  ∃ b a, ι b ≠ b ∧ ι a ≠ a ∧ b ≠ a ∧ b ≠ ι a ∧ uT (ev b : Fin n → K) (ev b) (ev a) ∈ Y

omit hfix hn in
/-- **Step A for `E1`.** -/
theorem concA_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) {x y w : Fin n} (ht : Tri ι x y w)
    (hne : f (x, y, w) ≠ 0) : GoalW ι Y := by
  obtain ⟨l, hl0, hl⟩ := exists_skew hσ1 hσ
  have ht' := tri_iota hι ht
  obtain ⟨g, hg, va, vb, vc, hv⟩ := lower3 hι hY hl ht' hf
  rw [hι, hι, hι] at hv
  obtain ⟨ha, hb, hc, h1, h1', h3, h3', h5, h5'⟩ := id ht'
  have heq := zp_eq_ofSupp h2 h1 h3 h5 (hYZ hg) va vb vc
  have hM := ug_xS hσ hι (1 : K) hb hc (Ne.symm h5)
  have hx := Y.sub_mem (hY _ hM g hg) hg
  rw [heq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, kr_uT, kr_uT, xS_ev, xS_ev,
    xS_ev] at hx
  have e1 : (ι x = ι w) = False := eq_false h3
  have e2 : (ι x = ι (ι y)) = False := eq_false h1'
  have e3 : (ι y = ι w) = False := eq_false h5
  have e4 : (ι y = ι (ι y)) = False := eq_false (by rw [hι]; exact ht.2.1)
  have e5 : (ι w = ι (ι y)) = False := eq_false (Ne.symm h5' |> fun h => by
    rw [hι]; exact fun e => h5' (by rw [← e, hι]))
  simp only [e1, e2, e3, e4, e5, ↓reduceIte, sub_zero, add_zero, one_smul, uT_add3,
    uT_rep h2, smul_add] at hx
  refine ⟨ι y, ι x, hb, ha, Ne.symm h1, by w22neq hι, ?_⟩
  refine mem_of_smul_mem' (s := g (ι x, ι y, ι w)) ?_ ?_
  · rw [hv]; exact mul_ne_zero (pow_ne_zero 3 hl0) hne
  · convert hx using 1
    rw [uT_swap23]
    abel

/-- **A value at `(p, q, p)`** is moved to three distinct classes. -/
theorem concW_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q : Fin n} (hp : ι p ≠ p) (hq : ι q ≠ q)
    (hpq : p ≠ q) (hpq' : p ≠ ι q) (hne : f (p, q, p) ≠ 0) : GoalW ι Y := by
  by_cases hT : ∃ x y w, Tri ι x y w ∧ f (x, y, w) ≠ 0
  · obtain ⟨x, y, w, ht, h⟩ := hT
    exact concA_e1 h2 hσ hσ1 hι hY hYZ hf ht h
  push Not at hT
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
  obtain ⟨_, _⟩ := l1
  obtain ⟨_, _⟩ := i1
  have t1 : Tri ι d q p := ⟨hd, hq, hp, by w22neq hι, by w22neq hι, by w22neq hι, by w22neq hι,
    Ne.symm hpq, by w22neq hι⟩
  refine concA_e1 h2 hσ hσ1 hι hY hYZ (hY _ (ug_xS hσ hι (1 : K) hd hp (by w22neq hι)) f hf) t1 ?_
  rw [kr_eval1 (rowId_xS (by w22neq hι) (by w22neq hι)) (rowId_xS (by w22neq hι) (by w22neq hι)),
    sum_xS_i 1 (by w22neq hι), hT d q p t1]
  simpa using hne

/-- **A value at `(ι a, a, y)`** is moved to three distinct classes. -/
theorem concP_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) {a y : Fin n} (ha : ι a ≠ a) (hy : ι y ≠ y)
    (hay : a ≠ y) (hay' : a ≠ ι y) (hne : f (ι a, a, y) ≠ 0) : GoalW ι Y := by
  by_cases hT : ∃ x y w, Tri ι x y w ∧ f (x, y, w) ≠ 0
  · obtain ⟨x, y, w, ht, h⟩ := hT
    exact concA_e1 h2 hσ hσ1 hι hY hYZ hf ht h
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
  refine concA_e1 h2 hσ hσ1 hι hY hYZ (hY _ hM f hf) t1 ?_
  rw [kr_eval12 (rowId_xS (Ne.symm hd3) (by rw [hι a]; exact hay.symm))]
  have hj' : ∀ u, ∑ v, xS σ ι c d (ι a) a v * f (u, v, y) = f (u, a, y) - σ c * f (u, ι d, y) :=
    fun u => hj (fun v => f (u, v, y))
  simp only [hj']
  rw [sum_xS_i c hda, hT _ _ _ t1, hT _ _ _ t2]
  convert hc using 1
  ring

/-- **A value at three distinct hyperbolic letters.** -/
theorem concD_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p)
    (hq : ι q ≠ q) (hr : ι r ≠ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hne : f (p, q, r) ≠ 0) : GoalW ι Y := by
  have hT := mem_Tp.1 (hYZ hf).1
  have hC := mem_ker_cyc.1 (hYZ hf).2
  by_cases e1 : q = ι p
  · subst e1
    refine concP_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf (hyp_iota hι hp) hr (by w22neq hι)
      (by w22neq hι) ?_
    rwa [hι]
  by_cases e2 : r = ι p
  · subst e2
    refine concP_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf (hyp_iota hι hp) hq (by w22neq hι)
      (by w22neq hι) ?_
    rwa [hι, hT]
  by_cases e3 : r = ι q
  · subst e3
    have hc := hC p q (ι q)
    rw [hT (ι q) q p] at hc
    by_cases h1 : f (ι q, q, p) = 0
    · refine concP_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf (hyp_iota hι hq) hp (by w22neq hι)
        (by w22neq hι) ?_
      rw [hι]
      intro h0
      apply hne
      linear_combination hc - h1 - h0
    · exact concP_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf hq hp (Ne.symm hpq) (by w22neq hι) h1
  exact concA_e1 h2 hσ hσ1 hι hY hYZ hf ⟨hp, hq, hr, hpq, by w22neq hι, hpr, by w22neq hι, hqr,
    by w22neq hι⟩ hne

/-- **A value at three hyperbolic letters.** -/
theorem concH_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) {p q r : Fin n} (hp : ι p ≠ p)
    (hq : ι q ≠ q) (hr : ι r ≠ r) (hne : f (p, q, r) ≠ 0) : GoalW ι Y := by
  have hT := mem_Tp.1 (hYZ hf).1
  have hrep := zp_rep h2 (hYZ hf)
  by_cases hD : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ f (p, q, r) ≠ 0
  · obtain ⟨a, b, c, ha, hb, hc, h1, h3, h5, h⟩ := hD
    exact concD_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf ha hb hc h1 h3 h5 h
  push Not at hD
  by_cases hW : ∃ p q, ι p ≠ p ∧ ι q ≠ q ∧ p ≠ q ∧ p ≠ ι q ∧ f (p, q, p) ≠ 0
  · obtain ⟨a, b, ha, hb, h1, h1', h⟩ := hW
    exact concW_e1 h2 hσ hσ1 hι hfix hn hY hYZ hf ha hb h1 h1' h
  push Not at hW
  -- the value is at `(b, ι b, b)`
  obtain ⟨b, hb, hbne⟩ : ∃ b, ι b ≠ b ∧ f (b, ι b, b) ≠ 0 := by
    by_cases hqr : q = r
    · subst hqr; exact absurd (hrep p q) hne
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : r = ι p
      · subst hpr; refine ⟨p, hp, ?_⟩; rwa [hT]
      exact absurd (by rw [hT]; exact hW p r hp hr hqr (by w22neq hι)) hne
    by_cases hpr : p = r
    · subst hpr
      by_cases hq' : q = ι p
      · subst hq'; exact ⟨p, hp, hne⟩
      exact absurd (hW p q hp hq hpq (by w22neq hι)) hne
    exact absurd (hD p q r hp hq hr hpq hpr hqr) hne
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [b] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l1 i1
  have hM := ug_xS hσ hι (1 : K) hd hb (by w22neq hι)
  refine concD_e1 h2 hσ hσ1 hι hfix hn hY hYZ (hY _ hM f hf) hd (hyp_iota hι hb) hb
    (by w22neq hι) (by w22neq hι) (by w22neq hι) (r := b) ?_
  rw [kr_eval12 (rowId_xS (by w22neq hι) (by w22neq hι)), sum_xS_i 1 (by w22neq hι)]
  rw [sum_xS_j 1 (by w22neq hι), sum_xS_j 1 (by w22neq hι),
    hD d (ι b) b hd (hyp_iota hι hb) hb (by w22neq hι) (by w22neq hι) (by w22neq hι),
    hD d (ι d) b hd (hyp_iota hι hd) hb (by w22neq hι) (by w22neq hι) (by w22neq hι),
    hW b (ι d) hb (hyp_iota hι hd) (by w22neq hι) (by rw [hι]; w22neq hι)]
  simpa using hbne

/-- **Concentration for `E1`**: a nonzero vector of `Y` gives a vector `W(b; a)`. -/
theorem conc_e1 {f : I3 (Fin n) → K} (hf : f ∈ Y) (hne : f ≠ 0) : GoalW ι Y := by
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  rw [map_one, mul_one] at ha₀
  have toH : ∀ g ∈ Y, (∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ g (p, q, r) ≠ 0) → GoalW ι Y := by
    rintro g hg ⟨p, q, r, hp, hq, hr, h⟩
    exact concH_e1 h2 hσ hσ1 hι hfix hn hY hYZ hg hp hq hr h
  -- a value at three distinct letters, one of them anisotropic
  have stepZ : ∀ g ∈ Y, ∀ z q r, ι z = z → ι q ≠ q → ι r ≠ r → q ≠ r →
      (g (z, q, r) ≠ 0 ∨ g (q, z, r) ≠ 0) → GoalW ι Y := by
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
    have hM := ug_xZ hσ hι (by rw [map_one, mul_one]; exact ha₀ : a₀ + σ a₀ + σ 1 * 1 = 0) hk hz
    have hg' := hY _ hM g hg
    rcases hv with hv | hv
    · refine toH _ hg' ⟨k, q, r, hk, hq, hr, ?_⟩
      rw [kr_eval1 (rowId_xZ (by w22neq hι) hqz) (rowId_xZ (by w22neq hι) hrz),
        sum_xZ_k a₀ 1 hkz, hH k q r hk hq hr, hH (ι k) q r (hyp_iota hι hk) hq hr, map_one]
      simpa using hv
    · refine toH _ hg' ⟨q, k, r, hq, hk, hr, ?_⟩
      rw [kr_eval2 (rowId_xZ (by w22neq hι) hqz) (rowId_xZ (by w22neq hι) hrz),
        sum_xZ_k a₀ 1 hkz, hH q k r hq hk hr, hH q (ι k) r hq (hyp_iota hι hk) hr, map_one]
      simpa using hv
  by_cases hH : ∃ p q r, ι p ≠ p ∧ ι q ≠ q ∧ ι r ≠ r ∧ f (p, q, r) ≠ 0
  · exact toH f hf hH
  push Not at hH
  have hT := mem_Tp.1 (hYZ hf).1
  have hrep := zp_rep h2 (hYZ hf)
  obtain ⟨⟨p, q, r⟩, hpqr⟩ : ∃ κ, f κ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  -- the letter `z`
  have hzz : ∀ z, ι z = z → f (z, z, z) = 0 := fun z _ => hrep z z
  -- a value at `(z, z, p)`
  have stepZZ : ∀ z p, ι z = z → ι p ≠ p → f (z, p, z) ≠ 0 → GoalW ι Y := by
    intro z p hz hp hv
    by_cases hD : ∃ q r, ι q ≠ q ∧ ι r ≠ r ∧ q ≠ r ∧ (f (z, q, r) ≠ 0 ∨ f (q, z, r) ≠ 0)
    · obtain ⟨q, r, hq, hr, hqr, h⟩ := hD
      exact stepZ f hf z q r hz hq hr hqr h
    push Not at hD
    have hpz : p ≠ z := fun e => hp (by rw [e, hz])
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, z] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, hkz⟩ := l1
    obtain ⟨_, _⟩ := i1
    have hM := ug_xZ hσ hι (by rw [map_one, mul_one]; exact ha₀ : a₀ + σ a₀ + σ 1 * 1 = 0) hk hz
    refine stepZ _ (hY _ hM f hf) z k p hz hk hp (by w22neq hι) (Or.inr ?_)
    rw [(mem_Tp.1 (hYZ (hY _ hM f hf)).1) k p z, kr_eval13 (rowId_xZ (by w22neq hι) hpz),
        sum_xZ_k a₀ 1 hkz]
    rw [sum_xZ_z a₀ 1 hkz, sum_xZ_z a₀ 1 hkz, sum_xZ_z a₀ 1 hkz]
    rw [hH k p (ι k) hk hp (hyp_iota hι hk), hH (ι k) p (ι k) (hyp_iota hι hk) hp
      (hyp_iota hι hk), hT, (hD k p hk hp (by w22neq hι)).2, hT, (hD (ι k) p (hyp_iota hι hk) hp
      (by w22neq hι)).2, (hD p (ι k) hp (hyp_iota hι hk) (by w22neq hι)).1, map_one]
    simpa using hv
  by_cases hp : ι p = p
  · by_cases hq : ι q = q
    · have hpq := hfix p q hp hq
      subst hpq
      by_cases hr : ι r = r
      · have := hfix p r hp hr; subst this; exact absurd (hzz p hp) hpqr
      · exact stepZZ p r hp hr (by rwa [hT p r p] at hpqr)
    by_cases hr : ι r = r
    · have := hfix p r hp hr; subst this
      exact stepZZ p q hp hq hpqr
    by_cases hqr : q = r
    · subst hqr; exact absurd (hrep p q) hpqr
    exact stepZ f hf p q r hp hq hr hqr (Or.inl hpqr)
  by_cases hq : ι q = q
  · by_cases hr : ι r = r
    · have := hfix q r hq hr; subst this; exact absurd (hrep p q) hpqr
    by_cases hpr : p = r
    · -- a value at `(p, z, p)`
      subst hpr
      obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, q] (by simp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
      obtain ⟨_, hkz⟩ := l1
      obtain ⟨_, _⟩ := i1
      have hM := ug_xZ hσ hι (by rw [map_one, mul_one]; exact ha₀ : a₀ + σ a₀ + σ 1 * 1 = 0)
        hk hq
      refine toH _ (hY _ hM f hf) ⟨p, k, p, hp, hk, hp, ?_⟩
      rw [kr_eval2 (rowId_xZ (by w22neq hι) (fun e => hp (by rw [e, hq])))
        (rowId_xZ (by w22neq hι) (fun e => hp (by rw [e, hq]))), sum_xZ_k a₀ 1 hkz,
        hH p k p hp hk hp, hH p (ι k) p hp (hyp_iota hι hk) hp, map_one]
      simpa using hpqr
    exact stepZ f hf q p r hq hp hr hpr (Or.inr hpqr)
  by_cases hr : ι r = r
  · by_cases hpq : p = q
    · subst hpq
      obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [p, r] (by simp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
      obtain ⟨_, hkz⟩ := l1
      obtain ⟨_, _⟩ := i1
      have hM := ug_xZ hσ hι (by rw [map_one, mul_one]; exact ha₀ : a₀ + σ a₀ + σ 1 * 1 = 0)
        hk hr
      refine toH _ (hY _ hM f hf) ⟨p, k, p, hp, hk, hp, ?_⟩
      rw [kr_eval2 (rowId_xZ (by w22neq hι) (fun e => hp (by rw [e, hr])))
        (rowId_xZ (by w22neq hι) (fun e => hp (by rw [e, hr]))), sum_xZ_k a₀ 1 hkz,
        hH p k p hp hk hp, hH p (ι k) p hp (hyp_iota hι hk) hp, map_one]
      rw [hT] at hpqr
      simpa using hpqr
    refine stepZ f hf r p q hr hp hq hpq (Or.inr ?_)
    rwa [hT]
  exact absurd (hH p q r hp hq hr) hpqr

end Conc


end GroupIso.W22Ax
