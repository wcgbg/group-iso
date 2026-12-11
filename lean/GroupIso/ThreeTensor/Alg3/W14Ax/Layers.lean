import GroupIso.ThreeTensor.Alg3.W14Ax.Summand

/-!
# The four position summands of the symplectic cube satisfy the simplicity criterion

For `p > 3` and `m ≥ 4` (`Sp_{2m}`), each of the position summands of `cubic:detection`
(symmetric `Es`, alternating `Ea`, and the two copies `E1`, `E2` of the standard-isotypic
summand) with its contraction and insertion satisfies the hypotheses of `Layer.simple`
(`layer_sym`, `layer_alt`, `layer_E1`, `layer_E2`): the generators are moved between letters by
signed permutation matrices and lowered by root vectors from the weights `3ε_a`, `2ε_a + ε_b`,
`ε_a + ε_b + ε_c` of `(***)`. Hence the contraction kernels are simple modulo their insertion
parts ("the top simple in the symmetric summand ...; the alternating summand has only type
`ω₃` outside the quadratic list"; the two copies of `L(ω₁ + ω₂)` in the standard summand).
All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Vectors of weight `2ε_a + ε_b`, alternating tensors, lowering -/

theorem decomp_T2 {a b : Lt m} (hab : a.1 ≠ b.1) {w : I3 (Lt m) → K}
    (hw : Supp (fun i => 2 * wz a i + wz b i) w) :
    w = w (a, a, b) • bv (a, a, b) + w (a, b, a) • bv (a, b, a) + w (b, a, a) • bv (b, a, a) := by
  have nab : a ≠ b := ne_of_fst_ne hab
  funext ι
  by_cases h : wt ι = fun i => 2 * wz a i + wz b i
  · rcases eq_of_wt_T2 hab h with rfl | rfl | rfl <;> simp [nab, Ne.symm nab]
  · have e1 : ι ≠ (a, a, b) := fun e => h (by rw [e, wt_T2a])
    have e2 : ι ≠ (a, b, a) := fun e => h (by rw [e, wt_T2b])
    have e3 : ι ≠ (b, a, a) := fun e => h (by rw [e, wt_T2c])
    rw [hw ι h]; simp [e1, e2, e3]

theorem P12_alt (a b c : Lt m) : P12 (alt a b c : I3 (Lt m) → K) = -alt a b c := by
  simp only [alt, map_sub, map_add, P12_bv]; abel
theorem P13_alt (a b c : Lt m) : P13 (alt a b c : I3 (Lt m) → K) = -alt a b c := by
  simp only [alt, map_sub, map_add, P13_bv]; abel
theorem P23_alt (a b c : Lt m) : P23 (alt a b c : I3 (Lt m) → K) = -alt a b c := by
  simp only [alt, map_sub, map_add, P23_bv]; abel
theorem C1_alt (a b c : Lt m) : C1 (alt a b c : I3 (Lt m) → K) = alt a b c := by
  simp only [alt, map_sub, map_add, C1_bv]; abel
theorem C2_alt (a b c : Lt m) : C2 (alt a b c : I3 (Lt m) → K) = alt a b c := by
  simp only [alt, map_sub, map_add, C2_bv]; abel

theorem alt_ne_zero {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    (alt a b c : I3 (Lt m) → K) ≠ 0 := by
  have nab : a ≠ b := ne_of_fst_ne hab
  have nac : a ≠ c := ne_of_fst_ne hac
  have nbc : b ≠ c := ne_of_fst_ne hbc
  intro h
  have := congrFun h (a, b, c)
  simp [alt, nab, nac, nbc, Ne.symm nab, Ne.symm nac, Ne.symm nbc] at this

theorem Ea_bv (a b c : Lt m) : Ea (bv (a, b, c) : I3 (Lt m) → K) = (6 : K)⁻¹ • alt a b c := by
  simp only [Ea, alt, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_bv, P13_bv, P23_bv, C1_bv, C2_bv]
  congr 1; abel

theorem low_ccc {c d : Lt m} (hdc : d.1 ≠ c.1) :
    dv (rv d c) *ᵥ (bv (c, c, c) : I3 (Lt m) → K) = bv (d, c, c) + bv (c, d, c) + bv (c, c, d) := by
  rw [dv_bv, rv_ev_b hdc, bv_eq_t3, bv_eq_t3, bv_eq_t3]

theorem low_ccd {c d e : Lt m} (hec : e.1 ≠ c.1) (hcd : c.1 ≠ d.1) (hed : e.1 ≠ d.1) :
    dv (rv e c) *ᵥ (bv (c, c, d) : I3 (Lt m) → K) = bv (e, c, d) + bv (c, e, d) := by
  rw [dv_bv, rv_ev_b hec, rv_ev_other (ne_of_fst_ne (Ne.symm hcd)) (ne_pt_of_fst_ne (Ne.symm hed)),
    bv_eq_t3, bv_eq_t3]
  simp

theorem low_cdc {c d e : Lt m} (hec : e.1 ≠ c.1) (hcd : c.1 ≠ d.1) (hed : e.1 ≠ d.1) :
    dv (rv e c) *ᵥ (bv (c, d, c) : I3 (Lt m) → K) = bv (e, d, c) + bv (c, d, e) := by
  rw [dv_bv, rv_ev_b hec, rv_ev_other (ne_of_fst_ne (Ne.symm hcd)) (ne_pt_of_fst_ne (Ne.symm hed)),
    bv_eq_t3, bv_eq_t3]
  simp

/-- All triples without partners from the five patterns. -/
theorem genAll_of {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)} {Y : Submodule K (I3 (Lt m) → K)}
    (h1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → E (bv (x, y, z)) ∈ Y)
    (h2 : ∀ x z : Lt m, x.1 ≠ z.1 → E (bv (x, x, z)) ∈ Y)
    (h3 : ∀ x y : Lt m, x.1 ≠ y.1 → E (bv (x, y, x)) ∈ Y)
    (h4 : ∀ x y : Lt m, y.1 ≠ x.1 → E (bv (x, y, y)) ∈ Y)
    (h5 : ∀ x : Lt m, E (bv (x, x, x)) ∈ Y) : GenAll E Y := by
  rintro ⟨x, y, z⟩ hn
  rcases noPair_cases hn with ⟨e1, e2, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only at e1 e2
  · exact h1 x y z e1 e2 e3
  · subst e1; exact h2 y z e2
  · subst e1; exact h3 z y e2
  · subst e1; exact h4 x z e2
  · subst e1; subst e2; exact h5 _

section Layers

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-! ## The symmetric summand -/

theorem gen_sym (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a : Lt m} (h : Es (bv (a, a, a)) ∈ Y) :
    GenAll (Es (K := K) (m := m)) Y := by
  have hU := comap_inv (E := Es) Es_kr hY
  have hP := fun {b c : Lt m} (hbc : b.1 ≠ c.1) => comap_pres (E := Es) Es_dv hY h12 hbc
  have hccc : ∀ c : Lt m, Es (bv (c, c, c)) ∈ Y := fun c => move_aaa hm hU h
  have hccd : ∀ c d : Lt m, c.1 ≠ d.1 → Es (bv (c, c, d)) ∈ Y := by
    intro c d hcd
    have := hP (Ne.symm hcd) _ (hccc c)
    change Es (dv (rv d c) *ᵥ bv (c, c, c)) ∈ Y at this
    have e1 : Es (bv (d, c, c) : I3 (Lt m) → K) = Es (bv (c, c, d)) := by
      rw [show (bv (d, c, c) : I3 (Lt m) → K) = P13 (bv (c, c, d)) from (P13_bv _ _ _).symm,
        Es_P13]
    have e2 : Es (bv (c, d, c) : I3 (Lt m) → K) = Es (bv (c, c, d)) := by
      rw [show (bv (c, d, c) : I3 (Lt m) → K) = P23 (bv (c, c, d)) from (P23_bv _ _ _).symm,
        Es_P23]
    rw [low_ccc (Ne.symm hcd), map_add, map_add, e1, e2] at this
    have e : Es (bv (c, c, d)) + Es (bv (c, c, d)) + Es (bv (c, c, d)) =
      (3 : K) • (Es (bv (c, c, d)) : I3 (Lt m) → K) := by module
    rw [e] at this
    exact mem_of_smul_mem h3 this
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → Es (bv (x, y, z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have := hP (Ne.symm hxy) _ (hccd x z hxz)
    change Es (dv (rv y x) *ᵥ bv (x, x, z)) ∈ Y at this
    have e1 : Es (bv (y, x, z) : I3 (Lt m) → K) = Es (bv (x, y, z)) := by
      rw [show (bv (y, x, z) : I3 (Lt m) → K) = P12 (bv (x, y, z)) from (P12_bv _ _ _).symm,
        Es_P12]
    rw [low_ccd (Ne.symm hxy) hxz hyz, map_add, e1, ← two_smul K] at this
    exact mem_of_smul_mem h2 this
  refine genAll_of hT1 hccd (fun x y hxy => ?_) (fun x y hyx => ?_) hccc
  · rw [show (bv (x, y, x) : I3 (Lt m) → K) = P23 (bv (x, x, y)) from (P23_bv _ _ _).symm,
      Es_P23]; exact hccd x y hxy
  · rw [show (bv (x, y, y) : I3 (Lt m) → K) = P13 (bv (y, y, x)) from (P13_bv _ _ _).symm,
      Es_P13]; exact hccd y x hyx

theorem layer_sym (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m) :
    Layer (Es (K := K) (m := m)) c12 (Ea ∘ₗ ins12) where
  idem := Es_idem h2 h3
  comm_kr := fun g _ f => Es_kr g f
  comm_dv := Es_dv
  c_kr := fun g hg f => c12_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins12_kr hg, Ea_kr]
  cK := fun f hf _ => by rw [← hf]; exact ⟨c12_Es f, c13_Es f, c23_Es f⟩
  ins := fun a => by
    rw [Es_ins23 h2, Es_ins13 h2, Es_ins12 h2]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    have e := low_A hs
    have ht : w (a, a, a) ≠ 0 := fun h0 => hw0 (by rw [e, h0, zero_smul])
    have hb : bv (a, a, a) ∈ Y := mem_of_smul_mem ht (e ▸ hwY)
    have hE : Es (bv (a, a, a)) = (bv (a, a, a) : I3 (Lt m) → K) := by
      rw [e, map_smul] at hEw
      exact smul_right_injective _ ht hEw
    exact gen_sym h2 h3 h12 hm hY (hE ▸ hb)
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    exfalso; apply hw0
    rw [← hEw, decomp_T2 hab hs]
    simp only [map_add, map_smul]
    rw [show (bv (a, b, a) : I3 (Lt m) → K) = P23 (bv (a, a, b)) from (P23_bv _ _ _).symm,
      show (bv (b, a, a) : I3 (Lt m) → K) = P13 (bv (a, a, b)) from (P13_bv _ _ _).symm,
      Es_P23, Es_P13, ← add_smul, ← add_smul]
    rw [show w (a, a, b) + w (a, b, a) + w (b, a, a) = 0 by linear_combination hsum, zero_smul]
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    have h0 : Es (alt a b c : I3 (Lt m) → K) = 0 :=
      eq_zero_of_eq_neg h2 (by conv_lhs => rw [← Es_P12, P12_alt]; rw [map_neg])
    rw [map_smul, h0, smul_zero] at hE
    exact alt_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

/-! ## The alternating summand -/

theorem Ea_fix12 {u : I3 (Lt m) → K} (h2 : (2 : K) ≠ 0) (hu : P12 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P12])
theorem Ea_fix13 {u : I3 (Lt m) → K} (h2 : (2 : K) ≠ 0) (hu : P13 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P13])
theorem Ea_fix23 {u : I3 (Lt m) → K} (h2 : (2 : K) ≠ 0) (hu : P23 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P23])

theorem gen_alt (h2 : (2 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    (h : Ea (bv (a, b, c)) ∈ Y) : GenAll (Ea (K := K) (m := m)) Y := by
  have hU := comap_inv (E := Ea) Ea_kr hY
  refine genAll_of (fun x y z hxy hxz hyz => move_abc hU hab hac hbc hxy hxz hyz h)
    (fun x z _ => ?_) (fun x y _ => ?_) (fun x y _ => ?_) (fun x => ?_)
  · rw [Ea_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix13 h2 (P13_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix23 h2 (P23_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem

theorem layer_alt (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Layer (Ea (K := K) (m := m)) c12 (Ea ∘ₗ ins12) where
  idem := Ea_idem h2 h3
  comm_kr := fun g _ f => Ea_kr g f
  comm_dv := Ea_dv
  c_kr := fun g hg f => c12_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins12_kr hg, Ea_kr]
  cK := fun f hf hc => by
    have e1 := c13_Ea f
    have e2 := c23_Ea f
    rw [hf] at e1 e2
    change c12 f = 0 at hc
    rw [hc] at e1 e2
    exact ⟨hc, by rw [e1, neg_zero], e2⟩
  ins := fun a => ⟨⟨ev a, by simp [Ea_ins23]⟩, ⟨-ev a, by simp [Ea_ins13]⟩, ⟨ev a, rfl⟩⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, low_A hs, map_smul, Ea_fix12 h2 (P12_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    exfalso; apply hw0
    rw [← hEw, decomp_T2 hab hs]
    simp only [map_add, map_smul, Ea_fix12 h2 (P12_bv _ _ _), Ea_fix13 h2 (P13_bv _ _ _),
      Ea_fix23 h2 (P23_bv _ _ _), smul_zero, add_zero]
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    have h6 := six_ne_zero' h2 h3
    have hb : Ea (bv (a, b, c)) ∈ Y := by
      rw [Ea_bv]
      exact Y.smul_mem _ (mem_of_smul_mem ht halt)
    exact gen_alt h2 hY hab hac hbc hb

/-! ## The first standard summand -/

theorem E1_fix (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : I3 (Lt m) → K} (h12 : P12 u = u)
    (h23 : P23 u = u) : E1 u = 0 := by
  have e := E1_P23_of_sym h2 h3 h12
  rw [h23] at e
  have h1 : ((1 : K) + 2⁻¹) • E1 u = 0 := by linear_combination (norm := module) e
  have h1' : (1 : K) + 2⁻¹ ≠ 0 := by
    intro h
    apply h3
    have : ((1 : K) + 2⁻¹) * 2 = 3 := by field_simp; ring
    rw [h, zero_mul] at this
    exact this.symm
  exact (smul_eq_zero.1 h1).resolve_left h1'

theorem gen_E1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a b : Lt m} (hab : a.1 ≠ b.1)
    (h : E1 (bv (a, a, b)) ∈ Y) : GenAll (E1 (K := K) (m := m)) Y := by
  have hU := comap_inv (E := E1) E1_kr hY
  have hP := fun {b c : Lt m} (hbc : b.1 ≠ c.1) => comap_pres (E := E1) E1_dv hY h12 hbc
  have hccd : ∀ c d : Lt m, c.1 ≠ d.1 → E1 (bv (c, c, d)) ∈ Y := fun c d hcd =>
    move_aab hm hU hab hcd h
  have hcdc : ∀ c d : Lt m, c.1 ≠ d.1 → E1 (bv (c, d, c)) ∈ Y := by
    intro c d hcd
    rw [show (bv (c, d, c) : I3 (Lt m) → K) = P23 (bv (c, c, d)) from (P23_bv _ _ _).symm,
      E1_P23_of_sym h2 h3 (P12_bv _ _ _)]
    exact Y.smul_mem _ (hccd c d hcd)
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → E1 (bv (x, y, z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have := hP (Ne.symm hxy) _ (hccd x z hxz)
    change E1 (dv (rv y x) *ᵥ bv (x, x, z)) ∈ Y at this
    have e1 : E1 (bv (y, x, z) : I3 (Lt m) → K) = E1 (bv (x, y, z)) := by
      rw [show (bv (y, x, z) : I3 (Lt m) → K) = P12 (bv (x, y, z)) from (P12_bv _ _ _).symm,
        E1_P12]
    rw [low_ccd (Ne.symm hxy) hxz hyz, map_add, e1, ← two_smul K] at this
    exact mem_of_smul_mem h2 this
  refine genAll_of hT1 hccd hcdc (fun x y hyx => ?_) (fun x => ?_)
  · rw [show (bv (x, y, y) : I3 (Lt m) → K) = P12 (bv (y, x, y)) from (P12_bv _ _ _).symm,
      E1_P12]
    exact hcdc y x hyx
  · rw [E1_fix h2 h3 (P12_bv _ _ _) (P23_bv _ _ _)]; exact Y.zero_mem

theorem layer_E1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m) :
    Layer (E1 (K := K) (m := m)) c13 (E1 ∘ₗ ins13) where
  idem := E1_idem h2 h3
  comm_kr := fun g _ f => E1_kr g f
  comm_dv := E1_dv
  c_kr := fun g hg f => c13_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins13_kr hg, E1_kr]
  cK := fun f hf hc => by
    have e1 := c12_E1 f
    have e2 := c23_E1 f
    rw [hf] at e1 e2
    change c13 f = 0 at hc
    rw [hc] at e2
    exact ⟨e1, hc, e2⟩
  ins := fun a => ⟨⟨ev a, by simp [E1_ins23]⟩, ⟨ev a, rfl⟩, by
    rw [E1_ins12 h2]; exact Submodule.zero_mem _⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, low_A hs, map_smul, E1_fix h2 h3 (P12_bv _ _ _) (P23_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    have e1 : E1 (bv (a, b, a) : I3 (Lt m) → K) = -(2 : K)⁻¹ • E1 (bv (a, a, b)) := by
      rw [show (bv (a, b, a) : I3 (Lt m) → K) = P23 (bv (a, a, b)) from (P23_bv _ _ _).symm,
        E1_P23_of_sym h2 h3 (P12_bv _ _ _)]
    have e2 : E1 (bv (b, a, a) : I3 (Lt m) → K) = E1 (bv (a, b, a)) := by
      rw [show (bv (b, a, a) : I3 (Lt m) → K) = P12 (bv (a, b, a)) from (P12_bv _ _ _).symm,
        E1_P12]
    have hw : w = (w (a, a, b) - (2 : K)⁻¹ * w (a, b, a) - (2 : K)⁻¹ * w (b, a, a)) •
        E1 (bv (a, a, b)) := by
      conv_lhs => rw [← hEw, decomp_T2 hab hs]
      simp only [map_add, map_smul, e2, e1]
      module
    have hc : w (a, a, b) - (2 : K)⁻¹ * w (a, b, a) - (2 : K)⁻¹ * w (b, a, a) ≠ 0 := by
      intro h0; apply hw0; rw [hw, h0, zero_smul]
    exact gen_E1 h2 h3 h12 hm hY hab (mem_of_smul_mem hc (hw ▸ hwY))
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    have h0 : E1 (alt a b c : I3 (Lt m) → K) = 0 :=
      eq_zero_of_eq_neg h2 (by conv_lhs => rw [← E1_P12, P12_alt]; rw [map_neg])
    rw [map_smul, h0, smul_zero] at hE
    exact alt_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

/-! ## The second standard summand -/

theorem E2_fix12 (h2 : (2 : K) ≠ 0) {u : I3 (Lt m) → K} (hu : P12 u = u) : E2 u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [E2_P12])

theorem E2_cyc (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (u : I3 (Lt m) → K) :
    E2 u + E2 (C2 u) + E2 (C1 u) = 0 := by
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  simp only [Pi.add_apply, E2_apply, Ea_apply, C1_apply, C2_apply, Pi.zero_apply]
  field_simp
  ring

theorem E2_alt (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b c : Lt m) :
    E2 (alt a b c : I3 (Lt m) → K) = 0 := by
  have h6 := six_ne_zero' h2 h3
  simp only [E2, Ea, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, P12_alt, P13_alt, P23_alt, C1_alt, C2_alt]
  match_scalars
  field_simp
  ring

theorem gen_E2 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) {a b : Lt m} (hab : a.1 ≠ b.1)
    (h : E2 (bv (a, b, a)) ∈ Y) : GenAll (E2 (K := K) (m := m)) Y := by
  have hU := comap_inv (E := E2) E2_kr hY
  have hP := fun {b c : Lt m} (hbc : b.1 ≠ c.1) => comap_pres (E := E2) E2_dv hY h12 hbc
  have hcdc : ∀ c d : Lt m, c.1 ≠ d.1 → E2 (bv (c, d, c)) ∈ Y := fun c d hcd =>
    move_aba hm hU hab hcd h
  have hsw : ∀ x y z : Lt m, E2 (bv (y, x, z) : I3 (Lt m) → K) = -E2 (bv (x, y, z)) := by
    intro x y z
    rw [show (bv (y, x, z) : I3 (Lt m) → K) = P12 (bv (x, y, z)) from (P12_bv _ _ _).symm,
      E2_P12]
  have hcy : ∀ x y z : Lt m, E2 (bv (x, y, z) : I3 (Lt m) → K) + E2 (bv (y, z, x)) +
      E2 (bv (z, x, y)) = 0 := by
    intro x y z
    have := E2_cyc h2 h3 (bv (x, y, z) : I3 (Lt m) → K)
    rwa [C2_bv, C1_bv] at this
  have hR : ∀ c d e : Lt m, c.1 ≠ d.1 → c.1 ≠ e.1 → d.1 ≠ e.1 →
      E2 (bv (e, d, c) : I3 (Lt m) → K) + E2 (bv (c, d, e)) ∈ Y := by
    intro c d e hcd hce hde
    have := hP (Ne.symm hce) _ (hcdc c d hcd)
    change E2 (dv (rv e c) *ᵥ bv (c, d, c)) ∈ Y at this
    rwa [low_cdc (Ne.symm hce) hcd (Ne.symm hde), map_add] at this
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → E2 (bv (x, y, z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have hA := hR x y z hxy hxz hyz
    have hB := hR y z x hyz (Ne.symm hxy) (Ne.symm hxz)
    rw [hsw y z x] at hA
    rw [hsw z x y] at hB
    have e : (3 : K) • E2 (bv (x, y, z) : I3 (Lt m) → K) =
        (2 : K) • (-E2 (bv (y, z, x)) + E2 (bv (x, y, z))) +
          (-E2 (bv (z, x, y)) + E2 (bv (y, z, x))) +
          (E2 (bv (x, y, z)) + E2 (bv (y, z, x)) + E2 (bv (z, x, y))) := by module
    have h3m : (3 : K) • E2 (bv (x, y, z) : I3 (Lt m) → K) ∈ Y := by
      rw [e, hcy x y z, add_zero]
      exact Y.add_mem (Y.smul_mem _ hA) hB
    exact mem_of_smul_mem h3 h3m
  refine genAll_of hT1 (fun x z _ => ?_) hcdc (fun x y hyx => ?_) (fun x => ?_)
  · rw [E2_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem
  · rw [show (bv (x, y, y) : I3 (Lt m) → K) = P12 (bv (y, x, y)) from (P12_bv _ _ _).symm,
      E2_P12]
    exact Y.neg_mem (hcdc y x hyx)
  · rw [E2_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem

theorem layer_E2 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m) :
    Layer (E2 (K := K) (m := m)) c13 (E2 ∘ₗ ins13) where
  idem := E2_idem h2 h3
  comm_kr := fun g _ f => E2_kr g f
  comm_dv := E2_dv
  c_kr := fun g hg f => c13_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins13_kr hg, E2_kr]
  cK := fun f hf hc => by
    have e1 := c12_E2 h2 h3 f
    have e2 := c23_E2 f
    rw [hf] at e1 e2
    change c13 f = 0 at hc
    rw [hc] at e1 e2
    exact ⟨by rw [e1, smul_zero], hc, by rw [e2, neg_zero]⟩
  ins := fun a => ⟨⟨-ev a, by simp [E2_ins23]⟩, ⟨ev a, rfl⟩, ⟨(2 : K) • ev a, by
    simp [E2_ins12 h2 h3]⟩⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, low_A hs, map_smul, E2_fix12 h2 (P12_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    have e1 : E2 (bv (b, a, a) : I3 (Lt m) → K) = -E2 (bv (a, b, a)) := by
      rw [show (bv (b, a, a) : I3 (Lt m) → K) = P12 (bv (a, b, a)) from (P12_bv _ _ _).symm,
        E2_P12]
    have hw : w = (w (a, b, a) - w (b, a, a)) • E2 (bv (a, b, a)) := by
      conv_lhs => rw [← hEw, decomp_T2 hab hs]
      simp only [map_add, map_smul, e1, E2_fix12 h2 (P12_bv _ _ _)]
      module
    have hc : w (a, b, a) - w (b, a, a) ≠ 0 := by
      intro h0; apply hw0; rw [hw, h0, zero_smul]
    exact gen_E2 h2 h3 h12 hm hY hab (mem_of_smul_mem hc (hw ▸ hwY))
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    rw [map_smul, E2_alt h2 h3, smul_zero] at hE
    exact alt_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

end Layers

end GroupIso.W14Ax
