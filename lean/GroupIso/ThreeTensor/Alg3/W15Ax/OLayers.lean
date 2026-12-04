import GroupIso.ThreeTensor.Alg3.W15Ax.OMove

/-!
# The four position summands of the orthogonal cube satisfy the simplicity criterion

For `p > 3` and at least eight hyperbolic classes, each of the position summands of `cubic:detection` (symmetric `Es`, alternating `Ea`, and the two copies `E1`, `E2` of the
standard-isotypic summand) with its contraction and insertion satisfies the hypotheses of
`LayerO.simple` (`layerO_sym`, `layerO_alt`, `layerO_E1`, `layerO_E2`): the generators are moved
between letters by root vectors (`OMove.lean`) from the weights `3ε_a`, `2ε_a + ε_b`,
`ε_a + ε_b + ε_c` of `(***)`. Hence the contraction kernels are simple modulo their insertion
parts ("the top simple in the symmetric summand ...; the alternating summand has only type
`ω₃` outside the quadratic list"; the two copies of `L(ω₁ + ω₂)` in the standard summand). For
the orthogonal groups the symmetric form gives the alternating summand no contraction, and the
symmetric summand contains the symmetrized insertion of `V`. All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-! ## The idempotents on special tensors -/

theorem P12_altO (a b c : Lt m) : P12 (altO a b c : I3 (OL m k) → K) = -altO a b c := by
  simp only [altO, map_sub, map_add, P12_bv]; abel
theorem P13_altO (a b c : Lt m) : P13 (altO a b c : I3 (OL m k) → K) = -altO a b c := by
  simp only [altO, map_sub, map_add, P13_bv]; abel
theorem P23_altO (a b c : Lt m) : P23 (altO a b c : I3 (OL m k) → K) = -altO a b c := by
  simp only [altO, map_sub, map_add, P23_bv]; abel
theorem C1_altO (a b c : Lt m) : C1 (altO a b c : I3 (OL m k) → K) = altO a b c := by
  simp only [altO, map_sub, map_add, C1_bv]; abel
theorem C2_altO (a b c : Lt m) : C2 (altO a b c : I3 (OL m k) → K) = altO a b c := by
  simp only [altO, map_sub, map_add, C2_bv]; abel

theorem Ea_bvO (a b c : Lt m) :
    Ea (bv (.inl a, .inl b, .inl c) : I3 (OL m k) → K) = (6 : K)⁻¹ • altO a b c := by
  simp only [Ea, altO, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, P12_bv, P13_bv, P23_bv, C1_bv, C2_bv]
  congr 1; abel

theorem Ea_fix12 {u : I3 (OL m k) → K} (h2 : (2 : K) ≠ 0) (hu : P12 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P12])
theorem Ea_fix13 {u : I3 (OL m k) → K} (h2 : (2 : K) ≠ 0) (hu : P13 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P13])
theorem Ea_fix23 {u : I3 (OL m k) → K} (h2 : (2 : K) ≠ 0) (hu : P23 u = u) : Ea u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [Ea_P23])

theorem E1_P23_of_sym (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : I3 (OL m k) → K}
    (hu : P12 u = u) : E1 (P23 u) = -(2 : K)⁻¹ • E1 u := by
  have hu' : ∀ a b c, u (b, a, c) = u (a, b, c) := fun a b c => congrFun hu (a, b, c)
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  simp only [E1_apply, Es_apply, P23_apply, Pi.smul_apply, smul_eq_mul]
  rw [hu' x y z, hu' y z x, hu' x z y]
  field_simp
  ring

theorem E1_fix (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : I3 (OL m k) → K} (h12 : P12 u = u)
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

theorem E2_fix12 (h2 : (2 : K) ≠ 0) {u : I3 (OL m k) → K} (hu : P12 u = u) : E2 u = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← hu]; rw [E2_P12])

theorem E2_cyc (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (u : I3 (OL m k) → K) :
    E2 u + E2 (C2 u) + E2 (C1 u) = 0 := by
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  simp only [Pi.add_apply, E2_apply, Ea_apply, C1_apply, C2_apply, Pi.zero_apply]
  field_simp
  ring

theorem E2_altO (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b c : Lt m) :
    E2 (altO a b c : I3 (OL m k) → K) = 0 := by
  have h6 := six_ne_zero' h2 h3
  simp only [E2, Ea, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, P12_altO, P13_altO, P23_altO, C1_altO, C2_altO]
  match_scalars
  field_simp
  ring

theorem memY_of_smul {Y : Submodule K (I3 (OL m k) → K)} {s : K} (hs : s ≠ 0)
    {v : I3 (OL m k) → K} (h : s • v ∈ Y) : v ∈ Y := by
  have := Y.smul_mem s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

/-! ## All generators from the five patterns -/

theorem genAllO_of {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
    {Y : Submodule K (I3 (OL m k) → K)}
    (h1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 → E (bv (.inl x, .inl y, .inl z)) ∈ Y)
    (h2 : ∀ x z : Lt m, x.1 ≠ z.1 → E (bv (.inl x, .inl x, .inl z)) ∈ Y)
    (h3 : ∀ x y : Lt m, x.1 ≠ y.1 → E (bv (.inl x, .inl y, .inl x)) ∈ Y)
    (h4 : ∀ x y : Lt m, y.1 ≠ x.1 → E (bv (.inl x, .inl y, .inl y)) ∈ Y)
    (h5 : ∀ x : Lt m, E (bv (.inl x, .inl x, .inl x)) ∈ Y) : GenAllO E Y := by
  rintro ⟨u, v, w⟩ ⟨⟨n1, n2, n3⟩, hu, hv, hw⟩
  rcases u with x | z
  swap; · exact absurd trivial hu
  rcases v with y | z
  swap; · exact absurd trivial hv
  rcases w with t | z
  swap; · exact absurd trivial hw
  simp only [ptO_inl, ne_eq, Sum.inl.injEq] at n1 n2 n3
  by_cases e1 : x.1 = y.1 <;> by_cases e2 : x.1 = t.1 <;> by_cases e3 : y.1 = t.1
  · have hyx := eq_of_same_class e1.symm n1
    have htx := eq_of_same_class e2.symm n2
    subst hyx htx; exact h5 _
  · exact absurd (e1.symm.trans e2) e3
  · exact absurd (e1.trans e3) e2
  · have hyx := eq_of_same_class e1.symm n1
    subst hyx; exact h2 _ _ e2
  · exact absurd (e2.trans e3.symm) e1
  · have htx := eq_of_same_class e2.symm n2
    subst htx; exact h3 _ _ e1
  · have hty := eq_of_same_class e3.symm n3
    subst hty; exact h4 _ _ (fun h => e1 h.symm)
  · exact h1 _ _ _ e1 e2 e3

/-- The preimage `Y.comap E` is stable under the hyperbolic root vectors. -/
theorem comapO_pres {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
    (hE : ∀ (X : Matrix (OL m k) (OL m k) K) w, E (dv X *ᵥ w) = dv X *ᵥ E w)
    (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0) {Y : Submodule K (I3 (OL m k) → K)}
    (hY : OmInv d Y) : ∀ x y : Lt m, x.1 ≠ y.1 → Pres (Y.comap E) (dv (R d (.inl x) (.inl y))) :=
  fun x y h z hz => by
    change E (dv (R d (.inl x) (.inl y)) *ᵥ z) ∈ Y
    rw [hE]; exact pres_R_hh hd hY h12 h _ hz

theorem low_ccc {c e : Lt m} (hec : e.1 ≠ c.1) :
    dv (R d (.inl e) (.inl c)) *ᵥ (bv (.inl c, .inl c, .inl c) : I3 (OL m k) → K) =
      bv (.inl e, .inl c, .inl c) + bv (.inl c, .inl e, .inl c) + bv (.inl c, .inl c, .inl e) := by
  rw [dvR_bv]
  have e1 : c ≠ pt e := ne_pt_of_fst_ne (Ne.symm hec)
  simp [e1]

theorem low_ccd {c e f : Lt m} (hec : e.1 ≠ c.1) (hcf : c.1 ≠ f.1) (hef : e.1 ≠ f.1) :
    dv (R d (.inl e) (.inl c)) *ᵥ (bv (.inl c, .inl c, .inl f) : I3 (OL m k) → K) =
      bv (.inl e, .inl c, .inl f) + bv (.inl c, .inl e, .inl f) := by
  rw [dvR_bv]
  have e1 : c ≠ pt e := ne_pt_of_fst_ne (Ne.symm hec)
  have e2 : f ≠ pt e := ne_pt_of_fst_ne (Ne.symm hef)
  have e3 : f ≠ c := ne_of_fst_ne (Ne.symm hcf)
  simp [e1, e2, e3]

theorem low_cdc {c e f : Lt m} (hec : e.1 ≠ c.1) (hcf : c.1 ≠ f.1) (hef : e.1 ≠ f.1) :
    dv (R d (.inl e) (.inl c)) *ᵥ (bv (.inl c, .inl f, .inl c) : I3 (OL m k) → K) =
      bv (.inl e, .inl f, .inl c) + bv (.inl c, .inl f, .inl e) := by
  rw [dvR_bv]
  have e1 : c ≠ pt e := ne_pt_of_fst_ne (Ne.symm hec)
  have e2 : f ≠ pt e := ne_pt_of_fst_ne (Ne.symm hef)
  have e3 : f ≠ c := ne_of_fst_ne (Ne.symm hcf)
  simp [e1, e2, e3]

section Layers

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-! ## The symmetric summand -/

theorem gen_symO (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 8 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a : Lt m}
    (h : Es (bv (.inl a, .inl a, .inl a)) ∈ Y) : GenAllO (Es (K := K) (L := OL m k)) Y := by
  have hR := comapO_pres (E := Es) Es_dv hd h12 hY
  have hccc : ∀ c : Lt m, Es (bv (.inl c, .inl c, .inl c)) ∈ Y := fun c => mv_aaa hR h2 h3 hm h
  have hccd : ∀ c e : Lt m, c.1 ≠ e.1 → Es (bv (.inl c, .inl c, .inl e)) ∈ Y := by
    intro c e hce
    have := hR e c (Ne.symm hce) _ (hccc c)
    change Es (dv (R d (.inl e) (.inl c)) *ᵥ bv (.inl c, .inl c, .inl c)) ∈ Y at this
    have e1 : Es (bv (.inl e, .inl c, .inl c) : I3 (OL m k) → K) = Es (bv (.inl c, .inl c, .inl e)) := by
      rw [show (bv (.inl e, .inl c, .inl c) : I3 (OL m k) → K) = P13 (bv (.inl c, .inl c, .inl e))
        from (P13_bv _ _ _).symm, Es_P13]
    have e2 : Es (bv (.inl c, .inl e, .inl c) : I3 (OL m k) → K) = Es (bv (.inl c, .inl c, .inl e)) := by
      rw [show (bv (.inl c, .inl e, .inl c) : I3 (OL m k) → K) = P23 (bv (.inl c, .inl c, .inl e))
        from (P23_bv _ _ _).symm, Es_P23]
    rw [low_ccc (Ne.symm hce), map_add, map_add, e1, e2] at this
    have e : Es (bv (.inl c, .inl c, .inl e)) + Es (bv (.inl c, .inl c, .inl e)) +
        Es (bv (.inl c, .inl c, .inl e)) =
        (3 : K) • (Es (bv (.inl c, .inl c, .inl e)) : I3 (OL m k) → K) := by module
    rw [e] at this
    exact memY_of_smul h3 this
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
      Es (bv (.inl x, .inl y, .inl z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have := hR y x (Ne.symm hxy) _ (hccd x z hxz)
    change Es (dv (R d (.inl y) (.inl x)) *ᵥ bv (.inl x, .inl x, .inl z)) ∈ Y at this
    have e1 : Es (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) = Es (bv (.inl x, .inl y, .inl z)) := by
      rw [show (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) = P12 (bv (.inl x, .inl y, .inl z))
        from (P12_bv _ _ _).symm, Es_P12]
    rw [low_ccd (Ne.symm hxy) hxz hyz, map_add, e1, ← two_smul K] at this
    exact memY_of_smul h2 this
  refine genAllO_of hT1 hccd (fun x y hxy => ?_) (fun x y hyx => ?_) hccc
  · rw [show (bv (.inl x, .inl y, .inl x) : I3 (OL m k) → K) = P23 (bv (.inl x, .inl x, .inl y))
      from (P23_bv _ _ _).symm, Es_P23]; exact hccd x y hxy
  · rw [show (bv (.inl x, .inl y, .inl y) : I3 (OL m k) → K) = P13 (bv (.inl y, .inl y, .inl x))
      from (P13_bv _ _ _).symm, Es_P13]; exact hccd y x hyx

theorem layerO_sym (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h12 : (12 : K) ≠ 0) (hm : 8 ≤ m) :
    LayerO d (Es (K := K) (L := OL m k)) (c12 d) (Es ∘ₗ ins12 d) where
  idem := Es_idem h2 h3
  comm_kr := fun g f => Es_kr g f
  comm_dv := Es_dv
  c_kr := fun g hg f => c12_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins12_kr hd hg, Es_kr]
  cK := fun f hf hc => by
    have e1 := c13_Es (d := d) f
    have e2 := c23_Es (d := d) f
    rw [hf] at e1 e2
    change c12 d f = 0 at hc
    exact ⟨hc, by rw [e1, hc], by rw [e2, hc]⟩
  ins := fun x => ⟨⟨ev x, by simp [Es_ins23]⟩, ⟨ev x, by simp [Es_ins13]⟩, ⟨ev x, rfl⟩⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    have e := lowO_A hs
    have ht : w (.inl a, .inl a, .inl a) ≠ 0 := fun h0 => hw0 (by rw [e, h0, zero_smul])
    have hb : bv (.inl a, .inl a, .inl a) ∈ Y := by
      have := Y.smul_mem (w (.inl a, .inl a, .inl a))⁻¹ (e ▸ hwY)
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    have hE : Es (bv (.inl a, .inl a, .inl a)) = (bv (.inl a, .inl a, .inl a) : I3 (OL m k) → K) := by
      rw [e, map_smul] at hEw
      exact smul_right_injective _ ht hEw
    exact gen_symO hd h2 h3 h12 hm hY (hE ▸ hb)
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    exfalso; apply hw0
    rw [← hEw, decompO_T2 hab hs]
    simp only [map_add, map_smul]
    rw [show (bv (.inl a, .inl b, .inl a) : I3 (OL m k) → K) = P23 (bv (.inl a, .inl a, .inl b))
        from (P23_bv _ _ _).symm,
      show (bv (.inl b, .inl a, .inl a) : I3 (OL m k) → K) = P13 (bv (.inl a, .inl a, .inl b))
        from (P13_bv _ _ _).symm, Es_P23, Es_P13, ← add_smul, ← add_smul]
    rw [show w (.inl a, .inl a, .inl b) + w (.inl a, .inl b, .inl a) + w (.inl b, .inl a, .inl a) = 0
      by linear_combination hsum, zero_smul]
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    have h0 : Es (altO a b c : I3 (OL m k) → K) = 0 :=
      eq_zero_of_eq_neg h2 (by conv_lhs => rw [← Es_P12, P12_altO]; rw [map_neg])
    rw [map_smul, h0, smul_zero] at hE
    exact altO_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

/-! ## The alternating summand -/

theorem gen_altO (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 8 ≤ m)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a b c : Lt m} (hab : a.1 ≠ b.1)
    (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (h : Ea (bv (.inl a, .inl b, .inl c)) ∈ Y) :
    GenAllO (Ea (K := K) (L := OL m k)) Y := by
  have hR := comapO_pres (E := Ea) Ea_dv hd h12 hY
  refine genAllO_of (fun x y z hxy hxz hyz => mv_abc hR hm hab hac hbc hxy hxz hyz h)
    (fun x z _ => ?_) (fun x y _ => ?_) (fun x y _ => ?_) (fun x => ?_)
  · rw [Ea_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix13 h2 (P13_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix23 h2 (P23_bv _ _ _)]; exact Y.zero_mem
  · rw [Ea_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem

theorem layerO_alt (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h12 : (12 : K) ≠ 0) (hm : 8 ≤ m) :
    LayerO d (Ea (K := K) (L := OL m k)) (c12 d) (Es ∘ₗ ins12 d) where
  idem := Ea_idem h2 h3
  comm_kr := fun g f => Ea_kr g f
  comm_dv := Ea_dv
  c_kr := fun g hg f => c12_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins12_kr hd hg, Es_kr]
  cK := fun f hf _ => by
    rw [← hf]; exact ⟨c12_Ea f, c13_Ea f, c23_Ea f⟩
  ins := fun x => by
    rw [Ea_ins23 h2, Ea_ins13 h2, Ea_ins12 h2]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, lowO_A hs, map_smul, Ea_fix12 h2 (P12_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    exfalso; apply hw0
    rw [← hEw, decompO_T2 hab hs]
    simp only [map_add, map_smul, Ea_fix12 h2 (P12_bv _ _ _), Ea_fix13 h2 (P13_bv _ _ _),
      Ea_fix23 h2 (P23_bv _ _ _), smul_zero, add_zero]
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    have h6 := six_ne_zero' h2 h3
    have hb : Ea (bv (.inl a, .inl b, .inl c)) ∈ Y := by
      rw [Ea_bvO]
      have := Y.smul_mem t⁻¹ halt
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
      exact Y.smul_mem _ this
    exact gen_altO hd h2 h12 hm hY hab hac hbc hb

/-! ## The first standard summand -/

theorem gen_E1O (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 8 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a b : Lt m}
    (hab : a.1 ≠ b.1) (h : E1 (bv (.inl a, .inl a, .inl b)) ∈ Y) :
    GenAllO (E1 (K := K) (L := OL m k)) Y := by
  have hR := comapO_pres (E := E1) E1_dv hd h12 hY
  have hccd : ∀ c e : Lt m, c.1 ≠ e.1 → E1 (bv (.inl c, .inl c, .inl e)) ∈ Y := fun c e hce =>
    mv_aab hR h2 hm hab hce h
  have hcdc : ∀ c e : Lt m, c.1 ≠ e.1 → E1 (bv (.inl c, .inl e, .inl c)) ∈ Y := by
    intro c e hce
    rw [show (bv (.inl c, .inl e, .inl c) : I3 (OL m k) → K) = P23 (bv (.inl c, .inl c, .inl e))
      from (P23_bv _ _ _).symm, E1_P23_of_sym h2 h3 (P12_bv _ _ _)]
    exact Y.smul_mem _ (hccd c e hce)
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
      E1 (bv (.inl x, .inl y, .inl z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have := hR y x (Ne.symm hxy) _ (hccd x z hxz)
    change E1 (dv (R d (.inl y) (.inl x)) *ᵥ bv (.inl x, .inl x, .inl z)) ∈ Y at this
    have e1 : E1 (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) = E1 (bv (.inl x, .inl y, .inl z)) := by
      rw [show (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) = P12 (bv (.inl x, .inl y, .inl z))
        from (P12_bv _ _ _).symm, E1_P12]
    rw [low_ccd (Ne.symm hxy) hxz hyz, map_add, e1, ← two_smul K] at this
    exact memY_of_smul h2 this
  refine genAllO_of hT1 hccd hcdc (fun x y hyx => ?_) (fun x => ?_)
  · rw [show (bv (.inl x, .inl y, .inl y) : I3 (OL m k) → K) = P12 (bv (.inl y, .inl x, .inl y))
      from (P12_bv _ _ _).symm, E1_P12]
    exact hcdc y x hyx
  · rw [E1_fix h2 h3 (P12_bv _ _ _) (P23_bv _ _ _)]; exact Y.zero_mem

theorem layerO_E1 (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h12 : (12 : K) ≠ 0) (hm : 8 ≤ m) :
    LayerO d (E1 (K := K) (L := OL m k)) (c13 d) (E1 ∘ₗ ins13 d) where
  idem := E1_idem h2 h3
  comm_kr := fun g f => E1_kr g f
  comm_dv := E1_dv
  c_kr := fun g hg f => c13_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins13_kr hd hg, E1_kr]
  cK := fun f hf hc => by
    have e1 := c12_E1 (d := d) h2 h3 f
    have e2 := c23_E1 (d := d) f
    rw [hf] at e1 e2
    change c13 d f = 0 at hc
    rw [hc] at e1 e2
    exact ⟨by rw [e1, smul_zero], hc, e2⟩
  ins := fun x => ⟨⟨ev x, by simp [E1_ins23]⟩, ⟨ev x, rfl⟩, ⟨(-2 : K) • ev x, by
    simp [E1_ins12 h2 h3]⟩⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, lowO_A hs, map_smul, E1_fix h2 h3 (P12_bv _ _ _) (P23_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    have e1 : E1 (bv (.inl a, .inl b, .inl a) : I3 (OL m k) → K) =
        -(2 : K)⁻¹ • E1 (bv (.inl a, .inl a, .inl b)) := by
      rw [show (bv (.inl a, .inl b, .inl a) : I3 (OL m k) → K) = P23 (bv (.inl a, .inl a, .inl b))
        from (P23_bv _ _ _).symm, E1_P23_of_sym h2 h3 (P12_bv _ _ _)]
    have e2 : E1 (bv (.inl b, .inl a, .inl a) : I3 (OL m k) → K) =
        E1 (bv (.inl a, .inl b, .inl a)) := by
      rw [show (bv (.inl b, .inl a, .inl a) : I3 (OL m k) → K) = P12 (bv (.inl a, .inl b, .inl a))
        from (P12_bv _ _ _).symm, E1_P12]
    have hw : w = (w (.inl a, .inl a, .inl b) - (2 : K)⁻¹ * w (.inl a, .inl b, .inl a) -
        (2 : K)⁻¹ * w (.inl b, .inl a, .inl a)) • E1 (bv (.inl a, .inl a, .inl b)) := by
      conv_lhs => rw [← hEw, decompO_T2 hab hs]
      simp only [map_add, map_smul, e2, e1]
      module
    have hc : w (.inl a, .inl a, .inl b) - (2 : K)⁻¹ * w (.inl a, .inl b, .inl a) -
        (2 : K)⁻¹ * w (.inl b, .inl a, .inl a) ≠ 0 := by
      intro h0; apply hw0; rw [hw, h0, zero_smul]
    have hb : E1 (bv (.inl a, .inl a, .inl b)) ∈ Y := memY_of_smul hc (hw ▸ hwY)
    exact gen_E1O hd h2 h3 h12 hm hY hab hb
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    have h0 : E1 (altO a b c : I3 (OL m k) → K) = 0 :=
      eq_zero_of_eq_neg h2 (by conv_lhs => rw [← E1_P12, P12_altO]; rw [map_neg])
    rw [map_smul, h0, smul_zero] at hE
    exact altO_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

/-! ## The second standard summand -/

theorem gen_E2O (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 8 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a b : Lt m}
    (hab : a.1 ≠ b.1) (h : E2 (bv (.inl a, .inl b, .inl a)) ∈ Y) :
    GenAllO (E2 (K := K) (L := OL m k)) Y := by
  have hR := comapO_pres (E := E2) E2_dv hd h12 hY
  have hcdc : ∀ c e : Lt m, c.1 ≠ e.1 → E2 (bv (.inl c, .inl e, .inl c)) ∈ Y := fun c e hce =>
    mv_aba hR h2 hm hab hce h
  have hsw : ∀ x y z : Lt m, E2 (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) =
      -E2 (bv (.inl x, .inl y, .inl z)) := by
    intro x y z
    rw [show (bv (.inl y, .inl x, .inl z) : I3 (OL m k) → K) = P12 (bv (.inl x, .inl y, .inl z))
      from (P12_bv _ _ _).symm, E2_P12]
  have hcy : ∀ x y z : Lt m, E2 (bv (.inl x, .inl y, .inl z) : I3 (OL m k) → K) +
      E2 (bv (.inl y, .inl z, .inl x)) + E2 (bv (.inl z, .inl x, .inl y)) = 0 := by
    intro x y z
    have := E2_cyc h2 h3 (bv (.inl x, .inl y, .inl z) : I3 (OL m k) → K)
    rwa [C2_bv, C1_bv] at this
  have hRel : ∀ c e f : Lt m, c.1 ≠ e.1 → c.1 ≠ f.1 → e.1 ≠ f.1 →
      E2 (bv (.inl f, .inl e, .inl c) : I3 (OL m k) → K) + E2 (bv (.inl c, .inl e, .inl f)) ∈ Y := by
    intro c e f hce hcf hef
    have := hR f c (Ne.symm hcf) _ (hcdc c e hce)
    change E2 (dv (R d (.inl f) (.inl c)) *ᵥ bv (.inl c, .inl e, .inl c)) ∈ Y at this
    rwa [low_cdc (Ne.symm hcf) hce (Ne.symm hef), map_add] at this
  have hT1 : ∀ x y z : Lt m, x.1 ≠ y.1 → x.1 ≠ z.1 → y.1 ≠ z.1 →
      E2 (bv (.inl x, .inl y, .inl z)) ∈ Y := by
    intro x y z hxy hxz hyz
    have hA := hRel x y z hxy hxz hyz
    have hB := hRel y z x hyz (Ne.symm hxy) (Ne.symm hxz)
    rw [hsw y z x] at hA
    rw [hsw z x y] at hB
    have e : (3 : K) • E2 (bv (.inl x, .inl y, .inl z) : I3 (OL m k) → K) =
        (2 : K) • (-E2 (bv (.inl y, .inl z, .inl x)) + E2 (bv (.inl x, .inl y, .inl z))) +
          (-E2 (bv (.inl z, .inl x, .inl y)) + E2 (bv (.inl y, .inl z, .inl x))) +
          (E2 (bv (.inl x, .inl y, .inl z)) + E2 (bv (.inl y, .inl z, .inl x)) +
            E2 (bv (.inl z, .inl x, .inl y))) := by module
    have h3m : (3 : K) • E2 (bv (.inl x, .inl y, .inl z) : I3 (OL m k) → K) ∈ Y := by
      rw [e, hcy x y z, add_zero]
      exact Y.add_mem (Y.smul_mem _ hA) hB
    exact memY_of_smul h3 h3m
  refine genAllO_of hT1 (fun x z _ => ?_) hcdc (fun x y hyx => ?_) (fun x => ?_)
  · rw [E2_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem
  · rw [show (bv (.inl x, .inl y, .inl y) : I3 (OL m k) → K) = P12 (bv (.inl y, .inl x, .inl y))
      from (P12_bv _ _ _).symm, E2_P12]
    exact Y.neg_mem (hcdc y x hyx)
  · rw [E2_fix12 h2 (P12_bv _ _ _)]; exact Y.zero_mem

theorem layerO_E2 (hd : ∀ z, d z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h12 : (12 : K) ≠ 0) (hm : 8 ≤ m) :
    LayerO d (E2 (K := K) (L := OL m k)) (c13 d) (E2 ∘ₗ ins13 d) where
  idem := E2_idem h2 h3
  comm_kr := fun g f => E2_kr g f
  comm_dv := E2_dv
  c_kr := fun g hg f => c13_kr hg f
  ι_kr := fun g hg v => by simp only [LinearMap.comp_apply, ins13_kr hd hg, E2_kr]
  cK := fun f hf hc => by
    have e1 := c12_E2 (d := d) f
    have e2 := c23_E2 (d := d) f
    rw [hf] at e1 e2
    change c13 d f = 0 at hc
    rw [hc] at e2
    exact ⟨e1, hc, by rw [e2, neg_zero]⟩
  ins := fun x => ⟨⟨-ev x, by simp [E2_ins23]⟩, ⟨ev x, rfl⟩, by
    rw [E2_ins12 h2]; exact Submodule.zero_mem _⟩
  hA := fun Y hY a w hwY hEw hs hw0 => by
    exfalso; apply hw0
    rw [← hEw, lowO_A hs, map_smul, E2_fix12 h2 (P12_bv _ _ _), smul_zero]
  hB := fun Y hY a b hab w hwY hEw hs hsum hw0 => by
    have e1 : E2 (bv (.inl b, .inl a, .inl a) : I3 (OL m k) → K) =
        -E2 (bv (.inl a, .inl b, .inl a)) := by
      rw [show (bv (.inl b, .inl a, .inl a) : I3 (OL m k) → K) = P12 (bv (.inl a, .inl b, .inl a))
        from (P12_bv _ _ _).symm, E2_P12]
    have hw : w = (w (.inl a, .inl b, .inl a) - w (.inl b, .inl a, .inl a)) •
        E2 (bv (.inl a, .inl b, .inl a)) := by
      conv_lhs => rw [← hEw, decompO_T2 hab hs]
      simp only [map_add, map_smul, e1, E2_fix12 h2 (P12_bv _ _ _)]
      module
    have hc : w (.inl a, .inl b, .inl a) - w (.inl b, .inl a, .inl a) ≠ 0 := by
      intro h0; apply hw0; rw [hw, h0, zero_smul]
    have hb : E2 (bv (.inl a, .inl b, .inl a)) ∈ Y := memY_of_smul hc (hw ▸ hwY)
    exact gen_E2O hd h2 h3 h12 hm hY hab hb
  hC := fun Y hY a b c hab hac hbc t ht halt hE => by
    exfalso
    rw [map_smul, E2_altO h2 h3, smul_zero] at hE
    exact altO_ne_zero (K := K) hab hac hbc ((smul_eq_zero.1 hE.symm).resolve_left ht)

end Layers

end GroupIso.W15Ax
