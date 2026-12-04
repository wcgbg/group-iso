import GroupIso.ThreeTensor.Alg3.W14Ax.Pos
import GroupIso.ThreeTensor.Alg3.W14Ax.Simple
import GroupIso.ThreeTensor.Alg3.W14Ax.Weyl

/-!
# Common facts for the four position summands of the symplectic cube

* the symplectic form is alternating (`om_antisymm`), so `J` is antisymmetric (`Jm_antisymm`)
  and the insertions are antisymmetric in their two `ω`-positions (`P12_ins12`, …) and permuted
  by the position action (`P23_ins12`, `C1_ins12`, `P12_ins13`);
* the contractions composed with the position idempotents (`c12_Es`, …, `c12_E2`);
* the idempotents on basis tensors and alternating tensors (`Ea_bv`, `Es_alt`, …);
* moving generators between letters by signed permutation matrices (`weyl_move`), and the
  subspace `Y.comap E` used for generation (`comap_inv`, `comap_pres`).

These are the position-summand computations of `cubic:detection` (`(***)` and the paragraph
after it) for the symplectic groups. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Antisymmetry -/

/-- The partner involution. -/
def ptEquiv : Lt m ≃ Lt m := ⟨pt, pt, pt_pt, pt_pt⟩

theorem om_antisymm (f g : Lt m → K) : om g f = -om f g := by
  unfold om
  rw [← Equiv.sum_comp (ptEquiv (m := m)) _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ptEquiv, Equiv.coe_fn_mk, pt_pt, sg_pt]
  ring

theorem Jm_antisymm (x y : Lt m) : (Jm : Matrix (Lt m) (Lt m) K) y x = -Jm x y := by
  simp only [Jm_apply]
  by_cases h : x = pt y
  · subst h; simp [sg_pt]
  · have h' : ¬y = pt x := fun e => h (by rw [e, pt_pt])
    simp [h, h']

theorem P12_ins12 (v : Lt m → K) : P12 (ins12 v) = -ins12 v := by
  funext ⟨x, y, z⟩
  simp only [P12_apply, Pi.neg_apply]
  change Jm y x * v z = -(Jm x y * v z)
  rw [Jm_antisymm]; ring

theorem P23_ins12 (v : Lt m → K) : P23 (ins12 v) = ins13 v := rfl
theorem C1_ins12 (v : Lt m → K) : C1 (ins12 v) = ins23 v := rfl
theorem P12_ins13 (v : Lt m → K) : P12 (ins13 v) = ins23 v := rfl

/-! ## Contractions and the idempotents -/

theorem c12_perm_t3 (f g h : Lt m → K) :
    c12 (P12 (t3 f g h)) = -c12 (t3 f g h) ∧ c12 (P13 (t3 f g h)) = -c23 (t3 f g h) ∧
      c12 (P23 (t3 f g h)) = c13 (t3 f g h) ∧ c12 (C1 (t3 f g h)) = -c13 (t3 f g h) ∧
      c12 (C2 (t3 f g h)) = c23 (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_antisymm]; simp)

theorem c13_perm_t3 (f g h : Lt m → K) :
    c13 (P12 (t3 f g h)) = c23 (t3 f g h) ∧ c13 (P13 (t3 f g h)) = -c13 (t3 f g h) ∧
      c13 (P23 (t3 f g h)) = c12 (t3 f g h) ∧ c13 (C1 (t3 f g h)) = -c23 (t3 f g h) ∧
      c13 (C2 (t3 f g h)) = -c12 (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_antisymm]; simp)

theorem c23_perm_t3 (f g h : Lt m → K) :
    c23 (P12 (t3 f g h)) = c13 (t3 f g h) ∧ c23 (P13 (t3 f g h)) = -c12 (t3 f g h) ∧
      c23 (P23 (t3 f g h)) = -c23 (t3 f g h) ∧ c23 (C1 (t3 f g h)) = c12 (t3 f g h) ∧
      c23 (C2 (t3 f g h)) = -c13 (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_antisymm]; simp)

/-- Linear identities between contractions composed with position maps extend from pure
tensors. -/
theorem contr_ext {F G : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)}
    (h : ∀ f g h : Lt m → K, F (t3 f g h) = G (t3 f g h)) : F = G :=
  lin_ext_t3 fun _ _ _ => h _ _ _

theorem c12_Es (f : I3 (Lt m) → K) : c12 (Es f) = 0 := by
  have := contr_ext (F := c12 (K := K) (m := m) ∘ₗ Es)
    (G := (0 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 f g h
    simp only [LinearMap.comp_apply, Es, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, e1, e2, e3, e4, e5, LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c13_Es (f : I3 (Lt m) → K) : c13 (Es f) = 0 := by
  have := contr_ext (F := c13 (K := K) (m := m) ∘ₗ Es)
    (G := (0 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c13_perm_t3 f g h
    simp only [LinearMap.comp_apply, Es, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, e1, e2, e3, e4, e5, LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c23_Es (f : I3 (Lt m) → K) : c23 (Es f) = 0 := by
  have := contr_ext (F := c23 (K := K) (m := m) ∘ₗ Es)
    (G := (0 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 f g h
    simp only [LinearMap.comp_apply, Es, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, e1, e2, e3, e4, e5, LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c13_Ea (f : I3 (Lt m) → K) : c13 (Ea f) = -c12 (Ea f) := by
  have := contr_ext (F := c13 (K := K) (m := m) ∘ₗ Ea)
    (G := -(c12 (K := K) (m := m) ∘ₗ Ea)) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 f g h
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Ea, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
      e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    module
  exact LinearMap.congr_fun this f

theorem c23_Ea (f : I3 (Lt m) → K) : c23 (Ea f) = c12 (Ea f) := by
  have := contr_ext (F := c23 (K := K) (m := m) ∘ₗ Ea)
    (G := c12 (K := K) (m := m) ∘ₗ Ea) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c23_perm_t3 f g h
    simp only [LinearMap.comp_apply, Ea, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
      e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    module
  exact LinearMap.congr_fun this f

theorem c12_E1 (f : I3 (Lt m) → K) : c12 (E1 f) = 0 := by
  have := contr_ext (F := c12 (K := K) (m := m) ∘ₗ E1)
    (G := (0 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 f g h
    simp only [LinearMap.comp_apply, E1, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, c12_Es,
      LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c23_E1 (f : I3 (Lt m) → K) : c23 (E1 f) = c13 (E1 f) := by
  have := contr_ext (F := c23 (K := K) (m := m) ∘ₗ E1)
    (G := c13 (K := K) (m := m) ∘ₗ E1) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 f g h
    simp only [LinearMap.comp_apply, E1, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, d1, c13_Es,
      c23_Es]
    module
  exact LinearMap.congr_fun this f

theorem c23_E2 (f : I3 (Lt m) → K) : c23 (E2 f) = -c13 (E2 f) := by
  have := contr_ext (F := c23 (K := K) (m := m) ∘ₗ E2)
    (G := -(c13 (K := K) (m := m) ∘ₗ E2)) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 f g h
    obtain ⟨b1, b2, b3, b4, b5⟩ := c12_perm_t3 f g h
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, E2, Ea, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
      e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    module
  exact LinearMap.congr_fun this f

theorem c12_E2 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (f : I3 (Lt m) → K) :
    c12 (E2 f) = (2 : K) • c13 (E2 f) := by
  have := contr_ext (F := c12 (K := K) (m := m) ∘ₗ E2)
    (G := (2 : K) • (c13 (K := K) (m := m) ∘ₗ E2)) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 f g h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, E2, Ea, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
      e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    have h6 := six_ne_zero' h2 h3
    match_scalars <;> field_simp <;> ring
  exact LinearMap.congr_fun this f

/-! ## The idempotents and the position permutations -/

theorem Es_P12 (f : I3 (Lt m) → K) : Es (P12 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P12_apply]; ring
theorem Es_P13 (f : I3 (Lt m) → K) : Es (P13 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P13_apply]; ring
theorem Es_P23 (f : I3 (Lt m) → K) : Es (P23 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P23_apply]; ring
theorem Es_C1 (f : I3 (Lt m) → K) : Es (C1 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, C1_apply]; ring
theorem Ea_P12 (f : I3 (Lt m) → K) : Ea (P12 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P12_apply, Pi.neg_apply]; ring
theorem Ea_P13 (f : I3 (Lt m) → K) : Ea (P13 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P13_apply, Pi.neg_apply]; ring
theorem Ea_P23 (f : I3 (Lt m) → K) : Ea (P23 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P23_apply, Pi.neg_apply]; ring
theorem Ea_C1 (f : I3 (Lt m) → K) : Ea (C1 f) = Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, C1_apply]; ring
theorem E1_P12 (f : I3 (Lt m) → K) : E1 (P12 f) = E1 f := by
  funext ⟨x, y, z⟩; simp only [E1_apply, Es_apply, P12_apply]; ring
theorem E2_P12 (f : I3 (Lt m) → K) : E2 (P12 f) = -E2 f := by
  funext ⟨x, y, z⟩; simp only [E2_apply, Ea_apply, P12_apply, Pi.neg_apply]; ring

theorem eq_zero_of_eq_neg (h2 : (2 : K) ≠ 0) {f : I3 (Lt m) → K} (h : f = -f) : f = 0 := by
  have : (2 : K) • f = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.1 this).resolve_left h2

theorem E1_P23_of_sym (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {u : I3 (Lt m) → K}
    (hu : P12 u = u) : E1 (P23 u) = -(2 : K)⁻¹ • E1 u := by
  have hu' : ∀ a b c, u (b, a, c) = u (a, b, c) := fun a b c => congrFun hu (a, b, c)
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  simp only [E1_apply, Es_apply, P23_apply, Pi.smul_apply, smul_eq_mul]
  rw [hu' x y z, hu' y z x, hu' x z y]
  field_simp
  ring

theorem E2_P23_of_anti (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {w : I3 (Lt m) → K}
    (hw : P13 w = -w) : E2 (P23 w) = (2 : K) • E2 w := by
  have hw' : ∀ a b c, w (c, b, a) = -w (a, b, c) := fun a b c => congrFun hw (a, b, c)
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  simp only [E2_apply, Ea_apply, P23_apply, Pi.smul_apply, smul_eq_mul]
  rw [hw' x y z, hw' x z y, hw' y x z]
  field_simp
  ring

/-! ## The idempotents on the insertions -/

theorem P13_ins13 (v : Lt m → K) : P13 (ins13 v) = -ins13 v := by
  funext ⟨x, y, z⟩
  simp only [P13_apply, Pi.neg_apply]
  change Jm z x * v y = -(Jm x z * v y)
  rw [Jm_antisymm]; ring

theorem Es_ins12 (h2 : (2 : K) ≠ 0) (v : Lt m → K) : Es (ins12 v) = 0 :=
  eq_zero_of_eq_neg h2 (by
    conv_lhs => rw [← Es_P12, P12_ins12]
    rw [map_neg])

theorem Es_ins13 (h2 : (2 : K) ≠ 0) (v : Lt m → K) : Es (ins13 v) = 0 := by
  rw [← P23_ins12, Es_P23, Es_ins12 h2]

theorem Es_ins23 (h2 : (2 : K) ≠ 0) (v : Lt m → K) : Es (ins23 v) = 0 := by
  rw [← C1_ins12, Es_C1, Es_ins12 h2]

theorem Ea_ins13 (v : Lt m → K) : Ea (ins13 v) = -Ea (ins12 v) := by
  rw [← P23_ins12, Ea_P23]

theorem Ea_ins23 (v : Lt m → K) : Ea (ins23 v) = Ea (ins12 v) := by
  rw [← C1_ins12, Ea_C1]

theorem E1_ins12 (h2 : (2 : K) ≠ 0) (v : Lt m → K) : E1 (ins12 v) = 0 :=
  eq_zero_of_eq_neg h2 (by
    conv_lhs => rw [← E1_P12, P12_ins12]
    rw [map_neg])

theorem E1_ins23 (v : Lt m → K) : E1 (ins23 v) = E1 (ins13 v) := by
  rw [← P12_ins13, E1_P12]

theorem E2_ins23 (v : Lt m → K) : E2 (ins23 v) = -E2 (ins13 v) := by
  rw [← P12_ins13, E2_P12]

theorem E2_ins12 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (v : Lt m → K) :
    E2 (ins12 v) = (2 : K) • E2 (ins13 v) := by
  rw [← P23_ins12, P23_ins12]
  have : ins12 v = P23 (ins13 v) := rfl
  rw [this, E2_P23_of_anti h2 h3 (P13_ins13 v)]

/-! ## Signed permutation matrices move the generators -/

/-- The preimage `Y.comap E` of an invariant subspace under an equivariant map. -/
theorem comap_inv {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
    (hE : ∀ (A : Matrix (Lt m) (Lt m) K) w, E (kr A A A *ᵥ w) = kr A A A *ᵥ E w)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) : SpInv (Y.comap E) := fun g hg z hz => by
  change E (kr g g g *ᵥ z) ∈ Y
  rw [hE]; exact hY g hg _ hz

theorem comap_pres {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
    (hE : ∀ (X : Matrix (Lt m) (Lt m) K) w, E (dv X *ᵥ w) = dv X *ᵥ E w)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (h12 : (12 : K) ≠ 0) {b c : Lt m}
    (h : b.1 ≠ c.1) : Pres (Y.comap E) (dv (rv b c)) := fun z hz => by
  change E (dv (rv b c) *ᵥ z) ∈ Y
  rw [hE]; exact pres_dv_rv hY h12 h _ hz

theorem mem_of_smul_mem {U : Submodule K (I3 (Lt m) → K)} {s : K} (hs : s ≠ 0)
    {v : I3 (Lt m) → K} (h : s • v ∈ U) : v ∈ U := by
  have := U.smul_mem s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

theorem weyl_move {U : Submodule K (I3 (Lt m) → K)} (hU : SpInv U) {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m}
    (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1) (h₂₃ : a₂.1 ≠ a₃.1) (h₁₂' : b₁.1 ≠ b₂.1)
    (h₁₃' : b₁.1 ≠ b₃.1) (h₂₃' : b₂.1 ≠ b₃.1) (i j k : Fin 3)
    (h : bv (![a₁, a₂, a₃] i, ![a₁, a₂, a₃] j, ![a₁, a₂, a₃] k) ∈ U) :
    bv (![b₁, b₂, b₃] i, ![b₁, b₂, b₃] j, ![b₁, b₂, b₃] k) ∈ U := by
  obtain ⟨W, hW, s₁, s₂, s₃, hs₁, hs₂, hs₃, e₁, e₂, e₃⟩ :=
    exists_weyl3 (K := K) h₁₂ h₁₃ h₂₃ h₁₂' h₁₃' h₂₃'
  have hev : ∀ t : Fin 3, ∃ s : K, s ≠ 0 ∧
      W *ᵥ ev (![a₁, a₂, a₃] t) = s • ev (![b₁, b₂, b₃] t) := by
    intro t; fin_cases t
    · exact ⟨s₁, hs₁, e₁⟩
    · exact ⟨s₂, hs₂, e₂⟩
    · exact ⟨s₃, hs₃, e₃⟩
  obtain ⟨si, hi, ei⟩ := hev i
  obtain ⟨sj, hj, ej⟩ := hev j
  obtain ⟨sk, hk, ek⟩ := hev k
  have := hU W hW _ h
  rw [weyl_bv ei ej ek] at this
  exact mem_of_smul_mem (mul_ne_zero (mul_ne_zero hi hj) hk) this

theorem move_aab (hm : 4 ≤ m) {U : Submodule K (I3 (Lt m) → K)} (hU : SpInv U) {a b c d : Lt m}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (h : bv (a, a, b) ∈ U) : bv (c, c, d) ∈ U := by
  obtain ⟨l, hl1, hl2, -⟩ := exists_fin_ne3 hm a.1 b.1 a.1
  obtain ⟨l', hl1', hl2', -⟩ := exists_fin_ne3 hm c.1 d.1 c.1
  exact weyl_move (a₃ := (l, false)) (b₃ := (l', false)) hU hab (Ne.symm hl1) (Ne.symm hl2)
    hcd (Ne.symm hl1') (Ne.symm hl2') 0 0 1 h

theorem move_aba (hm : 4 ≤ m) {U : Submodule K (I3 (Lt m) → K)} (hU : SpInv U) {a b c d : Lt m}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (h : bv (a, b, a) ∈ U) : bv (c, d, c) ∈ U := by
  obtain ⟨l, hl1, hl2, -⟩ := exists_fin_ne3 hm a.1 b.1 a.1
  obtain ⟨l', hl1', hl2', -⟩ := exists_fin_ne3 hm c.1 d.1 c.1
  exact weyl_move (a₃ := (l, false)) (b₃ := (l', false)) hU hab (Ne.symm hl1) (Ne.symm hl2)
    hcd (Ne.symm hl1') (Ne.symm hl2') 0 1 0 h

theorem move_aaa (hm : 4 ≤ m) {U : Submodule K (I3 (Lt m) → K)} (hU : SpInv U) {a c : Lt m}
    (h : bv (a, a, a) ∈ U) : bv (c, c, c) ∈ U := by
  obtain ⟨l, hl1, -, -⟩ := exists_fin_ne3 hm a.1 a.1 a.1
  obtain ⟨l₂, hl₂1, hl₂2, -⟩ := exists_fin_ne3 hm a.1 l l
  obtain ⟨l', hl1', -, -⟩ := exists_fin_ne3 hm c.1 c.1 c.1
  obtain ⟨l₂', hl₂1', hl₂2', -⟩ := exists_fin_ne3 hm c.1 l' l'
  exact weyl_move (a₂ := (l, false)) (a₃ := (l₂, false)) (b₂ := (l', false))
    (b₃ := (l₂', false)) hU (Ne.symm hl1) (Ne.symm hl₂1) (Ne.symm hl₂2) (Ne.symm hl1')
    (Ne.symm hl₂1') (Ne.symm hl₂2') 0 0 0 h

theorem move_abc {U : Submodule K (I3 (Lt m) → K)} (hU : SpInv U) {a b c a' b' c' : Lt m}
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) (hab' : a'.1 ≠ b'.1)
    (hac' : a'.1 ≠ c'.1) (hbc' : b'.1 ≠ c'.1) (h : bv (a, b, c) ∈ U) : bv (a', b', c') ∈ U :=
  weyl_move hU hab hac hbc hab' hac' hbc' 0 1 2 h

end GroupIso.W14Ax
