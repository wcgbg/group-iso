import GroupIso.MatrixGroup.W5MG.FormBasic

/-!
# Invariant quadratic forms of `Sp` and `Ω`

For `GroupIso.MatrixGroup.LC.classical_form` (`matrix:local-structural-input-its-construction`).

* `sp_quad_false`: a symplectic group `Sp_a(K, B₀)` with a totally isotropic subspace of
  dimension at least `2` preserves no quadratic form with nondegenerate polar form. The polar form
  is a multiple `c B₀` (`form_unique`, `LCCent.sp_scalar`); a symplectic transvection
  `x ↦ x + B₀(v, x) v` then changes `Q(x)` by `B₀(v, x)² (Q(v) - c)`, so `Q(v) = c` for every
  `v ≠ 0`, and two independent isotropic vectors give `c = 2c`.
* `omega_quad_eq`: an `Ω(Q₀)`-invariant quadratic form `Q(x) = xᵀ A x` is a multiple `c Q₀`, with
  polar form `c (Q₀ + Q₀ᵀ)`. The polar form is a multiple (`form_unique`, `LCCent.omega_scalar`);
  the difference `D = A - c Q₀` has zero polar form, so `x ↦ xᵀ D x` is additive. A Siegel
  transformation `S(v, u) ∈ Ω` maps a vector `x₂` with `β(u, x₂) = 1`, `β(v, x₂) = 0` to
  `x₂ + v`, so `D` vanishes on every singular `v` (`matrix:local-structural-input-its-construction`: a zero-polar invariant form
  vanishes), and the singular vectors span. The constructions are those of the proofs of
  `LCCent.omega_eig` and `LCCent.omega_scalar`.

All proved.
-/

namespace GroupIso.W5MG

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.LCCent

variable {K : Type*} [Field K] {a : ℕ}

/-! ### `Sp` -/

/-- **A symplectic group preserves no quadratic form with nondegenerate polar form.** -/
theorem sp_quad_false (ha : 0 < a) {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det)
    (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) {W : Submodule K (Fin a → K)}
    (hW : 2 ≤ finrank K W) (hWi : ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ B *ᵥ y = 0)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B})
    {A : Matrix (Fin a) (Fin a) K}
    (hA : ∀ g ∈ T, ∀ x, quadForm A ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm A x)
    (hAu : IsUnit (A + Aᵀ).det) : False := by
  have hT' : ∀ g, g ∈ T ↔ (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B := fun g => by
    rw [← SetLike.mem_coe, hT]; rfl
  obtain ⟨c, hc⟩ := form_unique (T := T) (RingHom.id K) hBu
    (fun g hg => by rw [mem_formStab, map_id_mat]; exact (hT' g).1 hg)
    (fun g hg => polar_mem (hA g hg)) fun C hC => sp_scalar ha hBu hskew hdiag hT hC
  have hpol : ∀ x y, pol A x y = c * (x ⬝ᵥ B *ᵥ y) := fun x y => by
    rw [pol, hc, smul_mulVec, dotProduct_smul, smul_eq_mul]
  -- `Q(v) = c` for every `v ≠ 0`
  have hQv : ∀ v : Fin a → K, v ≠ 0 → quadForm A v = c := by
    intro v hv
    have hvv : (v ᵥ* B) ⬝ᵥ v = 0 := by
      rw [← dotProduct_mulVec]; exact dot_self_alt hskew hdiag v
    have hφ : v ᵥ* B ≠ 0 := by
      intro h0
      apply hv
      have := congrArg (fun r => r ᵥ* B⁻¹) h0
      simpa [vecMul_vecMul, mul_nonsing_inv B hBu] using this
    have hmem : transv v (v ᵥ* B) hvv ∈ T := by
      rw [hT']
      show (1 + vecMulVec v (v ᵥ* B))ᵀ * B * (1 + vecMulVec v (v ᵥ* B)) = B
      refine mat_eq_of_dot fun x y => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, transv_mulVec,
        transv_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      rw [dot_skew hskew x v, dot_self_alt hskew hdiag v]
      ring
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hφ
    have hx := hA _ hmem (Pi.single j 1)
    rw [transv_val, transv_mulVec, quad_add, quad_smul, pol_smul_right, hpol,
      dot_skew hskew (Pi.single j 1) v] at hx
    have hb : v ⬝ᵥ B *ᵥ Pi.single j 1 = (v ᵥ* B) j := by
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    have hb2 : (v ᵥ* B) ⬝ᵥ Pi.single j 1 = (v ᵥ* B) j := by
      rw [dotProduct_single, mul_one]
    rw [hb, hb2] at hx
    have h2 : (v ᵥ* B) j * (v ᵥ* B) j * (quadForm A v - c) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (mul_self_eq_zero.1 h) hj
    · linear_combination h
  -- two independent isotropic vectors
  obtain ⟨u, huW, hu0⟩ := exists_ne_zero_of_finrank (W := W) (by omega)
  obtain ⟨w, hwW, hw⟩ : ∃ w ∈ W, w ∉ Submodule.span K {u} := by
    by_contra h
    push Not at h
    have := Submodule.finrank_mono (show W ≤ Submodule.span K {u} from h)
    rw [finrank_span_singleton hu0] at this
    omega
  have hw0 : w ≠ 0 := fun h => hw (h ▸ Submodule.zero_mem _)
  have huw0 : u + w ≠ 0 := by
    intro h
    refine hw (Submodule.mem_span_singleton.2 ⟨-1, ?_⟩)
    rw [neg_one_smul]
    exact (eq_neg_of_add_eq_zero_right h).symm
  have h3 := quad_add (Q := A) u w
  rw [hQv _ huw0, hQv _ hu0, hQv _ hw0, hpol, hWi u huW w hwW, mul_zero, add_zero] at h3
  have hc0 : c = 0 := by linear_combination -h3
  rw [hc0, zero_smul] at hc
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [hc, det_zero] at hAu
  exact not_isUnit_zero hAu

/-! ### `Ω` -/

section Omega

variable {Q : Matrix (Fin a) (Fin a) K}

/-- For a singular `v ≠ 0` there is a Siegel transformation `S(v, u) ∈ Ω` and a vector `x` with
`β(u, x) = 1`, `β(v, x) = 0` (the construction of `LCCent.omega_eig`). -/
theorem omega_sieg (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hU : 4 ≤ finrank K U) (hUs : ∀ x ∈ U, quadForm Q x = 0) {v : Fin a → K}
    (hv : quadForm Q v = 0) (hv0 : v ≠ 0) :
    ∃ g ∈ ⁅orthSub Q, orthSub Q⁆, ∃ x : Fin a → K,
      (g : Matrix (Fin a) (Fin a) K) *ᵥ x = x + v := by
  have hW := finrank_inf_ker U (v ᵥ* (Q + Qᵀ))
  obtain ⟨u, hu, w, hw, hind⟩ :=
    exists_indep_three (W := U ⊓ LinearMap.ker (dotL (v ᵥ* (Q + Qᵀ)))) (by omega) hv0
  obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
  obtain ⟨hwU, hwk⟩ := Submodule.mem_inf.1 hw
  have hvu : pol Q v u = 0 := by rw [pol_eq_dotL]; exact huk
  have hvw : pol Q v w = 0 := by rw [pol_eq_dotL]; exact hwk
  have huw : pol Q u w = 0 := pol_eq_zero_of_ts hUs huU hwU
  obtain ⟨x₁, hx₁⟩ := dual_vec hQu hind ![1, 0, 0]
  obtain ⟨x₂, hx₂⟩ := dual_vec hQu hind ![0, 1, 0]
  have hwx₁ : pol Q w x₁ = 1 := hx₁ 0
  have hux₁ : pol Q u x₁ = 0 := hx₁ 1
  have hvx₁ : pol Q v x₁ = 0 := hx₁ 2
  have hux₂ : pol Q u x₂ = 1 := hx₂ 1
  have hvx₂ : pol Q v x₂ = 0 := hx₂ 2
  refine ⟨_, sieg_mem_omega hv (hUs u huU) (hUs w hwU) hvu hvw huw hvx₁ hux₁ hwx₁, x₂, ?_⟩
  rw [siegGL_val, sieg_mulVec, hux₂, hvx₂, one_smul, zero_smul, sub_zero]

/-- The singular vectors span `K^a` (the argument of `LCCent.omega_scalar`). -/
theorem omega_span (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hUs : ∀ x ∈ U, quadForm Q x = 0) {u₀ : Fin a → K} (hu₀ : u₀ ∈ U) (hu₀0 : u₀ ≠ 0)
    (x : Fin a → K) : x ∈ Submodule.span K {v | quadForm Q v = 0} := by
  set S := Submodule.span K {v | quadForm Q v = 0}
  have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUs u hu)
  have hz : ∀ z, pol Q z u₀ ≠ 0 → z ∈ S := by
    intro z hz
    set t := -quadForm Q z / pol Q z u₀
    have hsing : quadForm Q (z + t • u₀) = 0 := by
      rw [quad_add, quad_smul, hUs u₀ hu₀, pol_smul_right]
      simp only [t]
      field_simp
      ring
    have h1 : z + t • u₀ ∈ S := Submodule.subset_span hsing
    have h2 : t • u₀ ∈ S := hUS _ (U.smul_mem t hu₀)
    simpa using S.sub_mem h1 h2
  obtain ⟨j, hj⟩ := exists_dot_ne_zero hQu hu₀0
  have hy : pol Q (Pi.single j 1) u₀ ≠ 0 := by
    rw [pol, single_dotProduct, one_mul]
    exact hj
  by_cases hx : pol Q x u₀ = 0
  · have h1 : x + Pi.single j 1 ∈ S := hz _ (by rw [pol_add_left, hx, zero_add]; exact hy)
    simpa using S.sub_mem h1 (hz _ hy)
  · exact hz x hx

theorem quadForm_sub_smul (A Q : Matrix (Fin a) (Fin a) K) (c : K) (x : Fin a → K) :
    quadForm (A - c • Q) x = quadForm A x - c * quadForm Q x := by
  simp only [quadForm, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- **Uniqueness of invariant quadratic forms of `Ω`** (`matrix:local-structural-input-its-construction`): an `Ω(Q₀)`-invariant
quadratic form `xᵀ A x` is `c Q₀(x)`, with polar form `c (Q₀ + Q₀ᵀ)`. -/
theorem omega_quad_eq (hQu : IsUnit (Q + Qᵀ).det) {U : Submodule K (Fin a → K)}
    (hU : 4 ≤ finrank K U) (hUs : ∀ x ∈ U, quadForm Q x = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : T = ⁅orthSub Q, orthSub Q⁆) {A : Matrix (Fin a) (Fin a) K}
    (hA : ∀ g ∈ T, ∀ x, quadForm A ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm A x) :
    ∃ c : K, A + Aᵀ = c • (Q + Qᵀ) ∧ ∀ x, quadForm A x = c * quadForm Q x := by
  have hTO : T ≤ orthSub Q := hT ▸ Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => by
    rw [commutatorElement_def]
    exact (orthSub Q).mul_mem ((orthSub Q).mul_mem ((orthSub Q).mul_mem h₁ h₂)
      ((orthSub Q).inv_mem h₁)) ((orthSub Q).inv_mem h₂)
  obtain ⟨c, hc⟩ := form_unique (T := T) (RingHom.id K) hQu
    (fun g hg => polar_mem (hTO hg)) (fun g hg => polar_mem (hA g hg))
    fun C hC => omega_scalar hQu hU hUs hT hC
  refine ⟨c, hc, ?_⟩
  set D := A - c • Q with hD
  have hDp : D + Dᵀ = 0 := by
    rw [hD, transpose_sub, transpose_smul, sub_add_sub_comm, hc, ← smul_add, sub_self]
  have hadd : ∀ x y, quadForm D (x + y) = quadForm D x + quadForm D y := fun x y => by
    rw [quad_add, pol, hDp, zero_mulVec, dotProduct_zero, add_zero]
  have hinv : ∀ g ∈ T, ∀ x, quadForm D ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm D x :=
    fun g hg x => by rw [quadForm_sub_smul, quadForm_sub_smul, hA g hg, hTO hg x]
  have hsing : ∀ v, quadForm Q v = 0 → quadForm D v = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0, quadForm]
    obtain ⟨g, hg, x, hx⟩ := omega_sieg hQu hU hUs hv hv0
    have := hinv g (hT ▸ hg) x
    rw [hx, hadd] at this
    linear_combination this
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  intro x
  have hx0 : quadForm D x = 0 := by
    have hx := omega_span hQu hUs hu₀ hu₀0 x
    induction hx using Submodule.span_induction with
    | mem y hy => exact hsing y hy
    | zero => simp [quadForm]
    | add y z _ _ hy hz => rw [hadd, hy, hz, add_zero]
    | smul t y _ hy => rw [quad_smul, hy, mul_zero]
  rw [quadForm_sub_smul] at hx0
  linear_combination hx0

end Omega

end GroupIso.W5MG
