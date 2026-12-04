import GroupIso.MatrixGroup.LC.CentBasic

/-!
# The centraliser of a classical group: `SU`

The case `SU_a(K/K₀, B)` of `GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar`
(`matrix:local-structural-input-its-construction`, `thm:large-component`): a matrix commuting with every element of a special unitary group
whose Hermitian form has a totally isotropic subspace `U` of dimension at least `2` is scalar.

The form is `h(x, y) = σ(x)ᵀ B y` (`hf`), Hermitian: `h(y, x) = σ(h(x, y))` (`hf_symm`).

* Unitary transvections `x ↦ x + c h(v, x) v`, for isotropic `v` and `σ(c) = -c ≠ 0`
  (`exists_skew`), preserve `h` (`utransv_isometry`) and have determinant `1`, so they lie in
  `SU`, and every isotropic vector is an eigenvector of a commuting matrix (`eig_of_comm`).
* Every isotropic `v ∉ U` has a nonzero `u ∈ U` with `u + v` isotropic: a nonzero `u ∈ U` with
  `h(v, u) = 0`.
* The isotropic vectors span `K^a`: if `h(z, u₀) ≠ 0` for some `u₀ ∈ U`, then `z + t u₀` is
  isotropic for a suitable `t`, because the trace `r ↦ r + σ(r)` maps onto the fixed field of `σ`
  (`exists_trace_ne_zero`); every vector is such a `z` or a difference of two of them.

So `scalar_of_eig` applies (`su_scalar`). All proved.
-/

namespace GroupIso.MatrixGroup.LCCent

open Matrix Module

variable {K : Type*} [Field K] {a : ℕ}

/-! ### Sesquilinear forms -/

section Form

variable (s : K →+* K) (B : Matrix (Fin a) (Fin a) K)

/-- The conjugate `σ(x)` of a vector. -/
def cv (x : Fin a → K) : Fin a → K := fun i => s (x i)

/-- The form `h(x, y) = σ(x)ᵀ B y`. -/
def hf (x y : Fin a → K) : K := cv s x ⬝ᵥ B *ᵥ y

variable {s B}

@[simp] theorem cv_add (x y : Fin a → K) : cv s (x + y) = cv s x + cv s y := by
  ext i; simp [cv]

@[simp] theorem cv_smul (c : K) (x : Fin a → K) : cv s (c • x) = s c • cv s x := by
  ext i; simp [cv]

@[simp] theorem cv_zero : cv s (0 : Fin a → K) = 0 := by ext i; simp [cv]

@[simp] theorem hf_add_left (x y z : Fin a → K) : hf s B (x + y) z = hf s B x z + hf s B y z := by
  simp [hf, add_dotProduct]

@[simp] theorem hf_add_right (x y z : Fin a → K) :
    hf s B x (y + z) = hf s B x y + hf s B x z := by
  simp [hf, mulVec_add, dotProduct_add]

@[simp] theorem hf_smul_left (c : K) (x y : Fin a → K) : hf s B (c • x) y = s c * hf s B x y := by
  simp [hf, smul_dotProduct]

@[simp] theorem hf_smul_right (c : K) (x y : Fin a → K) : hf s B x (c • y) = c * hf s B x y := by
  simp [hf, mulVec_smul, dotProduct_smul]

theorem hf_eq_dotL (x y : Fin a → K) : hf s B x y = dotL (cv s x ᵥ* B) y := by
  rw [hf, dotL_apply, dotProduct_mulVec]

theorem cv_single (i : Fin a) : cv s (Pi.single i (1 : K)) = Pi.single i 1 := by
  ext r
  by_cases h : r = i
  · subst h; simp [cv]
  · simp [cv, h]

theorem cv_mulVec (M : Matrix (Fin a) (Fin a) K) (x : Fin a → K) :
    cv s (M *ᵥ x) = M.map s *ᵥ cv s x := by
  funext i; exact RingHom.map_mulVec s M x i

/-- The form of `M` in terms of `(M^σ)ᵀ B M`. -/
theorem hf_mulVec (M : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) :
    hf s B (M *ᵥ x) (M *ᵥ y) = cv s x ⬝ᵥ ((M.map s)ᵀ * B * M) *ᵥ y := by
  rw [hf, cv_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-- A matrix preserving `h` satisfies `(M^σ)ᵀ B M = B`. -/
theorem isometry_of_hf {M : Matrix (Fin a) (Fin a) K}
    (h : ∀ x y, hf s B (M *ᵥ x) (M *ᵥ y) = hf s B x y) : (M.map s)ᵀ * B * M = B := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [hf_mulVec, hf, cv_single] at this
  simpa [single_dotProduct, mulVec_single_one] using this

end Form

/-! ### Hermitian forms -/

section Herm

variable {s : K →+* K} (hss : ∀ c, s (s c) = c) {B : Matrix (Fin a) (Fin a) K}
include hss

theorem cv_cv (x : Fin a → K) : cv s (cv s x) = x := by
  ext i; exact hss (x i)

/-- A Hermitian matrix gives a Hermitian form: `h(y, x) = σ(h(x, y))`. -/
theorem hf_symm (hB : (B.map s)ᵀ = B) (x y : Fin a → K) : hf s B y x = s (hf s B x y) := by
  have h1 : s (hf s B x y) = (s ∘ cv s x) ⬝ᵥ (s ∘ (B *ᵥ y)) := RingHom.map_dotProduct s _ _
  have h2 : s ∘ cv s x = x := funext fun i => hss (x i)
  have h3 : s ∘ (B *ᵥ y) = B.map s *ᵥ cv s y := funext fun i => RingHom.map_mulVec s B y i
  rw [h1, h2, h3, hf]
  conv_lhs => rw [← hB]
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

omit hss in
/-- Some element has nonzero trace `r + σ(r)`, unless `σ` is the identity. -/
theorem exists_trace_ne_zero (hs : ∃ c, s c ≠ c) : ∃ ε, ε + s ε ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hs
  apply hc
  have h2 : (2 : K) = 0 := by have := h 1; rw [map_one] at this; linear_combination this
  have := h c
  linear_combination this - c * h2

/-- Some nonzero element has trace zero: `σ(c) = -c ≠ 0`. -/
theorem exists_skew (hs : ∃ c, s c ≠ c) : ∃ c, c ≠ 0 ∧ s c = -c := by
  obtain ⟨ε, hε⟩ := hs
  refine ⟨ε - s ε, sub_ne_zero.2 (Ne.symm hε), ?_⟩
  rw [map_sub, hss]
  ring

end Herm

/-! ### Unitary transvections -/

/-- **Unitary transvections**: for isotropic `v` and `σ(c) = -c`, the transvection
`x ↦ x + c h(v, x) v` preserves `h`. -/
theorem utransv_isometry {s : K →+* K} (hss : ∀ c, s (s c) = c) {B : Matrix (Fin a) (Fin a) K}
    (hB : (B.map s)ᵀ = B) {v : Fin a → K} (hv : hf s B v v = 0) {c : K} (hc : s c = -c) :
    ((1 + vecMulVec v (c • (cv s v ᵥ* B))).map s)ᵀ * B * (1 + vecMulVec v (c • (cv s v ᵥ* B))) =
      B := by
  refine isometry_of_hf fun x y => ?_
  have hφ : ∀ z, (c • (cv s v ᵥ* B)) ⬝ᵥ z = c * hf s B v z := fun z => by
    rw [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
    rfl
  rw [transv_mulVec, transv_mulVec, hφ, hφ]
  simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, map_mul, hc, hv]
  rw [hf_symm hss hB v x]
  ring

/-! ### The case `SU` -/

/-- **`SU`**: a matrix commuting with `SU_a(K/K₀, B)`, for a Hermitian form with a totally
isotropic subspace of dimension at least `2`, is scalar. -/
theorem su_scalar {σ : K ≃+* K} (hσ : σ ≠ RingEquiv.refl K) (hσσ : σ.trans σ = RingEquiv.refl K)
    {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det) (hB : (B.map σ)ᵀ = B)
    {U : Submodule K (Fin a → K)} (hU : 2 ≤ finrank K U)
    (hUi : ∀ x ∈ U, ∀ y ∈ U, (fun i => (σ : K →+* K) (x i)) ⬝ᵥ B *ᵥ y = 0)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B})
    {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  set s : K →+* K := (σ : K →+* K) with hs_def
  have hss : ∀ c, s (s c) = c := fun c => by
    have := congrArg (fun τ : K ≃+* K => τ c) hσσ
    simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
    exact this
  have hsne : ∃ c, s c ≠ c := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  have hB' : (B.map s)ᵀ = B := hB
  have hUi' : ∀ x ∈ U, ∀ y ∈ U, hf s B x y = 0 := hUi
  have hsymm := hf_symm hss hB'
  -- isotropic vectors are eigenvectors
  have hP : ∀ v, hf s B v v = 0 → ∃ μ : K, C *ᵥ v = μ • v := by
    intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    obtain ⟨c, hc0, hc⟩ := exists_skew hss hsne
    have hvv : (c • (cv s v ᵥ* B)) ⬝ᵥ v = 0 := by
      rw [smul_dotProduct, ← dotProduct_mulVec]
      change c • hf s B v v = 0
      rw [hv, smul_zero]
    have hφ : c • (cv s v ᵥ* B) ≠ 0 := by
      refine smul_ne_zero hc0 fun h0 => hv0 ?_
      have := congrArg (fun r => r ᵥ* B⁻¹) h0
      simp only [vecMul_vecMul, mul_nonsing_inv B hBu, vecMul_one, zero_vecMul] at this
      rw [← cv_cv hss v, this, cv_zero]
    have hmem : transv v _ hvv ∈ T := by
      rw [← SetLike.mem_coe, hT]
      exact ⟨det_transv hvv, utransv_isometry hss hB' hv hc⟩
    exact eig_of_comm hφ (hC _ hmem)
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  refine scalar_of_eig (fun v => hf s B v v = 0) hP U (fun u hu => hUi' u hu u hu) hu₀ hu₀0
    ?_ ?_
  · -- isotropic vectors outside `U` have isotropic neighbours `u + v`, `u ∈ U`
    intro v hv _
    have := finrank_inf_ker U (cv s v ᵥ* B)
    obtain ⟨u, hu, hu0⟩ :=
      exists_ne_zero_of_finrank (W := U ⊓ LinearMap.ker (dotL (cv s v ᵥ* B))) (by omega)
    obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
    have hvu : hf s B v u = 0 := by rw [hf_eq_dotL]; exact huk
    refine ⟨u, huU, hu0, ?_⟩
    simp only [hf_add_left, hf_add_right, hv, hUi' u huU u huU, hvu, hsymm v u, map_zero]
    ring
  · -- the isotropic vectors span
    intro x
    set S := Submodule.span K {v | hf s B v v = 0}
    have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUi' u hu u hu)
    obtain ⟨ε, hε⟩ := exists_trace_ne_zero hsne
    have hδ : s (ε + s ε) = ε + s ε := by rw [map_add, hss, add_comm]
    have hz : ∀ z, hf s B z u₀ ≠ 0 → z ∈ S := by
      intro z hz
      set r := -(hf s B z z * ε / (ε + s ε))
      set t := r / hf s B z u₀
      have hzz : s (hf s B z z) = hf s B z z := by rw [← hsymm]
      have hiso : hf s B (z + t • u₀) (z + t • u₀) = 0 := by
        simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right,
          hUi' u₀ hu₀ u₀ hu₀, hsymm z u₀, mul_zero, add_zero]
        have ht : t * hf s B z u₀ = r := div_mul_cancel₀ r hz
        have hst : s t * s (hf s B z u₀) = s r := by rw [← map_mul, ht]
        have hsr : s r = -(hf s B z z * s ε / (ε + s ε)) := by
          simp only [r, map_neg, map_div₀, map_mul, hzz, hδ]
        have hr : r = -(hf s B z z * ε / (ε + s ε)) := rfl
        have hkey : hf s B z z * s ε / (ε + s ε) + hf s B z z * ε / (ε + s ε) = hf s B z z := by
          field_simp
          ring
        linear_combination hst + ht + hsr + hr - hkey
      have h1 : z + t • u₀ ∈ S := Submodule.subset_span hiso
      have h2 : t • u₀ ∈ S := hUS _ (U.smul_mem t hu₀)
      simpa using S.sub_mem h1 h2
    obtain ⟨j, hj⟩ := exists_dot_ne_zero hBu hu₀0
    have hy : hf s B (Pi.single j 1) u₀ ≠ 0 := by
      rw [hf, cv_single, single_dotProduct, one_mul]
      exact hj
    by_cases hx : hf s B x u₀ = 0
    · have h1 : x + Pi.single j 1 ∈ S := hz _ (by rw [hf_add_left, hx, zero_add]; exact hy)
      simpa using S.sub_mem h1 (hz _ hy)
    · exact hz x hx

end GroupIso.MatrixGroup.LCCent
