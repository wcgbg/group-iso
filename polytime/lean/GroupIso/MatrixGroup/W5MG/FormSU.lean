import GroupIso.MatrixGroup.W5MG.FormBasic

/-!
# Invariant forms of classical groups: `SU` preserves no bilinear form

For `GroupIso.MatrixGroup.LC.classical_form` (`matrix:local-structural-input-its-construction`): a special unitary group
`SU_a(K/K₀, B₀)` whose Hermitian form has a totally isotropic subspace of dimension at least `2`
preserves no nonzero bilinear form (`su_bilin_zero`). So the tests for an invariant quadratic form
with nondegenerate polar form and for an invariant alternating form fail for it.

Proof. If `gᵀ X g = X` on `SU`, then `N = (B₀^σ)⁻¹ X` satisfies `σ(g) N = N g`. For a unitary
transvection `t = 1 + v φᵀ` (`v` isotropic) this gives `N v ∈ K σ(v)` (`semi_eig_of`); the
isotropic vectors span, and `zero_of_semi_eig` gives `N = 0`. The facts about isotropic vectors
(`su_adj`, `su_span`) are those of the proof of `LCCent.su_scalar`.

All proved.
-/

namespace GroupIso.W5MG

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.LCCent

variable {K : Type*} [Field K] {a : ℕ}

section Iso

variable {s : K →+* K} (hss : ∀ c, s (s c) = c) {B : Matrix (Fin a) (Fin a) K}
  (hB : (B.map s)ᵀ = B) {U : Submodule K (Fin a → K)}
  (hUi : ∀ x ∈ U, ∀ y ∈ U, hf s B x y = 0)
include hss hB hUi

/-- Every isotropic `v ∉ U` has a nonzero `u ∈ U` with `u + v` isotropic. -/
theorem su_adj (hU : 2 ≤ finrank K U) (v : Fin a → K) (hv : hf s B v v = 0) :
    ∃ u ∈ U, u ≠ 0 ∧ hf s B (u + v) (u + v) = 0 := by
  have hsymm := hf_symm hss hB
  have := finrank_inf_ker U (cv s v ᵥ* B)
  obtain ⟨u, hu, hu0⟩ :=
    exists_ne_zero_of_finrank (W := U ⊓ LinearMap.ker (dotL (cv s v ᵥ* B))) (by omega)
  obtain ⟨huU, huk⟩ := Submodule.mem_inf.1 hu
  have hvu : hf s B v u = 0 := by rw [hf_eq_dotL]; exact huk
  refine ⟨u, huU, hu0, ?_⟩
  simp only [hf_add_left, hf_add_right, hv, hUi u huU u huU, hvu, hsymm v u, map_zero]
  ring

/-- The isotropic vectors span `K^a` (for a nondegenerate Hermitian form, `σ ≠ 1`, and a nonzero
totally isotropic `U`). -/
theorem su_span (hBu : IsUnit B.det) (hsne : ∃ c, s c ≠ c) {u₀ : Fin a → K} (hu₀ : u₀ ∈ U)
    (hu₀0 : u₀ ≠ 0) (x : Fin a → K) : x ∈ Submodule.span K {v | hf s B v v = 0} := by
  have hsymm := hf_symm hss hB
  set S := Submodule.span K {v | hf s B v v = 0}
  have hUS : ∀ u ∈ U, u ∈ S := fun u hu => Submodule.subset_span (hUi u hu u hu)
  obtain ⟨ε, hε⟩ := exists_trace_ne_zero hsne
  have hδ : s (ε + s ε) = ε + s ε := by rw [map_add, hss, add_comm]
  have hz : ∀ z, hf s B z u₀ ≠ 0 → z ∈ S := by
    intro z hz
    set r := -(hf s B z z * ε / (ε + s ε))
    set t := r / hf s B z u₀
    have hzz : s (hf s B z z) = hf s B z z := by rw [← hsymm]
    have hiso : hf s B (z + t • u₀) (z + t • u₀) = 0 := by
      simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right,
        hUi u₀ hu₀ u₀ hu₀, hsymm z u₀, mul_zero, add_zero]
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

end Iso

/-- **`SU` preserves no nonzero bilinear form** (used at `matrix:local-structural-input-its-construction` to rule out the
orthogonal and symplectic types for a unitary group): if `gᵀ X g = X` for every `g` in
`SU_a(K/K₀, B₀)`, with a totally isotropic subspace of dimension at least `2`, then `X = 0`. -/
theorem su_bilin_zero {σ : K ≃+* K} (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : σ.trans σ = RingEquiv.refl K) {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det)
    (hB : (B.map σ)ᵀ = B) {U : Submodule K (Fin a → K)} (hU : 2 ≤ finrank K U)
    (hUi : ∀ x ∈ U, ∀ y ∈ U, (fun i => (σ : K →+* K) (x i)) ⬝ᵥ B *ᵥ y = 0)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B})
    {X : Matrix (Fin a) (Fin a) K} (hX : T ≤ formStab (RingHom.id K) X) : X = 0 := by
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
  have hmemT : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
      ((g : Matrix (Fin a) (Fin a) K).map s)ᵀ * B * g = B := fun g hg => by
    rw [← SetLike.mem_coe, hT] at hg; exact hg
  have hmapmap : ∀ M : Matrix (Fin a) (Fin a) K, (M.map s).map s = M := fun M => by
    ext i j; simp [hss]
  set σB := B.map s with hσB
  have hσBu : IsUnit σB.det := by
    have h := RingHom.map_det s B
    rw [RingHom.mapMatrix_apply] at h
    rw [hσB, ← h]
    exact hBu.map s
  -- `σ(g)` is an isometry of `B^σ`
  have hσT : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K)ᵀ * σB *
      (g : Matrix (Fin a) (Fin a) K).map s = σB := fun g hg => by
    have h := congrArg (fun M => M.map s) (hmemT g hg).2
    simp only [Matrix.map_mul, transpose_map, hmapmap] at h
    exact h
  set N := σB⁻¹ * X with hN
  have hσBN : σB * N = X := by rw [hN, ← Matrix.mul_assoc, mul_nonsing_inv _ hσBu, Matrix.one_mul]
  -- `N` intertwines `g` and `σ(g)`
  have hint : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K).map s * N =
      N * (g : Matrix (Fin a) (Fin a) K) := by
    intro g hg
    have hXg : (g : Matrix (Fin a) (Fin a) K)ᵀ * X * g = X := by
      have := mem_formStab.1 (hX hg)
      rwa [map_id_mat] at this
    have hL : IsUnit ((g : Matrix (Fin a) (Fin a) K)ᵀ * σB).det := by
      rw [det_mul, det_transpose]
      exact (Matrix.isUnits_det_units g).mul hσBu
    refine cancel_left hL ?_
    calc (g : Matrix (Fin a) (Fin a) K)ᵀ * σB * ((g : Matrix (Fin a) (Fin a) K).map s * N) =
          ((g : Matrix (Fin a) (Fin a) K)ᵀ * σB * (g : Matrix (Fin a) (Fin a) K).map s) * N := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hσT g hg, hσBN]
      _ = (g : Matrix (Fin a) (Fin a) K)ᵀ * (σB * N) * g := by rw [hσBN, hXg]
      _ = (g : Matrix (Fin a) (Fin a) K)ᵀ * σB * (N * (g : Matrix (Fin a) (Fin a) K)) := by
          simp only [Matrix.mul_assoc]
  -- isotropic vectors are semilinear eigenvectors
  have hP : ∀ v, hf s B v v = 0 → ∃ μ : K, N *ᵥ v = μ • cv s v := by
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
    exact semi_eig_of s hφ (hint _ hmem)
  obtain ⟨u₀, hu₀, hu₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  have hN0 : N = 0 := zero_of_semi_eig hss hsne (fun v => hf s B v v = 0) hP U hU
    (fun u hu => hUi' u hu u hu)
    (fun v hv _ => su_adj hss hB' hUi' hU v hv)
    (su_span hss hB' hUi' hBu hsne hu₀ hu₀0)
  rw [← hσBN, hN0, Matrix.mul_zero]

end GroupIso.W5MG
