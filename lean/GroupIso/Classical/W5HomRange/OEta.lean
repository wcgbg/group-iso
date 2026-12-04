import GroupIso.Classical.W5HomRange.OInd

/-!
# The pairing tensors of an orthogonal frame

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

In the module frames every element acts by `M^{[r]}` with `Mᵀ W M = W` (`W = diag(w)`). The
tensor `η_f = Σ_b f(w_b)⁻¹ e_b ⊗ e_b` (`etaW`, the inverse Gram matrix twisted by `f`) is fixed by
`M^f ⊗ M^f` (`etaW_fixed`). The three insertions `ψ_A x = x ⊗ η`, `ψ_B x = κ₂(η ⊗ x)`,
`ψ_C x = κ₃(η ⊗ x)` intertwine the frame actions when the paired positions carry the same twist
and the source carries the twist of the remaining position (`psiA_equiv`, …). On tuples in the
orthonormal block (`w = 1`) their coordinates are those of `F_A`, `F_B`, `F_C`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section Eta

variable {K : Type} [Field K] {n : ℕ}

/-- `η_f = Σ_b f(w_b)⁻¹ e_b ⊗ e_b`. -/
noncomputable def etaW (f : K →+* K) (w : Fin n → K) : (Fin n → K) ⊗[K] (Fin n → K) :=
  TensorProduct.map (Matrix.toLin' 1) (Matrix.toLin' (diagonal fun b => (f (w b))⁻¹))
    (pairT K n)

theorem etaW_fixed (f g : K →+* K) (hfg : ∀ c, f c = g c) (w : Fin n → K) (hw : ∀ i, w i ≠ 0)
    (M : Matrix (Fin n) (Fin n) K) (hM : Mᵀ * diagonal w * M = diagonal w) :
    TensorProduct.map (Matrix.toLin' (M.map f)) (Matrix.toLin' (M.map g)) (etaW f w) =
      etaW f w := by
  have hMg : M.map g = M.map f := by ext i j; simp [hfg]
  rw [hMg]
  set Mf := M.map f
  set D : Matrix (Fin n) (Fin n) K := diagonal fun b => f (w b)
  set Di : Matrix (Fin n) (Fin n) K := diagonal fun b => (f (w b))⁻¹
  have hfw : ∀ b, f (w b) ≠ 0 := fun b => (map_ne_zero f).2 (hw b)
  have hDDi : D * Di = 1 := by
    simp only [D, Di, diagonal_mul_diagonal]; rw [← diagonal_one]; congr 1; ext b
    exact mul_inv_cancel₀ (hfw b)
  have hDiD : Di * D = 1 := by
    simp only [D, Di, diagonal_mul_diagonal]; rw [← diagonal_one]; congr 1; ext b
    exact inv_mul_cancel₀ (hfw b)
  have hMf : Mfᵀ * D * Mf = D := by
    have := congrArg (fun X => X.map f) hM
    simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero f)] at this
    exact this
  have h1 : (Di * Mfᵀ * D) * Mf = 1 := by
    calc (Di * Mfᵀ * D) * Mf = Di * (Mfᵀ * D * Mf) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMf, hDiD]
  have h2 : Mf * (Di * Mfᵀ * D) = 1 := mul_eq_one_comm.1 h1
  have h3 : Mf * Di * Mfᵀ = Di := by
    calc Mf * Di * Mfᵀ = Mf * (Di * Mfᵀ * D) * Di := by
          simp only [Matrix.mul_assoc, hDDi, Matrix.mul_one]
      _ = Di := by rw [h2, Matrix.one_mul]
  unfold etaW
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.mul_one, map_pairT_eq, map_pairT_eq,
    Matrix.transpose_one, Matrix.mul_one, h3]

theorem cf_tmul_etaW (f : K →+* K) (w : Fin n → K) (a i j l : Fin n) :
    cf i j l (ev (K := K) a ⊗ₜ etaW f w) =
      if i = a ∧ j = l then (f (w j))⁻¹ else 0 := by
  simp only [etaW, map_pairT_eq, Matrix.transpose_one, Matrix.mul_one, TensorProduct.tmul_sum,
    map_sum, cf_tmul, Matrix.mulVec_diagonal]
  simp only [Pi.single_apply]
  by_cases h : i = a <;> by_cases h' : j = l <;> simp [h, h']

theorem cf_kappa₂_etaW (f : K →+* K) (w : Fin n → K) (a i j l : Fin n) :
    cf i j l (kappa₂ (etaW f w ⊗ₜ ev (K := K) a)) =
      if j = a ∧ i = l then (f (w i))⁻¹ else 0 := by
  simp only [etaW, map_pairT_eq, Matrix.transpose_one, Matrix.mul_one, TensorProduct.sum_tmul,
    map_sum, kappa₂, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, TensorProduct.comm_tmul, cf_tmul, Matrix.mulVec_diagonal]
  simp only [Pi.single_apply]
  by_cases h : j = a <;> by_cases h' : i = l <;> simp [h, h']

theorem cf_kappa₃_etaW (f : K →+* K) (w : Fin n → K) (a i j l : Fin n) :
    cf i j l (kappa₃ (etaW f w ⊗ₜ ev (K := K) a)) =
      if l = a ∧ i = j then (f (w i))⁻¹ else 0 := by
  simp only [etaW, map_pairT_eq, Matrix.transpose_one, Matrix.mul_one, TensorProduct.sum_tmul,
    map_sum, kappa₃, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, cf_tmul,
    Matrix.mulVec_diagonal]
  simp only [Pi.single_apply]
  by_cases h : l = a <;> by_cases h' : i = j <;> simp [h, h']

end Eta

end GroupIso.W5HomRange
