import GroupIso.Classical.W4SqR.USquare

/-!
# Hyperbolic coordinates for a Hermitian form in odd characteristic

`exists_uCoords_odd`: a nondegenerate `σ`-Hermitian Gram matrix `H` on `K^n` over a finite field
of odd characteristic has hyperbolic coordinates `V = E ⊕ E' ⊕ Z` (`W4SqR.UCoords σ H m r`, any
`2m + r = n`): `E`, `E'` totally isotropic and in duality, `Z` orthogonal to both with the standard
form. This is the odd-characteristic counterpart of `W4SqR.exists_uCoords` (characteristic 2).
From an orthonormal basis (`P6bDerTr.unit_frame`) and an element `x` of norm `x σ(x) = -1`
(`P6bDerTr.exists_norm_eq`), the vectors `e + x e'` and `(e - x e') / 2` span a hyperbolic plane
for orthonormal `e`, `e'`.

Used for the comparison of the cubic products of `SU_n` and `SL_n` (`USpan.lean`; `cubic:highest-weight-setup`, `cubic:finite-restriction`). All proved.
-/

namespace GroupIso.W13Ax

open GroupIso.Classical GroupIso.W4SqR Matrix

variable {K : Type} [Field K] {n m r : ℕ}

/-- **Hyperbolic coordinates exist** for a nondegenerate `σ`-Hermitian form over a finite field in
which `2 ≠ 0`, with `n = 2m + r`. -/
theorem exists_uCoords_odd [Fintype K] (h2 : (2 : K) ≠ 0) {σ : K ≃+* K}
    {H : Matrix (Fin n) (Fin n) K} (hV : (ClForm.unitary σ H).Valid) (hmr : 2 * m + r = n) :
    Nonempty (UCoords σ H m r) := by
  classical
  obtain ⟨P, hP⟩ := P6bDerTr.unit_frame σ H hV
  obtain ⟨hσ1, hσ2, -, -⟩ := hV
  obtain ⟨x, hx⟩ := P6bDerTr.exists_norm_eq σ hσ1 hσ2 (c := -1) (neg_ne_zero.2 one_ne_zero)
    (by rw [map_neg, map_one])
  have hx' : σ x * x = -1 := by rw [mul_comm]; exact hx
  have hσ2' : σ 2⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  set Pm : Matrix (Fin n) (Fin n) K := ((P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set R : Matrix (Fin n) (Fin n) K := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hPR : Pm * R = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hRP : R * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hP' : ct σ Pm * H * Pm = 1 := hP
  have hHR : H = ct σ R * R := by
    calc H = ct σ (Pm * R) * H * (Pm * R) := by rw [hPR, ct_one, Matrix.one_mul, Matrix.mul_one]
      _ = ct σ R * (ct σ Pm * H * Pm) * R := by rw [ct_mul]; simp only [Matrix.mul_assoc]
      _ = ct σ R * R := by rw [hP', Matrix.mul_one]
  let e : ((Fin m × Fin 2) ⊕ Fin r) ≃ Fin n :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let ca : Fin 2 → K := ![1, x]
  let cb : Fin 2 → K := ![2⁻¹, -(2⁻¹ * x)]
  let pa : Fin 2 → K := ![2⁻¹, -(2⁻¹ * σ x)]
  let pb : Fin 2 → K := ![1, σ x]
  refine ⟨⟨Pm * (colM ca).submatrix e.symm id, (colM pa)ᵀ.submatrix id e.symm * R,
    Pm * (colM cb).submatrix e.symm id, (colM pb)ᵀ.submatrix id e.symm * R,
    Pm * zCol.submatrix e.symm id, zColᵀ.submatrix id e.symm * R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩⟩
  · rw [reidx_mul e Pm R hRP, colM_mul]
    convert one_smul K (1 : Matrix (Fin m) (Fin m) K) using 2
    simp only [pa, ca, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination (-1 : K) * hx'
  · rw [reidx_mul e Pm R hRP, colM_mul]
    convert one_smul K (1 : Matrix (Fin m) (Fin m) K) using 2
    simp only [pb, cb, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination (-1 : K) * hx'
  · rw [reidx_mul e Pm R hRP, zCol_mul_zCol]
  · rw [reidx_mul e Pm R hRP, colM_mul]
    convert zero_smul K (1 : Matrix (Fin m) (Fin m) K) using 2
    simp only [pa, cb, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination hx'
  · rw [reidx_mul e Pm R hRP, colM_mul]
    convert zero_smul K (1 : Matrix (Fin m) (Fin m) K) using 2
    simp only [pb, ca, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hx'
  · rw [reidx_mul e Pm R hRP, colM_mul_zCol]
  · rw [reidx_mul e Pm R hRP, zCol_mul_colM]
  · rw [reidx_mul e Pm R hRP, colM_mul_zCol]
  · rw [reidx_mul e Pm R hRP, zCol_mul_colM]
  · rw [reidx_mul' e Pm R, reidx_mul' e Pm R, reidx_mul' e Pm R, sub3,
      colM_sum ca pa cb pb, Matrix.submatrix_one_equiv, Matrix.mul_one, hPR]
    intro t t'
    fin_cases t <;> fin_cases t' <;> simp [ca, pa, cb, pb] <;> field_simp <;>
      first | ring1 | linear_combination (-1 : K) * hx | linear_combination hx |
        linear_combination (-2 : K) * hx
  · rw [ct_reidx, ct_reidx, ct_reidx]
    simp only [← Matrix.mul_assoc, sub_mul_sub_l]
    rw [sub3, ct_colMT, ct_colMT, ct_zColT, colM_sum, Matrix.submatrix_one_equiv, Matrix.mul_one,
      hHR]
    intro t t'
    fin_cases t <;> fin_cases t' <;> simp [pa, pb, hσ2, hσ2'] <;> field_simp <;>
      first | ring1 | linear_combination (-1 : K) * hx | linear_combination hx |
        linear_combination (-2 : K) * hx

end GroupIso.W13Ax
