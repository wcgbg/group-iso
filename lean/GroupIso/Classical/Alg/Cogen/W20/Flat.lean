import GroupIso.Prelim.TensorModule

/-!
# The coordinates of a single square component

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`), namespace
`GroupIso.W20CogenSL`. The module of a shape with one component of degree two over a factor of
dimension `d` is `R^{d (d 1) + 0}`, with `g` acting by `blockSum (kron A (kron B 1)) (·)`. It is
`Mat(d, R)` with `X ↦ A X Bᵀ` through `flat` (`flat_mulVec`).

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open Matrix

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The decoding of the coordinates `Fin (d (d 1) + 0)` of a square component. -/
def decF (k : Fin (d * (d * 1) + 0)) : Fin d × Fin d :=
  ((finProdFinEquiv.symm (k : Fin (d * (d * 1)))).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm (k : Fin (d * (d * 1)))).2).1)

/-- The encoding. -/
def encF (ij : Fin d × Fin d) : Fin (d * (d * 1) + 0) :=
  finProdFinEquiv (ij.1, finProdFinEquiv (ij.2, 0))

theorem decF_encF (ij : Fin d × Fin d) : decF (encF ij) = ij := by
  simp [decF, encF]

theorem encF_decF (k : Fin (d * (d * 1) + 0)) : encF (decF k) = k := by
  simp only [decF, encF]
  have h0 : (finProdFinEquiv.symm (finProdFinEquiv.symm (k : Fin (d * (d * 1)))).2).2 =
      (0 : Fin 1) := Subsingleton.elim _ _
  rw [← h0, Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The decoding as an equivalence. -/
def decE : Fin (d * (d * 1) + 0) ≃ Fin d × Fin d where
  toFun := decF
  invFun := encF
  left_inv := encF_decF
  right_inv := decF_encF

/-- **The flattening** `Mat(d, R) ≃ R^{d (d 1) + 0}`. -/
def flat : Matrix (Fin d) (Fin d) R ≃+ (Fin (d * (d * 1) + 0) → R) where
  toFun X k := X (decF k).1 (decF k).2
  invFun v i j := v (encF (i, j))
  left_inv X := by ext i j; simp [decF_encF]
  right_inv v := by funext k; simp [encF_decF]
  map_add' X Y := by funext k; simp

theorem flat_apply (X : Matrix (Fin d) (Fin d) R) (k : Fin (d * (d * 1) + 0)) :
    flat X k = X (decF k).1 (decF k).2 := rfl

theorem flat_symm_apply (v : Fin (d * (d * 1) + 0) → R) (i j : Fin d) :
    flat.symm v i j = v (encF (i, j)) := rfl

theorem blockSum_zero_apply (A : Matrix (Fin (d * (d * 1))) (Fin (d * (d * 1))) R)
    (Z : Matrix (Fin 0) (Fin 0) R) (k l : Fin (d * (d * 1) + 0)) :
    blockSum A Z k l = A k l := by
  have hk : k = finSumFinEquiv (Sum.inl (k : Fin (d * (d * 1)))) := by
    rw [finSumFinEquiv_apply_left]; rfl
  have hl : l = finSumFinEquiv (Sum.inl (l : Fin (d * (d * 1)))) := by
    rw [finSumFinEquiv_apply_left]; rfl
  rw [hk, hl]
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁]
  rfl

/-- **The action on a square component is `X ↦ A X Bᵀ`.** -/
theorem flat_mulVec (A B : Matrix (Fin d) (Fin d) R) (Z : Matrix (Fin 0) (Fin 0) R)
    (X : Matrix (Fin d) (Fin d) R) :
    blockSum (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) R))) Z *ᵥ flat X =
      flat (A * X * Bᵀ) := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := decE.symm.surjective k
  simp only [Matrix.mulVec, dotProduct, blockSum_zero_apply]
  rw [← decE.symm.sum_comp]
  change ∑ x : Fin d × Fin d, kron A (kron B 1) (encF (i, j)) (encF x) * flat X (encF x) =
    flat (A * X * Bᵀ) (encF (i, j))
  simp only [flat_apply, decF_encF]
  simp only [encF, kron, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end GroupIso.W20CogenSL
