import GroupIso.Classical.GLTensor

/-!
# The dual of a tensor module is the tensor module of the flipped shape

Helpers for `glTensorRep_flip_dual` (`StabConj.lean`), the identification `M_n = W_n^*` in the
proof of `family:determinant-transfer`, with the dual matrices of
`def:contragredient-action` (in the dual basis the contragredient action has
matrix `ρ(g)^{-t}`).

* `flipFactor`, `flipComp`: a factor, a component with its dual flags flipped (so that
  `flipShape Z = Z.map flipComp`); flipping does not change dimensions (`compDim_flipComp`,
  `shapeDim_map_flipComp`).
* `factorMat_flip_transpose`, `compMat_flip_transpose`, `shapeMat_flip_transpose`: if
  `M' i * M i = 1` for every `i`, the transpose of the matrix of the flipped shape at `M'` is the
  matrix of the shape at `M`, up to the identification of the index types by `Fin.cast`. For a
  factor this is `(T⁻¹)ᵀᵀ = T` and `T'ᵀ = (T⁻¹)ᵀ` with `T' = T⁻¹`; transposition commutes with
  Kronecker products and block sums.
* `dualFinEquiv`, `dualFinEquiv_comp_toLin'`: in the dual basis of the standard basis, the
  transpose of `v ↦ A' v` is `v ↦ A'ᵀ v`.
* `glTensorRep_flip_dual'`: the statement of `glTensorRep_flip_dual`, with `flipShape Z` written
  `Z.map flipComp`.
-/

namespace GroupIso.Classical.P6Flip

open Matrix

/-- A tensor factor with its dual flag flipped. -/
abbrev flipFactor (f : Factor) : Factor := { f with dual := !f.dual }

/-- A component with every dual flag flipped. -/
def flipComp (c : Component) : Component := c.map flipFactor

/-! ## Dimensions -/

section Dims

variable (d : ℕ → ℕ)

theorem compDim_flipComp (c : Component) : compDim d (flipComp c) = compDim d c := by
  simp only [compDim, flipComp, List.map_map]
  rfl

theorem shapeDim_map_flipComp (Z : TensorShape) :
    shapeDim d (Z.map flipComp) = shapeDim d Z := by
  simp only [shapeDim, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => compDim_flipComp d c

end Dims

/-! ## Transposes of Kronecker products and block sums -/

section Transpose

variable {K : Type*} [CommRing K]

theorem kron_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    (kron A B)ᵀ = kron Aᵀ Bᵀ := by
  simp only [kron, Matrix.transpose_reindex, Matrix.kroneckerMap_transpose]

theorem blockSum_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) : (blockSum A B)ᵀ = blockSum Aᵀ Bᵀ := by
  simp only [blockSum, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]

theorem kron_submatrix_cast {a b b' : ℕ} (h : b' = b) (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) :
    kron A (B.submatrix (Fin.cast h) (Fin.cast h)) =
      (kron A B).submatrix (Fin.cast (congrArg (a * ·) h)) (Fin.cast (congrArg (a * ·) h)) := by
  subst h
  rfl

theorem blockSum_submatrix_cast {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b)
    (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    blockSum (A.submatrix (Fin.cast ha) (Fin.cast ha)) (B.submatrix (Fin.cast hb) (Fin.cast hb)) =
      (blockSum A B).submatrix (Fin.cast (by rw [ha, hb])) (Fin.cast (by rw [ha, hb])) := by
  subst ha hb
  rfl

end Transpose

/-! ## The matrices of the flipped shape -/

section Flip

variable {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ → ℕ)
  (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

/-- The factor matrix of a flipped factor at `M' = M⁻¹`, transposed, is the factor matrix at `M`. -/
theorem factorMat_flip_transpose (hM : ∀ i, M' i * M i = 1) (f : Factor) :
    (factorMat p d M' (flipFactor f))ᵀ = factorMat p d M f := by
  obtain ⟨i, dual, t⟩ := f
  have e : (fun x : K => x ^ p ^ t) = iterateFrobenius K p t :=
    funext fun x => (iterateFrobenius_def p t x).symm
  have h1 : (M' i).map (· ^ (p ^ t)) * (M i).map (· ^ (p ^ t)) = 1 := by
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hM, map_one]
  have h2 : (M i).map (· ^ (p ^ t)) * (M' i).map (· ^ (p ^ t)) = 1 := mul_eq_one_comm.1 h1
  cases dual
  · simp only [factorMat, flipFactor, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
      Matrix.transpose_transpose]
    exact Matrix.inv_eq_left_inv h2
  · simp only [factorMat, flipFactor, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [Matrix.inv_eq_left_inv h1]

/-- The component matrix of a flipped component at `M' = M⁻¹`, transposed, is the component matrix
at `M`, reindexed. -/
theorem compMat_flip_transpose (hM : ∀ i, M' i * M i = 1) (c : Component) :
    (compMat p d M' (flipComp c))ᵀ =
      (compMat p d M c).submatrix (Fin.cast (compDim_flipComp d c))
        (Fin.cast (compDim_flipComp d c)) := by
  induction c with
  | nil =>
    show (1 : Matrix (Fin (compDim d (flipComp []))) (Fin (compDim d (flipComp []))) K)ᵀ =
      (1 : Matrix (Fin (compDim d [])) (Fin (compDim d [])) K).submatrix _ _
    rw [Matrix.transpose_one, Matrix.submatrix_one _ (Fin.cast_injective _)]
  | cons f c ih =>
    show (kron (factorMat p d M' (flipFactor f)) (compMat p d M' (flipComp c)))ᵀ =
      (kron (factorMat p d M f) (compMat p d M c)).submatrix _ _
    rw [kron_transpose, factorMat_flip_transpose p d M M' hM f, ih, kron_submatrix_cast]
    rfl

/-- The tensor module matrix of a flipped shape at `M' = M⁻¹`, transposed, is the tensor module
matrix at `M`, reindexed. -/
theorem shapeMat_flip_transpose (hM : ∀ i, M' i * M i = 1) (Z : TensorShape) :
    (shapeMat p d M' (Z.map flipComp))ᵀ =
      (shapeMat p d M Z).submatrix (Fin.cast (shapeDim_map_flipComp d Z))
        (Fin.cast (shapeDim_map_flipComp d Z)) := by
  induction Z with
  | nil =>
    show (1 : Matrix (Fin (shapeDim d (([] : TensorShape).map flipComp)))
        (Fin (shapeDim d (([] : TensorShape).map flipComp))) K)ᵀ =
      (1 : Matrix (Fin (shapeDim d [])) (Fin (shapeDim d [])) K).submatrix _ _
    rw [Matrix.transpose_one, Matrix.submatrix_one _ (Fin.cast_injective _)]
  | cons c Z ih =>
    show (blockSum (compMat p d M' (flipComp c)) (shapeMat p d M' (Z.map flipComp)))ᵀ =
      (blockSum (compMat p d M c) (shapeMat p d M Z)).submatrix _ _
    rw [blockSum_transpose, compMat_flip_transpose p d M M' hM c, ih, blockSum_submatrix_cast]
    rfl

end Flip

/-! ## Duals in coordinates -/

section DualCoord

variable {F : Type*} [Field F]

/-- The coordinates of a linear form on `F^{N'}` in the dual basis, reindexed by `N' = N`. -/
noncomputable def dualFinEquiv {N' N : ℕ} (h : N' = N) :
    Module.Dual F (Fin N' → F) ≃ₗ[F] (Fin N → F) :=
  (Pi.basisFun F (Fin N')).dualBasis.equivFun ≪≫ₗ LinearEquiv.funCongrLeft F F (finCongr h.symm)

theorem dualFinEquiv_apply {N' N : ℕ} (h : N' = N) (φ : Module.Dual F (Fin N' → F)) (i : Fin N) :
    dualFinEquiv h φ i = φ (Pi.single (Fin.cast h.symm i) 1) := by
  simp [dualFinEquiv, LinearEquiv.funCongrLeft_apply]

/-- In the dual basis, the transpose of `v ↦ A' v` is `v ↦ A'ᵀ v`. -/
theorem dualFinEquiv_comp_toLin' {N' N : ℕ} (h : N' = N) (A' : Matrix (Fin N') (Fin N') F)
    (S : Matrix (Fin N) (Fin N) F) (hA : A'ᵀ = S.submatrix (Fin.cast h) (Fin.cast h))
    (φ : Module.Dual F (Fin N' → F)) :
    dualFinEquiv h (φ ∘ₗ Matrix.toLin' A') = S *ᵥ dualFinEquiv h φ := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA
  funext i
  rw [dualFinEquiv_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  conv_lhs => rw [pi_eq_sum_univ' (A'.col (Fin.cast rfl i)), map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, dualFinEquiv_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.col_apply, ← Matrix.transpose_apply A', hA]
  rfl

end DualCoord

/-! ## The dual of a tensor module -/

section GLDual

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F p]

/-- The statement of `glTensorRep_flip_dual` (`family:determinant-transfer`), with `flipShape Z` written
`Z.map flipComp`: the dual of the tensor module of the flipped shape is `GL(n, K)`-equivariantly
isomorphic, by the coordinates in the dual basis, to the tensor module of shape `Z`. -/
theorem glTensorRep_flip_dual' (n : ℕ) (Z : TensorShape) :
    ∃ e : Module.Dual F (Fin (shapeDim (fun _ => n) (Z.map flipComp)) → F) ≃ₗ[F]
        (Fin (shapeDim (fun _ => n) Z) → F),
      ∀ g, e.toLinearMap ∘ₗ (glTensorRep (K := K) (F := F) p n (Z.map flipComp)).dual g =
        glTensorRep (K := K) (F := F) p n Z g ∘ₗ e.toLinearMap := by
  refine ⟨dualFinEquiv (shapeDim_map_flipComp (fun _ => n) Z), fun g => ?_⟩
  have hM : ∀ _ : ℕ, glToF (K := K) (F := F) n g⁻¹ * glToF n g = 1 := fun _ => by
    rw [← map_mul, inv_mul_cancel, map_one]
  refine LinearMap.ext fun φ => ?_
  exact dualFinEquiv_comp_toLin' _ _ _
    (shapeMat_flip_transpose p (fun _ => n) (fun _ => glToF n g) (fun _ => glToF n g⁻¹) hM Z) φ

end GLDual

end GroupIso.Classical.P6Flip
