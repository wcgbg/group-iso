import GroupIso.W4DMisc.InterAlg
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The action of `(g₁, g₂)` on `Z = W₁ ⊗ W₂^*`

For the tensor shape `[[W₁, W₂^*]]` of `qInst` (`transport:intersection`), a matrix `X : W₂ → W₁` is
the vector `vecZ X` of `Z`, and `L_{(g₁, g₂)}(X) = g₁ X g₂⁻¹` (`shapeMat_vecZ`). The listed vector
`vecL p a X` decodes to `vecZ` of the decoded matrix (`decVec_vecL`).
-/

namespace GroupIso.W4DMisc

open Matrix GroupIso.Deg2.Alg2.FpA

variable {K : Type*} [Field K]

/-- A matrix as a vector indexed by `Fin (a * b)`, row by row. -/
def vecR {a b : ℕ} (X : Matrix (Fin a) (Fin b) K) : Fin (a * b) → K :=
  fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem kron_mulVec_vecR {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (C : Matrix (Fin b) (Fin b) K)
    (X : Matrix (Fin a) (Fin b) K) : kron A C *ᵥ vecR X = vecR (A * X * Cᵀ) := by
  have h1 : vecR X = vec Xᵀ ∘ finProdFinEquiv.symm := by
    funext k; rfl
  have h2 := kronecker_mulVec_vec C Xᵀ A
  have h3 : kron A C *ᵥ (vec Xᵀ ∘ finProdFinEquiv.symm) =
      ((kroneckerMap (· * ·) A C) *ᵥ vec Xᵀ) ∘ finProdFinEquiv.symm := by
    simp only [kron, reindex_apply]
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  rw [h1, h3, h2]
  funext k
  simp only [Function.comp_apply, vecR, vec, transpose_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A matrix with columns indexed by `Fin b`, seen with columns indexed by `Fin (b * 1)`. -/
def padR {a b : ℕ} (X : Matrix (Fin a) (Fin b) K) : Matrix (Fin a) (Fin (b * 1)) K :=
  fun i j => X i (finProdFinEquiv.symm j).1

theorem padR_mul_kron_one {a b : ℕ} (X : Matrix (Fin a) (Fin b) K) (C : Matrix (Fin b) (Fin b) K) :
    padR X * (kron C (1 : Matrix (Fin 1) (Fin 1) K))ᵀ = padR (X * Cᵀ) := by
  ext i j
  simp only [padR, Matrix.mul_apply, transpose_apply, kron, reindex_apply, submatrix_apply,
    kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∀ x y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) K) x y = 1 := fun x y => by
    rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y, one_apply_eq]
  rw [h1, mul_one]

/-- The vector of `Z = W₁ ⊗ W₂^*` of a matrix `X : W₂ → W₁`. -/
def vecZ {a b : ℕ} (X : Matrix (Fin a) (Fin b) K) : Fin (a * (b * 1) + 0) → K :=
  fun k => vecR (padR X) (Fin.cast (Nat.add_zero _) k)

theorem mul_padR {a b c : ℕ} (A : Matrix (Fin c) (Fin a) K) (X : Matrix (Fin a) (Fin b) K) :
    A * padR X = padR (A * X) := by
  ext i j
  simp [padR, Matrix.mul_apply]

omit [Field K] in
theorem vecZ_injective {a b : ℕ} : Function.Injective (vecZ (K := K) (a := a) (b := b)) := by
  intro X Y h
  ext i j
  have := congrFun h (Fin.cast (Nat.add_zero _).symm
    (finProdFinEquiv (i, finProdFinEquiv (j, (0 : Fin 1)))))
  simpa [vecZ, vecR, padR] using this

theorem blockSum_zero_mulVec {N : ℕ} (C : Matrix (Fin N) (Fin N) K) (v : Fin (N + 0) → K) :
    blockSum C (1 : Matrix (Fin 0) (Fin 0) K) *ᵥ v =
      fun k => (C *ᵥ (fun l => v (Fin.cast (by simp) l))) (Fin.cast (by simp) k) := by
  funext k
  simp only [blockSum, reindex_apply, mulVec, dotProduct, submatrix_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Equiv.symm_apply_apply]
  have hk : finSumFinEquiv.symm k = Sum.inl (Fin.cast (Nat.add_zero _) k) := by
    rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; ext; simp
  rw [hk]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [fromBlocks_apply₁₁]
  congr 2

/-- **`L_{(g₁, g₂)}(X) = g₁ X g₂⁻¹`** on `Z = W₁ ⊗ W₂^*`. -/
theorem shapeMat_vecZ {p : ℕ} {d : ℕ → ℕ}
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (X : Matrix (Fin (d 0)) (Fin (d 1)) K) :
    shapeMat p d M [[⟨0, false, 0⟩, ⟨1, true, 0⟩]] *ᵥ vecZ X = vecZ (M 0 * X * (M 1)⁻¹) := by
  have hf0 : factorMat p d M ⟨0, false, 0⟩ = M 0 := by
    simp [factorMat]
  have hf1 : factorMat p d M ⟨1, true, 0⟩ = ((M 1)⁻¹)ᵀ := by
    simp [factorMat]
  show blockSum (kron (factorMat p d M ⟨0, false, 0⟩) (kron (factorMat p d M ⟨1, true, 0⟩) 1))
    1 *ᵥ vecZ X = _
  rw [blockSum_zero_mulVec, hf0, hf1]
  funext k
  have h1 : (fun l => vecZ X (Fin.cast (by simp) l)) = vecR (padR X) := by
    funext l; simp [vecZ]
  rw [h1, kron_mulVec_vecR, Matrix.mul_assoc, padR_mul_kron_one, transpose_transpose, mul_padR,
    ← Matrix.mul_assoc]
  rfl

/-- The listed vector of a matrix decodes to `vecZ`. -/
theorem decVec_vecL {p : ℕ} [Fact p.Prime] {a : ℕ} (X : FMat) :
    decVec (decFp p) (a * (a * 1) + 0) (vecL p a X) = vecZ (decMat (decFp p) a a X) := by
  funext k
  have hk : (k : ℕ) < a * a := by have := k.2; simpa using this
  simp only [decVec, vecL, vecZ, vecR, padR]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
    decFp_singleton, cast_md]
  simp only [decMat, finProdFinEquiv_symm_apply, Fin.val_cast, Fin.divNat, Fin.modNat]
  simp [elt, decFp]

end GroupIso.W4DMisc
