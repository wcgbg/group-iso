import GroupIso.MTC.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The augmented equivalence as a corner isomorphism: block computations

`linear:framework-reduction`. For `C_i = diag(A_i, B_i)`, the algebra `𝓔` of pairs `(U, V)` of
`2n × 2n` matrices with `U C = C V` for every `C ∈ {C_i, C_iᵗ}` is `FAlg C` (eq. (4.2) for the
tuple `C`). For the idempotent `e = (diag(1, 0), diag(1, 0))`, the elements of `e 𝓔 e'`
(`e' = 1 - e`) are the pairs `(diag-corner L, diag-corner R)` with `L B_i = A_i R` and
`L B_iᵗ = A_iᵗ R`, and such a pair is invertible exactly when it has a two-sided inverse in the
opposite corner.

* `blk P Q R S`: the `(n + n) × (n + n)` matrix with blocks `P, Q, R, S`; `tr M`: the top right
  block.
* `augEquiv_of_pair`: a corner pair `u ∈ e 𝓔 e'`, `v ∈ e' 𝓔 e` with `u v = e`, `v u = e'` gives
  invertible `L = tr u.1`, `R = tr u.2` solving the augmented equivalence (main.tex (4.1)).
* `pair_of_congruent`: a congruence `A_i = G B_i Gᵗ` gives such a pair, from
  `(L, R) = (G, G^{-t})` (`linear:framework-reduction`).
-/

namespace GroupIso.W6MTC

open GroupIso.MTC Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The reindexing `Fin n ⊕ Fin n ≃ Fin (n + n)` of square matrices, as an algebra
isomorphism. -/
abbrev rho : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K ≃ₐ[K] Matrix (Fin (n + n)) (Fin (n + n)) K :=
  Matrix.reindexAlgEquiv K K finSumFinEquiv

/-- The block matrix `[[P, Q], [R, S]]` of size `n + n`. -/
def blk (P Q R S : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + n)) (Fin (n + n)) K :=
  rho (fromBlocks P Q R S)

/-- The top left block. -/
def tl (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : Matrix (Fin n) (Fin n) K :=
  fun r c => M (Fin.castAdd n r) (Fin.castAdd n c)

/-- The top right block. -/
def tr (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : Matrix (Fin n) (Fin n) K :=
  fun r c => M (Fin.castAdd n r) (Fin.natAdd n c)

/-- The bottom left block. -/
def bl (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : Matrix (Fin n) (Fin n) K :=
  fun r c => M (Fin.natAdd n r) (Fin.castAdd n c)

/-- The bottom right block. -/
def br (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : Matrix (Fin n) (Fin n) K :=
  fun r c => M (Fin.natAdd n r) (Fin.natAdd n c)

theorem blk_apply (P Q R S : Matrix (Fin n) (Fin n) K) (r c : Fin (n + n)) :
    blk P Q R S r c = fromBlocks P Q R S (finSumFinEquiv.symm r) (finSumFinEquiv.symm c) := rfl

theorem blk_apply_cc (P Q R S : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    blk P Q R S (Fin.castAdd n r) (Fin.castAdd n c) = P r c := by
  rw [blk_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁]

theorem blk_apply_cn (P Q R S : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    blk P Q R S (Fin.castAdd n r) (Fin.natAdd n c) = Q r c := by
  rw [blk_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₁₂]

theorem blk_apply_nc (P Q R S : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    blk P Q R S (Fin.natAdd n r) (Fin.castAdd n c) = R r c := by
  rw [blk_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₁]

theorem blk_apply_nn (P Q R S : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    blk P Q R S (Fin.natAdd n r) (Fin.natAdd n c) = S r c := by
  rw [blk_apply, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂]

theorem eq_blk (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : M = blk (tl M) (tr M) (bl M) (br M) := by
  ext r c
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · rw [blk_apply_cc]; rfl
  · rw [blk_apply_cn]; rfl
  · rw [blk_apply_nc]; rfl
  · rw [blk_apply_nn]; rfl

theorem blk_mul (P Q R S P' Q' R' S' : Matrix (Fin n) (Fin n) K) :
    blk P Q R S * blk P' Q' R' S' =
      blk (P * P' + Q * R') (P * Q' + Q * S') (R * P' + S * R') (R * Q' + S * S') := by
  rw [blk, blk, ← map_mul, fromBlocks_multiply]
  rfl

theorem blk_transpose (P Q R S : Matrix (Fin n) (Fin n) K) :
    (blk P Q R S)ᵀ = blk Pᵀ Rᵀ Qᵀ Sᵀ := by
  simp only [blk, coe_reindexAlgEquiv, transpose_reindex, fromBlocks_transpose]

theorem blk_one : blk (1 : Matrix (Fin n) (Fin n) K) 0 0 1 = 1 := by
  rw [blk, fromBlocks_one, map_one]

theorem blk_inj {P Q R S P' Q' R' S' : Matrix (Fin n) (Fin n) K} :
    blk P Q R S = blk P' Q' R' S' ↔ P = P' ∧ Q = Q' ∧ R = R' ∧ S = S' := by
  rw [blk, blk, (rho (K := K) (n := n)).injective.eq_iff, fromBlocks_inj]

theorem tr_blk (P Q R S : Matrix (Fin n) (Fin n) K) : tr (blk P Q R S) = Q := by
  ext r c; exact blk_apply_cn P Q R S r c

theorem bl_blk (P Q R S : Matrix (Fin n) (Fin n) K) : bl (blk P Q R S) = R := by
  ext r c; exact blk_apply_nc P Q R S r c

theorem one_sub_blk : (1 : Matrix (Fin (n + n)) (Fin (n + n)) K) - blk 1 0 0 0 = blk 0 0 0 1 := by
  rw [← blk_one, blk, blk, blk, ← map_sub]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-! ### The corner pair -/

variable {ι : Type*} (A B : ι → Matrix (Fin n) (Fin n) K)

/-- The tuple `C_i = diag(A_i, B_i)`. -/
def hatC : ι → Matrix (Fin (n + n)) (Fin (n + n)) K := fun i => blk (A i) 0 0 (B i)

/-- The idempotent `e = (diag(1, 0), diag(1, 0))` of `𝓔`. -/
def eE : E (n + n) K := (blk 1 0 0 0, blk 1 0 0 0)

theorem one_sub_eE : (1 : E (n + n) K) - eE = (blk 0 0 0 1, blk 0 0 0 1) := by
  refine Prod.ext ?_ ?_ <;> exact one_sub_blk

theorem eE_mem : (eE : E (n + n) K) ∈ FAlg (hatC A B) := by
  intro i
  simp only [eE, hatC, blk_transpose, blk_mul, transpose_zero]
  simp

/-- A matrix fixed by `e · e'` lies in the top right block. -/
theorem eq_of_corner {M : Matrix (Fin (n + n)) (Fin (n + n)) K}
    (h : blk 1 0 0 0 * M * blk 0 0 0 1 = M) : M = blk 0 (tr M) 0 0 := by
  conv_lhs => rw [← h]
  rw [eq_blk M]
  simp only [blk_mul, tr_blk]
  simp

/-- A matrix fixed by `e' · e` lies in the bottom left block. -/
theorem eq_of_corner' {M : Matrix (Fin (n + n)) (Fin (n + n)) K}
    (h : blk 0 0 0 1 * M * blk 1 0 0 0 = M) : M = blk 0 0 (bl M) 0 := by
  conv_lhs => rw [← h]
  rw [eq_blk M]
  simp only [blk_mul, bl_blk]
  simp

variable {A B}

/-- **A corner pair gives the augmented equivalence** (`linear:framework-reduction`): for `u ∈ e 𝓔 e'`,
`v ∈ e' 𝓔 e` with `u v = e` and `v u = e'`, the top right blocks `L = tr u.1`, `R = tr u.2` are
invertible and `L B_i = A_i R`, `L B_iᵗ = A_iᵗ R`. -/
theorem augEquiv_of_pair {u v : E (n + n) K} (hu : u ∈ FAlg (hatC A B))
    (huc : eE * u * (1 - eE) = u) (hvc : (1 - eE) * v * eE = v) (huv : u * v = eE)
    (hvu : v * u = 1 - eE) :
    IsUnit (tr u.1) ∧ IsUnit (tr u.2) ∧
      ∀ i, tr u.1 * B i = A i * tr u.2 ∧ tr u.1 * (B i)ᵀ = (A i)ᵀ * tr u.2 := by
  rw [one_sub_eE] at huc hvc hvu
  have hu1 := eq_of_corner (congrArg Prod.fst huc)
  have hu2 := eq_of_corner (congrArg Prod.snd huc)
  have hv1 := eq_of_corner' (congrArg Prod.fst hvc)
  have hv2 := eq_of_corner' (congrArg Prod.snd hvc)
  have e1 := congrArg Prod.fst huv
  have e2 := congrArg Prod.snd huv
  have e3 := congrArg Prod.fst hvu
  have e4 := congrArg Prod.snd hvu
  simp only [Prod.fst_mul, Prod.snd_mul, eE] at e1 e2 e3 e4
  rw [hu1, hv1, blk_mul, blk_inj] at e1 e3
  rw [hu2, hv2, blk_mul, blk_inj] at e2 e4
  simp only [zero_mul, mul_zero, add_zero, zero_add] at e1 e2 e3 e4
  refine ⟨⟨⟨_, _, e1.1, mul_eq_one_comm.1 e1.1⟩, rfl⟩, ⟨⟨_, _, e2.1, mul_eq_one_comm.1 e2.1⟩, rfl⟩,
    fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hu i
  rw [hu1, hu2, hatC, blk_mul, blk_mul, blk_inj] at h1
  rw [hu1, hu2, hatC, blk_transpose, blk_mul, blk_mul, blk_inj] at h2
  simp only [zero_mul, mul_zero, add_zero, zero_add, transpose_zero] at h1 h2
  exact ⟨h1.2.1, h2.2.1⟩

/-- **A congruence gives a corner pair** (`linear:framework-reduction`): if `A_i = G B_i Gᵗ`, then
`u = (corner G, corner G^{-t})` and `v = (corner' G⁻¹, corner' Gᵗ)` form a corner pair. -/
theorem pair_of_congruent {G : GL (Fin n) K} (hG : ∀ i, A i = (G : Matrix _ _ K) * B i * (G : Matrix _ _ K)ᵀ) :
    ∃ u v : E (n + n) K, u ∈ FAlg (hatC A B) ∧ v ∈ FAlg (hatC A B) ∧
      eE * u * (1 - eE) = u ∧ (1 - eE) * v * eE = v ∧ u * v = eE ∧ v * u = 1 - eE := by
  set g : Matrix (Fin n) (Fin n) K := (G : Matrix (Fin n) (Fin n) K) with hg
  set gi : Matrix (Fin n) (Fin n) K := ((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hggi : g * gi = 1 := GL_mul_inv G
  have hgig : gi * g = 1 := GL_inv_mul G
  have hT1 : gᵀ * giᵀ = 1 := by rw [← transpose_mul, hgig, transpose_one]
  have hT2 : giᵀ * gᵀ = 1 := by rw [← transpose_mul, hggi, transpose_one]
  refine ⟨(blk 0 g 0 0, blk 0 giᵀ 0 0), (blk 0 0 gi 0, blk 0 0 gᵀ 0), fun i => ?_, fun i => ?_,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := augEquiv_of_congruent hG i
    simp only [hatC, blk_transpose, blk_mul, transpose_zero, zero_mul, mul_zero, add_zero,
      zero_add]
    exact ⟨by rw [e1], by rw [e2]⟩
  · simp only [hatC, blk_transpose, blk_mul, transpose_zero, zero_mul, mul_zero, add_zero,
      zero_add]
    refine ⟨?_, ?_⟩
    · rw [hG i]
      congr 1
      calc gi * (g * B i * gᵀ) = (gi * g) * B i * gᵀ := by simp only [mul_assoc]
        _ = B i * gᵀ := by rw [hgig, one_mul]
    · rw [hG i]
      congr 1
      calc gi * (g * B i * gᵀ)ᵀ = (gi * g) * (B i)ᵀ * gᵀ := by
            simp only [transpose_mul, transpose_transpose, mul_assoc]
        _ = (B i)ᵀ * gᵀ := by rw [hgig, one_mul]
  · rw [one_sub_eE]
    refine Prod.ext ?_ ?_ <;> simp [eE, blk_mul]
  · rw [one_sub_eE]
    refine Prod.ext ?_ ?_ <;> simp [eE, blk_mul]
  · refine Prod.ext ?_ ?_ <;> simp [eE, blk_mul, hggi, hT2]
  · rw [one_sub_eE]
    refine Prod.ext ?_ ?_ <;> simp [blk_mul, hgig, hT1]

end GroupIso.W6MTC
