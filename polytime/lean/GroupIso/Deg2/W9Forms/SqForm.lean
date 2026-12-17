import GroupIso.Deg2.W5Cl.Embed
import GroupIso.Deg2.W9Forms.Quad

/-!
# Matrices over an extension field as quadratic forms over the prime field

The square case of `W5Cl.tau_embed` (`family:projected-equation-construction`), for the quadratic-form coordinates of
the characteristic-two solver (`family:projected-equation-construction`: "The class in `T/A` is a
quadratic-form coordinate"). For a finite extension `L/F`, an `F`-linear identification
`P : F^d ≅ L^a`, a linear form `τ : L → F` with `τ(1) ≠ 0` and `λ ∈ L`, the matrix
`sqB λ Y = (τ(α(e_k) · λ Y α(e_l)))_{k,l}` (with `α` dual to `P`, `W5Cl.alphaOf`) satisfies:

* `sqB_intertwine`: `sqB λ (A Y Aᵀ) = g · sqB λ Y · gᵀ` whenever `P ∘ g = A ∘ P`;
* `sqB_transpose`: `sqB λ Yᵀ = (sqB λ Y)ᵀ`;
* `qf_sqB`: its quadratic form is `ξ ↦ τ(λ · (α ξ)ᵀ Y (α ξ))`;
* `mem_altSub_of_qf_sqB`: in characteristic `2`, if the quadratic forms of all `sqB λ Y` vanish,
  then `Y ∈ A = im(1 + τ)` (the alternating matrices).
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.W5Cl

noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- The bilinear form `(ξ, η) ↦ τ(α ξ · λ Y α η)` as a matrix. -/
def sqB (τ : L →ₗ[F] F) (hτ : τ 1 ≠ 0) {d a : ℕ} (P : (Fin d → F) ≃ₗ[F] (Fin a → L)) (lam : L)
    (Y : Matrix (Fin a) (Fin a) L) : Matrix (Fin d) (Fin d) F :=
  LinearMap.toMatrix₂' F (betaOf τ (alphaOf hτ P) (alphaOf hτ P) (lam • Y))

variable (τ : L →ₗ[F] F) (hτ : τ 1 ≠ 0) {d a : ℕ} (P : (Fin d → F) ≃ₗ[F] (Fin a → L))

theorem sqB_apply (lam : L) (Y : Matrix (Fin a) (Fin a) L) (k l : Fin d) :
    sqB τ hτ P lam Y k l =
      τ (alphaOf hτ P (Pi.single k 1) ⬝ᵥ ((lam • Y) *ᵥ alphaOf hτ P (Pi.single l 1))) := by
  simp [sqB, LinearMap.toMatrix₂'_apply, betaOf]

theorem sqB_add (lam : L) (Y Z : Matrix (Fin a) (Fin a) L) :
    sqB τ hτ P lam (Y + Z) = sqB τ hτ P lam Y + sqB τ hτ P lam Z := by
  ext k l
  simp only [sqB_apply, Matrix.add_apply, smul_add, add_mulVec, dotProduct_add, map_add]

theorem sqB_transpose (lam : L) (Y : Matrix (Fin a) (Fin a) L) :
    sqB τ hτ P lam Yᵀ = (sqB τ hτ P lam Y)ᵀ := by
  ext k l
  simp only [sqB_apply, transpose_apply]
  congr 1
  rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_mulVec,
    vecMul_transpose, dotProduct_comm]

/-- **Intertwining** (as `W5Cl.tau_embed`). -/
theorem sqB_intertwine (lam : L) {A : Matrix (Fin a) (Fin a) L} {g : Matrix (Fin d) (Fin d) F}
    (hP : ∀ v, P (g *ᵥ v) = A *ᵥ P v) (Y : Matrix (Fin a) (Fin a) L) :
    sqB τ hτ P lam (A * Y * Aᵀ) = g * sqB τ hτ P lam Y * gᵀ := by
  have hb : betaOf τ (alphaOf hτ P) (alphaOf hτ P) (lam • (A * Y * Aᵀ)) =
      (betaOf τ (alphaOf hτ P) (alphaOf hτ P) (lam • Y)).compl₁₂ (Matrix.toLin' gᵀ)
        (Matrix.toLin' gᵀ) := by
    refine LinearMap.ext₂ fun ξ η => ?_
    simp only [betaOf, LinearMap.mk₂_apply, LinearMap.compl₁₂_apply, Matrix.toLin'_apply]
    rw [← alphaOf_intertwine hτ P hP, ← alphaOf_intertwine hτ P hP, smul_mulVec, smul_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_mulVec,
      mulVec_transpose, mulVec_transpose]
  simp only [sqB, hb, LinearMap.toMatrix₂'_compl₁₂, LinearMap.toMatrix'_toLin', transpose_transpose]

/-- **The quadratic form of `sqB λ Y`.** -/
theorem qf_sqB (lam : L) (Y : Matrix (Fin a) (Fin a) L) (ξ : Fin d → F) :
    W7ClTwo.qf (sqB τ hτ P lam Y) ξ =
      τ (lam * (alphaOf hτ P ξ ⬝ᵥ (Y *ᵥ alphaOf hτ P ξ))) := by
  have h := Matrix.toLinearMap₂'_apply' (T := F) (sqB τ hτ P lam Y) ξ ξ
  rw [sqB, Matrix.toLinearMap₂'_toMatrix'] at h
  rw [W7ClTwo.qf, sqB, ← h]
  simp only [betaOf, LinearMap.mk₂_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Separation modulo `A`**: in characteristic `2`, if the quadratic forms of all `sqB λ Y`
vanish, then `Y` is alternating. -/
theorem mem_altSub_of_qf_sqB [CharP L 2] {Y : Matrix (Fin a) (Fin a) L}
    (h : ∀ lam ξ, W7ClTwo.qf (sqB τ hτ P lam Y) ξ = 0) : Y ∈ Classical.altSub := by
  have hq : ∀ v : Fin a → L, W7ClTwo.qf Y v = 0 := by
    intro v
    obtain ⟨ξ, rfl⟩ := alphaOf_surjective hτ P v
    by_contra hne
    apply hτ
    have := h (W7ClTwo.qf Y (alphaOf hτ P ξ))⁻¹ ξ
    rw [qf_sqB, W7ClTwo.qf] at this
    rw [W7ClTwo.qf] at hne
    rwa [inv_mul_cancel₀ hne] at this
  obtain ⟨hd, hs⟩ := alt_of_qf_eq_zero hq
  rw [eq_upper_add_transpose hd hs]
  exact ⟨upperPart Y, rfl⟩

end

end GroupIso.W9Forms
