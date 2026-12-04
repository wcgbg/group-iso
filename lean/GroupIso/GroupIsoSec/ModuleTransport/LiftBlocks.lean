import GroupIso.GroupIsoSec.ModuleTransport.LiftDefs

/-!
# Block upper triangular matrices

`group:lifting-the-triples`, in the proof of `group:module-transport`: in bases adapted to the socles, a
compatible pair is block upper triangular, `[[u, t], [0, v]]`, and products and inverses are
computed blockwise on the diagonal. These are the facts behind the map from compatible pairs to
triples.

* `LowerZero s X`: the lower left block of `X` vanishes;
* `upperLeft_mul`, `upperLeft_one`, `lowerZero_mul`, `lowerZero_one`: the upper left block is
  multiplicative on such matrices (`lowerRight_mul` is in `SocleTheory.lean`);
* `blockMat_upperLeft`, `blockMat_lowerRight`, `blockMat_lowerZero`, `blockMat_eq`: a matrix with
  vanishing lower left block is `blockMat` of its blocks;
* `lowerZero_of_compat`: a compatible map is block upper triangular in adapted bases.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix

section Blocks

variable {K : Type*} [Field K] {a s : ℕ}

/-- The lower left block of `X` vanishes. -/
def LowerZero (s : ℕ) (X : Matrix (Fin a) (Fin a) K) : Prop :=
  ∀ i j : Fin a, s ≤ (i : ℕ) → (j : ℕ) < s → X i j = 0

theorem upperLeft_apply (hs : s ≤ a) (X : Matrix (Fin a) (Fin a) K) (i j : Fin s) :
    upperLeft s X i j = X ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  simp only [upperLeft]
  rw [dite_eq_left ⟨by omega, by omega⟩]

theorem upperLeft_mul (hs : s ≤ a) {X Y : Matrix (Fin a) (Fin a) K} (hY : LowerZero s Y) :
    upperLeft s (X * Y) = upperLeft s X * upperLeft s Y := by
  ext i j
  rw [upperLeft_apply hs, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun k : Fin s => (⟨k, by omega⟩ : Fin a))
    (fun k k' h => by simpa [Fin.ext_iff] using h) _ _ (fun k hk => ?_) (fun k => ?_)
  · have hks : s ≤ (k : ℕ) := by
      by_contra h
      exact hk ⟨⟨k, by omega⟩, rfl⟩
    rw [hY k ⟨j, by omega⟩ hks j.2, mul_zero]
  · rw [upperLeft_apply hs, upperLeft_apply hs]

theorem upperLeft_one (hs : s ≤ a) : upperLeft s (1 : Matrix (Fin a) (Fin a) K) = 1 := by
  ext i j
  rw [upperLeft_apply hs, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

theorem lowerZero_one : LowerZero s (1 : Matrix (Fin a) (Fin a) K) := by
  intro i j hi hj
  rw [Matrix.one_apply, ite_eq_right]
  intro h
  rw [h] at hi
  omega

theorem lowerZero_mul {X Y : Matrix (Fin a) (Fin a) K} (hX : LowerZero s X)
    (hY : LowerZero s Y) : LowerZero s (X * Y) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < s
  · rw [hX i k hi hk, zero_mul]
  · rw [hY k j (by omega) hj, mul_zero]

theorem blockMat_upperLeft (hs : s ≤ a) (u : Matrix (Fin s) (Fin s) K)
    (t : Matrix (Fin s) (Fin (a - s)) K) (v : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    upperLeft s (blockMat s u t v) = u := by
  ext i j
  rw [upperLeft_apply hs]
  simp [blockMat, i.2, j.2]

theorem blockMat_lowerRight (u : Matrix (Fin s) (Fin s) K)
    (t : Matrix (Fin s) (Fin (a - s)) K) (v : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    lowerRight s (blockMat s u t v) = v := by
  ext i j
  simp [lowerRight, blockMat]

theorem blockMat_lowerZero (u : Matrix (Fin s) (Fin s) K)
    (t : Matrix (Fin s) (Fin (a - s)) K) (v : Matrix (Fin (a - s)) (Fin (a - s)) K) :
    LowerZero s (blockMat s u t v) := by
  intro i j hi hj
  simp [blockMat, hj, show ¬ (i : ℕ) < s by omega]

theorem blockMat_eq (hs : s ≤ a) {A : Matrix (Fin a) (Fin a) K} (hA : LowerZero s A) :
    blockMat s (upperLeft s A) (upperRight s A) (lowerRight s A) = A := by
  ext i j
  simp only [blockMat]
  split_ifs with hi hj hj
  · rw [upperLeft_apply hs]
  · simp only [upperRight, dite_eq_left i.2]
    congr 1
    ext
    simp only
    omega
  · exact (hA i j (by omega) hj).symm
  · simp only [lowerRight]
    congr 1 <;> ext <;> simp only <;> omega

end Blocks

/-! ### Compatible maps are block upper triangular -/

section Compat

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a s : ℕ}

/-- **A compatible map is block upper triangular in bases adapted to the socles** (`group:finding-the-socle`, `group:lifting-the-triples`). -/
theorem lowerZero_of_compat {θ θ' : G →* Matrix (Fin a) (Fin a) K}
    {P P' A B : Matrix (Fin a) (Fin a) K} (hP' : IsUnit P')
    (hcol : colSpan s P = socle θ) (hcol' : colSpan s P' = socle θ')
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) : LowerZero s (P'⁻¹ * A * P) := by
  have hmapA : ∀ v ∈ colSpan s P, A *ᵥ v ∈ colSpan s P' := by
    intro v hv
    rw [hcol] at hv
    rw [hcol']
    have h := socle_map_le hBA hAB hσ hτ hA hB
    exact h (Submodule.mem_map.2 ⟨v, hv, by simp [Matrix.toLin'_apply]⟩)
  exact fun i j hi hj => lower_zero_of_map hP' hmapA i j hi hj

end Compat

end GroupIso.GroupIsoSec.ModAlg2
