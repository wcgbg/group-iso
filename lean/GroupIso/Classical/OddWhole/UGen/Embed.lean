import GroupIso.Classical.Basic

/-!
# `family:unitary-coordinate-generators`: matrices on three coordinates

A helper for the proof of `family:unitary-coordinate-generators` (proof of `family:unitary-coordinate-generators`). An injective map `e : Fin 3 → Fin n` picks three coordinates; `emb e he A` is the
`n × n` matrix that acts as the `3 × 3` matrix `A` on the coordinates `e 0, e 1, e 2` and as the
identity on the others. It is the block matrix `A ⊕ 1`, reindexed along
`Fin 3 ⊕ (Fin n \ range e) ≃ Fin n`, so it is multiplicative and preserves determinants, the
entrywise action of a ring homomorphism, and transposes.

Everything here is proved and uses no cited axiom.
-/

namespace GroupIso.Classical.P6UGen

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- `Fin 3 ⊕ (Fin n \ range e) ≃ Fin n` for an injective `e : Fin 3 → Fin n`. -/
noncomputable def eqv (e : Fin 3 → Fin n) (he : Function.Injective e) :
    Fin 3 ⊕ {i : Fin n // i ∉ Set.range e} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range e)
  (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

variable (e : Fin 3 → Fin n) (he : Function.Injective e)

@[simp] theorem eqv_inl (k : Fin 3) : eqv e he (Sum.inl k) = e k := by
  simp [eqv]

@[simp] theorem eqv_inr (x : {i : Fin n // i ∉ Set.range e}) : eqv e he (Sum.inr x) = x.1 := by
  simp [eqv]

theorem eqv_symm_e (k : Fin 3) : (eqv e he).symm (e k) = Sum.inl k := by
  rw [Equiv.symm_apply_eq, eqv_inl]

theorem eqv_symm_out (i : Fin n) (hi : i ∉ Set.range e) :
    (eqv e he).symm i = Sum.inr ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq, eqv_inr]

/-- The `n × n` matrix acting as `A` on the coordinates `e 0, e 1, e 2` and as the identity on the
other coordinates. -/
noncomputable def emb (A : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.reindex (eqv e he) (eqv e he) (Matrix.fromBlocks A 0 0 1)

theorem emb_apply_e (A : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    emb e he A (e i) (e j) = A i j := by
  simp [emb, eqv_symm_e]

/-- Outside the `range e × range e` block, `emb e he A` agrees with the identity matrix. -/
theorem emb_apply_out (A : Matrix (Fin 3) (Fin 3) K) (i j : Fin n)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    emb e he A i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  rcases h with hi | hj
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      have hne : i ≠ e k := fun h => hi ⟨k, h.symm⟩
      simp [emb, eqv_symm_e, eqv_symm_out e he i hi, hne]
    · simp [emb, eqv_symm_out e he i hi, eqv_symm_out e he j hj, Matrix.one_apply]
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      have hne : e k ≠ j := fun h => hj ⟨k, h⟩
      simp [emb, eqv_symm_e, eqv_symm_out e he j hj, hne]
    · simp [emb, eqv_symm_out e he i hi, eqv_symm_out e he j hj, Matrix.one_apply]

theorem emb_mul (A B : Matrix (Fin 3) (Fin 3) K) :
    emb e he (A * B) = emb e he A * emb e he B := by
  simp only [emb, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem emb_one : emb e he (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  simp [emb, Matrix.fromBlocks_one]

theorem emb_det (A : Matrix (Fin 3) (Fin 3) K) : (emb e he A).det = A.det := by
  simp [emb]

theorem emb_map (σ : K →+* K) (A : Matrix (Fin 3) (Fin 3) K) :
    (emb e he A).map σ = emb e he (A.map σ) := by
  simp only [emb, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  rw [Matrix.map_zero _ (map_zero σ), Matrix.map_zero _ (map_zero σ),
    Matrix.map_one _ (map_zero σ) (map_one σ)]

theorem emb_transpose (A : Matrix (Fin 3) (Fin 3) K) : (emb e he A)ᵀ = emb e he Aᵀ := by
  simp [emb, Matrix.fromBlocks_transpose]

theorem emb_mulVec_e (A : Matrix (Fin 3) (Fin 3) K) (v : Fin n → K) (i : Fin 3) :
    (emb e he A *ᵥ v) (e i) = ∑ j, A i j * v (e j) := by
  simp only [emb, Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  simp [eqv_symm_e, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]

theorem emb_mulVec_out (A : Matrix (Fin 3) (Fin 3) K) (v : Fin n → K) (i : Fin n)
    (hi : i ∉ Set.range e) : (emb e he A *ᵥ v) i = v i := by
  simp only [emb, Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  simp [eqv_symm_out e he i hi, Matrix.fromBlocks_mulVec]

/-- `emb` of a `σ`-unitary matrix is `σ`-unitary. -/
theorem emb_unitary (σ : K →+* K) (A : Matrix (Fin 3) (Fin 3) K) (hA : (A.map σ)ᵀ * A = 1) :
    ((emb e he A).map σ)ᵀ * emb e he A = 1 := by
  rw [emb_map, emb_transpose, ← emb_mul, hA, emb_one]

end GroupIso.Classical.P6UGen
