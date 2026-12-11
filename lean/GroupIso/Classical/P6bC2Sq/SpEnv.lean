import GroupIso.Classical.P6bC2Sq.SpForm

/-!
# The symplectic group commutes with `x` and `y`

Helper for `GroupIso.Classical.sp_square_envAlg_of_cited` (`family:general-linear-symplectic-unitary-tensor-squares`): the inclusion
`Span_K{g ⊗ g : g ∈ Sp(J)} ≤ End_C(T)`. In characteristic two `ℓ(x Y) = tr(Yᵀ J)`
(`ell_sqX_trace`), which is invariant under `Y ↦ g Y gᵀ` for `g ∈ Sp(J)`, and `g ω gᵀ = ω`.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section SpEnv

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

omit [CharP K 2] in
/-- `ℓ(x Y) = tr(Yᵀ J)` for a symmetric `J` with zero diagonal. -/
theorem ell_sqX_trace {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = J) (hJd : ∀ i, J i i = 0)
    (Y : Matrix (Fin n) (Fin n) K) : ellMat J (sqX Y) = (Yᵀ * J).trace := by
  have hJs : ∀ i j, J j i = J i j := fun i j => by
    have := congrFun (congrFun hJ i) j
    simpa [Matrix.transpose_apply] using this
  have key : ∀ i j : Fin n, Y i j * J i j =
      (if i < j then Y i j * J i j else 0) + (if j < i then Y i j * J i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hJd]
    · simp [h, not_lt.2 h.le]
  change ∑ i, ∑ j, (if i < j then (Y + Yᵀ) i j * J i j else 0) = _
  calc ∑ i, ∑ j, (if i < j then (Y + Yᵀ) i j * J i j else 0)
      = ∑ i, ∑ j, ((if i < j then Y i j * J i j else 0) + (if i < j then Y j i * J j i else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [add_mul, hJs i j]
    _ = ∑ i, ∑ j, (if i < j then Y i j * J i j else 0) +
          ∑ i, ∑ j, (if j < i then Y i j * J i j else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, Y i j * J i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (key i j).symm
    _ = (Yᵀ * J).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_comm

/-- **`Span_K{g ⊗ g : g ∈ Sp(J)} ≤ End_C(T)`** (`family:sp-square`): every `g ⊗ g` commutes with
`x` and with `y`. -/
theorem sp_envAlg_le {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hJ : (ClForm.symplectic J).Valid) :
    envAlg (sqRep (spG J)) ≤
      commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) := by
  rw [envAlg, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  set G := ((g : GL (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K) with hG
  have hg : Gᵀ * J * G = J := by
    have := g.2
    simpa [spG, formStab] using this
  have hGi : G * (((g : GL (Fin (2 * m)) K)⁻¹ : GL (Fin (2 * m)) K) :
      Matrix (Fin (2 * m)) (Fin (2 * m)) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hω : G * omegaMat J * Gᵀ = omegaMat J := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    set Gi := (((g : GL (Fin (2 * m)) K)⁻¹ : GL (Fin (2 * m)) K) :
      Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    calc G * omegaMat J * Gᵀ * J = G * omegaMat J * (Gᵀ * J * G) * Gi := by
          simp only [Matrix.mul_assoc, hGi, Matrix.mul_one]
      _ = 1 := by
          rw [hg, Matrix.mul_assoc G, omegaMat, Matrix.nonsing_inv_mul _ hJ.2.2, Matrix.mul_one, hGi]
  have hsq : ∀ X, sqX (G * X * Gᵀ) = G * sqX X * Gᵀ := fun X => by
    change G * X * Gᵀ + (G * X * Gᵀ)ᵀ = G * (X + Xᵀ) * Gᵀ
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hℓ : ∀ X, ellMat J (sqX (G * X * Gᵀ)) = ellMat J (sqX X) := fun X => by
    have e1 : (G * X * Gᵀ)ᵀ * J = G * (Xᵀ * Gᵀ * J) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have e2 : Xᵀ * Gᵀ * J * G = Xᵀ * (Gᵀ * J * G) := by simp [Matrix.mul_assoc]
    rw [ell_sqX_trace J (J_symm hJ) hJ.2.1, ell_sqX_trace J (J_symm hJ) hJ.2.1, e1,
      Matrix.trace_mul_comm, e2, hg]
  rw [SetLike.mem_coe, mem_spComm_iff]
  refine ⟨fun X => ?_, fun X => ?_⟩
  · change G * Xᵀ * Gᵀ = (G * X * Gᵀ)ᵀ
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · change G * (yOp J X) * Gᵀ = yOp J (G * X * Gᵀ)
    rw [yOp_apply, yOp_apply, hℓ, Matrix.mul_smul, Matrix.smul_mul, hω]

end SpEnv

end GroupIso.Classical.P6bC2Sq
