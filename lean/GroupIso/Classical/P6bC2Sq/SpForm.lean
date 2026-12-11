import GroupIso.Classical.P6bC2Sq.InjGL
import GroupIso.Classical.OddWhole.Sym.Basic

/-!
# The invariant tensor and the contraction of a symplectic form in characteristic two

Helpers for `GroupIso.Classical.sp_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`). For a nondegenerate
alternating Gram matrix `J` of size `2m` over a field of characteristic two, with `ω = J⁻¹`
(`omegaMat`), `ℓ` (`ellMat`), `x = 1 + τ` (`sqX`) and `y(t) = ℓ(x t) ω` (`yOp`):

* `omega_eq`: in a symplectic basis `Q` (`P6Sym.exists_sympl_change`), `ω = Σ_k (q_k q'_kᵀ + q'_k q_kᵀ)`;
  hence `ω` is symmetric with zero diagonal (`omega_symm`, `omega_diag`) and `ℓ(ω) = m`
  (`ell_omega`: "Its square is `m` times itself", `family:sp-injectives`).
* `omega_mem_alt`: `ω = x u ∈ A` for the strictly upper part `u` of `ω` (`uOm`).
* `mem_spComm_iff`: `End_C(T)` is the set of operators commuting with the transpose and with `y`.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section SpForm

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

theorem J_symm {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    Jᵀ = J := by
  ext i j
  have h := congrFun (congrFun hJ.1 i) j
  rw [h, Matrix.neg_apply, CharTwo.neg_eq]

/-- `ω = Σ_k (q_k q'_kᵀ + q'_k q_kᵀ)` in a symplectic basis. -/
theorem omega_eq {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    ∃ (m' : ℕ) (q q' : Fin m' → Fin (2 * m) → K), m' = m ∧
      omegaMat J = ∑ k, (vecMulVec (q k) (q' k) + vecMulVec (q' k) (q k)) ∧
      ∀ k, q k ⬝ᵥ J *ᵥ q' k = 1 := by
  obtain ⟨hJt, hJd, hJu⟩ := hJ
  obtain ⟨m', Q, Q', hm', hQQ', hQ'Q, hQJ⟩ := P6Sym.exists_sympl_change J hJt hJd hJu
  refine ⟨m', fun k i => Q i (Sum.inl k), fun k i => Q i (Sum.inr k), by omega, ?_, fun k => ?_⟩
  · -- `Ω = Q J0 Qᵀ` is a left inverse of `J`
    set Ω : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
      ∑ k, (vecMulVec (fun i => Q i (Sum.inl k)) (fun i => Q i (Sum.inr k)) +
        vecMulVec (fun i => Q i (Sum.inr k)) (fun i => Q i (Sum.inl k)))
    have hΩ : Ω = Q * P6Sym.J0 m' * Qᵀ := by
      ext i j
      simp only [Ω, Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_sum_type, P6Sym.J0, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, mul_zero, Finset.sum_const_zero, zero_add,
        add_zero, mul_ite, mul_one, mul_neg, neg_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
      rw [Finset.sum_add_distrib, CharTwo.neg_eq, add_comm]
    have hJJ : P6Sym.J0 (K := K) m' * P6Sym.J0 m' = 1 := by
      simp only [P6Sym.J0, fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, CharTwo.neg_eq]
    have hQtJ : Qᵀ * J = P6Sym.J0 m' * Q' := by
      calc Qᵀ * J = Qᵀ * J * (Q * Q') := by rw [hQQ', Matrix.mul_one]
        _ = P6Sym.J0 m' * Q' := by rw [← Matrix.mul_assoc, hQJ]
    have hleft : Ω * J = 1 := by
      rw [hΩ, Matrix.mul_assoc, hQtJ, ← Matrix.mul_assoc, Matrix.mul_assoc Q, hJJ, Matrix.mul_one,
        hQQ']
    exact (Matrix.inv_eq_left_inv hleft)
  · have := congrFun (congrFun hQJ (Sum.inl k)) (Sum.inr k)
    simp only [P6Sym.J0, fromBlocks_apply₁₂, Matrix.one_apply_eq] at this
    rw [← this]
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem omega_symm {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    (omegaMat J)ᵀ = omegaMat J := by
  rw [omegaMat, Matrix.transpose_nonsing_inv, J_symm hJ]

theorem omega_diag {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid)
    (i : Fin (2 * m)) : omegaMat J i i = 0 := by
  obtain ⟨m', q, q', -, hω, -⟩ := omega_eq hJ
  rw [hω]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_comm (q' k i)]
  exact CharTwo.add_self_eq_zero _

/-- `ℓ(ω) = m` (`family:sp-injectives`). -/
theorem ell_omega {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    ellMat J (omegaMat J) = (m : K) := by
  obtain ⟨m', q, q', hm', hω, hq⟩ := omega_eq hJ
  rw [hω, map_sum]
  simp only [ellMat_sym J (J_symm hJ) hJ.2.1, hq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hm']

/-- The strictly upper part `u` of `ω`; `x u = ω`. -/
noncomputable def uOm (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j => if i < j then omegaMat J i j else 0

theorem sqX_uOm {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    sqX (uOm J) = omegaMat J := by
  ext i j
  change uOm J i j + uOm J j i = omegaMat J i j
  have hs : omegaMat J j i = omegaMat J i j := by
    have := congrFun (congrFun (omega_symm hJ) i) j
    simpa [Matrix.transpose_apply] using this
  simp only [uOm, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp [omega_diag hJ]
  · simp [h, not_lt.2 h.le, hs]

theorem omega_mem_alt {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hJ : (ClForm.symplectic J).Valid) :
    omegaMat J ∈ (altSub : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)) :=
  ⟨uOm J, sqX_uOm hJ⟩

omit [CharP K 2] in
/-- `ℓ` vanishes on strictly lower triangular matrices. -/
theorem ell_lower (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (X : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hX : ∀ i j, i < j → X i j = 0) : ellMat J X = 0 := by
  show ∑ i, ∑ j, (if i < j then X i j * J i j else 0) = 0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [hX i j h, zero_mul]
  · rfl

omit [CharP K 2] in
theorem ell_uOm_transpose (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : ellMat J (uOm J)ᵀ = 0 :=
  ell_lower J _ fun i j h => by
    simp [uOm, Matrix.transpose_apply, not_lt.2 h.le]

omit [CharP K 2] in
theorem yOp_apply (J X : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    yOp J X = ellMat J (sqX X) • omegaMat J := rfl

omit [CharP K 2] in
/-- `End_C(T)`: operators commuting with the transpose and with `y`. -/
theorem mem_spComm_iff (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (b : Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)) :
    b ∈ commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) ↔
      (∀ X, b Xᵀ = (b X)ᵀ) ∧ ∀ X, b (yOp J X) = yOp J (b X) := by
  have h1 := mem_commutant_sqX_iff' b
  constructor
  · intro hb
    refine ⟨h1.1 fun s hs => hb s (by rw [Set.mem_singleton_iff] at hs; exact Or.inl hs),
      fun X => ?_⟩
    exact LinearMap.congr_fun (hb (yOp J) (Or.inr rfl)) X
  · rintro ⟨hτ, hy⟩ s hs
    rcases hs with rfl | hs
    · exact h1.2 hτ sqX rfl
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact LinearMap.ext hy

end SpForm

end GroupIso.Classical.P6bC2Sq
