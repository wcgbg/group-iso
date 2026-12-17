import GroupIso.ThreeTensor.Alg3.W14Ax.Witness
import GroupIso.ThreeTensor.Alg3.W13Ax.UCube
import GroupIso.Classical.OddWhole.Sym.Basic

/-!
# Symplectic slots in standard coordinates

For `Sp(J)` over a finite field `K` of characteristic `p` and a twist exponent `b`:

* the twisted form `J^{[b]}` is again alternating and nondegenerate (`twJ_valid`), and the twists
  `g^{[b]}`, `g ∈ Sp(J)`, are the elements of `Sp(J^{[b]})` (`twM_sp`, `exists_sp_untwist`);
* a symplectic basis of `J^{[b]}` indexed by `Lt m` (`exists_stdCoords`) turns `Sp(J^{[b]})` into
  the standard `Sp_{2m}` of `Sp.lean`;
* a twisted natural or dual slot `V^{[r]}`, `(V^{[r]})^*` with `r ≡ b` modulo `[K : F_p]` has the
  matrices `A g^{[b]} A'` with fixed `A A' = 1` (`slot_sp`): the dual is identified with the
  natural module through `J^{[b]}` ("a self-dual natural module reduces a mixed product to the
  pure case", `cubic:highest-weight-setup`).

This normalizes the symplectic cubes of one twist class to the pure cube of the standard
`Sp_{2m}` (`cubic:highest-weight-setup`, `cubic:finite-restriction`). All proved.
-/

namespace GroupIso.W14Ax

open GroupIso.Classical GroupIso.W13Ax GroupIso.W11Ax Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
theorem spG_iff {J : Matrix (Fin n) (Fin n) K} {g : GL (Fin n) K} :
    g ∈ spG J ↔ (g : Matrix (Fin n) (Fin n) K)ᵀ * J * g = J := by
  change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J ↔ _
  simp

omit [Fintype K] in
theorem twM_transpose (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    twM (p := p) b Mᵀ = (twM (p := p) b M)ᵀ := by
  ext i j; simp [twM]

omit [Fintype K] in
theorem twJ_valid {J : Matrix (Fin n) (Fin n) K} (hV : (ClForm.symplectic J).Valid) (b : ℕ) :
    (twM (p := p) b J)ᵀ = -twM (p := p) b J ∧ (∀ i, twM (p := p) b J i i = 0) ∧
      IsUnit (twM (p := p) b J).det := by
  obtain ⟨h1, h2, h3⟩ := hV
  refine ⟨?_, fun i => by simp [twM, h2], by rw [twM_det]; exact h3.map _⟩
  rw [← twM_transpose, h1]
  ext i j; simp [twM]

omit [Fintype K] in
theorem twM_sp {J : Matrix (Fin n) (Fin n) K} {g : Matrix (Fin n) (Fin n) K}
    (hg : gᵀ * J * g = J) (b : ℕ) :
    (twM (p := p) b g)ᵀ * twM (p := p) b J * twM (p := p) b g = twM (p := p) b J := by
  rw [← twM_transpose, ← twM_mul, ← twM_mul, hg]

theorem twM_inv_twM (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    twM (p := p) b (twM (p := p) (Nat.log p (Fintype.card K) * b - b) M) = M := by
  ext i j; simp [twM, frob_inverse]

theorem twM_twM_inv (b : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    twM (p := p) (Nat.log p (Fintype.card K) * b - b) (twM (p := p) b M) = M := by
  have he := one_le_log (p := p) (K := K)
  ext i j
  simp only [twM, Matrix.map_apply, iterateFrobenius_def, ← pow_mul, ← pow_add]
  rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left b he), frob_period]

/-- **Untwisting**: every element of `Sp(J^{[b]})` is the twist of an element of `Sp(J)`. -/
theorem exists_sp_untwist {J : Matrix (Fin n) (Fin n) K} (hV : (ClForm.symplectic J).Valid)
    (b : ℕ) {k : Matrix (Fin n) (Fin n) K}
    (hk : kᵀ * twM (p := p) b J * k = twM (p := p) b J) :
    ∃ g : GL (Fin n) K, g ∈ spG J ∧ twM (p := p) b (g : Matrix (Fin n) (Fin n) K) = k := by
  set c := Nat.log p (Fintype.card K) * b - b
  have hdk : k.det ≠ 0 := by
    have hJb : IsUnit (twM (p := p) b J).det := (twJ_valid hV b).2.2
    intro h0
    have := congrArg Matrix.det hk
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at this
    exact hJb.ne_zero this.symm
  have hdet : (twM (p := p) c k).det ≠ 0 := by rw [twM_det]; exact (map_ne_zero _).2 hdk
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (twM (p := p) c k) hdet, ?_,
    twM_inv_twM b k⟩
  rw [spG_iff]
  change (twM (p := p) c k)ᵀ * J * twM (p := p) c k = J
  have := congrArg (twM (p := p) c) hk
  rwa [twM_mul, twM_mul, twM_transpose, twM_twM_inv] at this

omit [Fact p.Prime] [Fintype K] [CharP K p] in
theorem J0_submatrix (m : ℕ) :
    (P6Sym.J0 m : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K).submatrix (P6Sym.sumBool m).symm
      (P6Sym.sumBool m).symm = Jm := by
  ext ⟨i, s⟩ ⟨j, t⟩
  cases s <;> cases t
  all_goals
    simp only [Matrix.submatrix_apply, P6Sym.J0, P6Sym.sumBool, Equiv.coe_fn_symm_mk,
      Jm_apply, pt, sg]
    simp [Matrix.one_apply]
  all_goals grind

omit [Fact p.Prime] [Fintype K] [CharP K p] in
/-- **Standard symplectic coordinates** indexed by `Lt m`. -/
theorem exists_stdCoords {J : Matrix (Fin n) (Fin n) K} (hJ : Jᵀ = -J) (hd : ∀ i, J i i = 0)
    (hu : IsUnit J.det) :
    ∃ (m : ℕ) (R : Matrix (Fin n) (Lt m) K) (R' : Matrix (Lt m) (Fin n) K),
      2 * m = n ∧ R * R' = 1 ∧ R' * R = 1 ∧ Rᵀ * J * R = Jm := by
  obtain ⟨m, Q, Q', hn, h1, h2, h3⟩ := P6Sym.exists_sympl_change J hJ hd hu
  set e := (P6Sym.sumBool m).symm
  refine ⟨m, Q.submatrix id e, Q'.submatrix e id, hn, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_id_id]
  · have : Q'.submatrix e id * Q.submatrix id e = (Q' * Q).submatrix e e := by
      ext a b; simp [Matrix.mul_apply]
    rw [this, h2, Matrix.submatrix_one_equiv]
  · rw [← J0_submatrix, ← h3]
    ext a b
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    rfl

theorem slot_sp {J : Matrix (Fin n) (Fin n) K} (hV : (ClForm.symplectic J).Valid) (b r : ℕ)
    (d : Bool) (hr : r ≡ b [MOD Nat.log p (Fintype.card K)]) :
    ∃ A A' : Matrix (Fin n) (Fin n) K, A * A' = 1 ∧ A' * A = 1 ∧ ∀ g : GL (Fin n) K, g ∈ spG J →
      ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A * twM (p := p) b g * A' := by
  rw [twistDualHom_eq_of_modEq hr]
  cases d with
  | false =>
    refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun g _ => ?_⟩
    simp only [Matrix.one_mul, Matrix.mul_one]
    rfl
  | true =>
    have hJu : IsUnit (twM (p := p) b J).det := (twJ_valid hV b).2.2
    refine ⟨twM (p := p) b J, (twM (p := p) b J)⁻¹, Matrix.mul_nonsing_inv _ hJu,
      Matrix.nonsing_inv_mul _ hJu, fun g hg => ?_⟩
    have hk := twM_sp (p := p) (spG_iff.1 hg) b
    change ((((twistHom p n b g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [Matrix.coe_units_inv, twistHom_coe, Matrix.transpose_nonsing_inv]
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_nonsing_inv _ hJu]

end GroupIso.W14Ax
