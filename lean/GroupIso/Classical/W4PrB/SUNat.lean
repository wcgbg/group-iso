import GroupIso.Classical.CharTwo.BinaryAcyclic

/-!
# `tensor:su-cubic-cohomology`, natural coefficients (wave 4, key `PrB`)

Helpers for `GroupIso.Classical.su_natural_h1` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W4PrB`: `H^1(SU_n(2^f), V^{[r]}) = 0` and the same for the dual.

The proof deviates from the paper's parabolic argument ("The same argument on natural
coefficients", `tensor:su-cubic-cohomology`) and uses the paper's own `family:unitary-h1-transfer`
(`family:unitary-h1-transfer`) in the way the paper applies it to the square modules (`family:binary-acyclic`):

* `u_vec_h1`: `H^1(U(σ, H), V^{[r]}) = 0` and `H^1(U(σ, H), V^{[r]*}) = 0`, because a central
  scalar `c` of norm one, `c ≠ 1`, acts by `c^{± 2^r} ≠ 1` (central scalars, `family:binary-acyclic`, `h1QuotZero_of_central_scalar`);
* `vec_weights`: in an orthonormal basis (`unitary_frame`) the coordinates of `V^{[r]}` and of
  `V^{[r]*}` are weight vectors of the diagonal norm-one torus supported on one coordinate, so
  `family:unitary-h1-transfer` (`P6bC2BA.h1Zero_su_of_u`, `n > 1 + 3`) passes the vanishing from
  `U(σ, H)` to `SU(σ, H)`.

No cited axiom.
-/

namespace GroupIso.W4PrB

open Matrix GroupIso.Classical GroupIso.Classical.P6bC2BA

variable {K : Type} [Field K] {n : ℕ}

/-- The inverse of an invertible diagonal matrix is diagonal, with entry one where `t` has entry
one. -/
theorem inv_diag_of_diag (t : GL (Fin n) K)
    (ht : ∀ i j, i ≠ j → (t : Matrix (Fin n) (Fin n) K) i j = 0) :
    (∀ i j, i ≠ j → ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) ∧
      ∀ i, (t : Matrix (Fin n) (Fin n) K) i i = 1 →
        ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 := by
  have h1 : (t : Matrix (Fin n) (Fin n) K) * ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
    by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have htd := eq_diagonal_of _ ht
  have hrow : ∀ i j, (t : Matrix (Fin n) (Fin n) K) i i *
      ((t⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun h1 i) j
    rw [htd, Matrix.diagonal_mul, Matrix.one_apply] at this
    exact this
  refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
  · have hii := hrow i i
    simp only [↓reduceIte] at hii
    have hne : (t : Matrix (Fin n) (Fin n) K) i i ≠ 0 := left_ne_zero_of_mul_eq_one hii
    have := hrow i j
    simp only [hij, ↓reduceIte] at this
    exact (mul_eq_zero.1 this).resolve_left hne
  · have := hrow i i
    simpa [hi] using this

variable [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- **Diagonalizing coordinates for `V^{[r]}` and `V^{[r]*}`** in an orthonormal basis `P`: with
`C = (P^{[r]})⁻¹`, respectively `C = (P^{[r]})ᵀ`, the diagonal elements `t` of `U(σ, 1)` act by
`C (P t P⁻¹)^{[r]} = D C` (respectively the dual action) with `D` diagonal, and `D_ii = 1` when
`t_ii = 1`. -/
theorem vec_coord (σ : K ≃+* K) (P : GL (Fin n) K) (r : ℕ) (d : Bool) :
    ∃ C C' : Matrix (Fin n) (Fin n) K, C' * C = 1 ∧
      ∀ t : uG σ (1 : Matrix (Fin n) (Fin n) K),
        (∀ i j, i ≠ j → ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j = 0) →
        ∃ D : Matrix (Fin n) (Fin n) K, (∀ j k, j ≠ k → D j k = 0) ∧
          (∀ i, ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i = 1 → D i i = 1) ∧
          C * ((twistDualHom 2 n r d (P * t * P⁻¹) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
            D * C := by
  set φ : K →+* K := iterateFrobenius K 2 r
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hmm : ∀ (X Y : Matrix (Fin n) (Fin n) K), (X * Y).map φ = X.map φ * Y.map φ :=
    fun X Y => Matrix.map_mul
  have hm1 : (1 : Matrix (Fin n) (Fin n) K).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  refine ⟨if d then (Pm.map φ)ᵀ else Qm.map φ, if d then (Qm.map φ)ᵀ else Pm.map φ, ?_,
    fun t ht => ?_⟩
  · cases d
    · simp only [Bool.false_eq_true, ite_false]; rw [← hmm, hPQ, hm1]
    · simp only [ite_true]; rw [← Matrix.transpose_mul, ← hmm, hPQ, hm1, Matrix.transpose_one]
  obtain ⟨hinvd, hinv1⟩ := inv_diag_of_diag (t : GL (Fin n) K) ht
  set T := ((t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set Ti := (((t : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  refine ⟨if d then (Ti.map φ)ᵀ else T.map φ, fun j k hjk => ?_, fun i hti => ?_, ?_⟩
  · cases d
    · simp [ht j k hjk]
    · simp [hinvd k j (Ne.symm hjk)]
  · cases d
    · simp [hti]
    · simp [hinv1 i hti]
  · cases d
    · have e : ((twistDualHom 2 n r false (P * t * P⁻¹) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = Pm.map φ * T.map φ * Qm.map φ := by
        change (Pm * T * Qm).map φ = _
        rw [hmm, hmm]
      simp only [Bool.false_eq_true, ite_false]
      rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hmm Qm, hQP, hm1, Matrix.one_mul]
    · have e : ((twistDualHom 2 n r true (P * t * P⁻¹) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = (Qm.map φ)ᵀ * (Ti.map φ)ᵀ * (Pm.map φ)ᵀ := by
        simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
        change ((((twistHom 2 n r (P * t * P⁻¹))⁻¹ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K))ᵀ = _
        rw [← map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
        change ((Pm * (Ti * Qm)).map φ)ᵀ = _
        rw [hmm, hmm, Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [ite_true]
      rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← hmm Qm, hQP, hm1,
        Matrix.transpose_one, Matrix.one_mul]

omit [Fintype K] in
/-- **The weights of `V^{[r]}` and `V^{[r]*}`** in an orthonormal basis `P`: the coordinates of
`(P^{[r]})⁻¹ v`, respectively `(P^{[r]})ᵀ v`, are weight vectors supported on one coordinate. -/
theorem vec_weights (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (P : GL (Fin n) K) (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) (r : ℕ)
    (d : Bool) :
    WeightBound σ (((matRep (twistDualHom 2 n r d)).comp (uG σ H).subtype).comp
      (uConj σ H P hP).toMonoidHom) 1 := by
  obtain ⟨C, C', hCC, hD⟩ := vec_coord σ P r d
  let ℓ : Fin n → (Fin n → K) →ₗ[K] K := fun i => (LinearMap.proj i).comp (Matrix.toLin' C)
  have hℓ : ∀ i v, ℓ i v = (C *ᵥ v) i := fun _ _ => rfl
  refine weights_of_coords σ _ 1 ℓ (fun v hv => ?_) (fun i => {i})
    (fun i => by simp) (fun i t ht hSt v => ?_)
  · by_contra hall
    push Not at hall
    apply hv
    have h0 : C *ᵥ v = 0 := funext fun i => hall i
    rw [← Matrix.one_mulVec v, ← hCC, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · obtain ⟨D, hDd, hD1, hact⟩ := hD t ht
    rw [hℓ, hℓ]
    change (C *ᵥ ((twistDualHom 2 n r d (P * t * P⁻¹) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) i = _
    rw [Matrix.mulVec_mulVec, hact, ← Matrix.mulVec_mulVec, eq_diagonal_of D hDd,
      Matrix.mulVec_diagonal, hD1 i (hSt i (by simp)), one_mul]

/-- The scalar `c^{± 2^r}` by which `c · I` acts on `V^{[r]}` (`d = false`) or `V^{[r]*}`. -/
def scal (r : ℕ) (d : Bool) (c : K) : K := if d then (c ^ 2 ^ r)⁻¹ else c ^ 2 ^ r

omit [Fintype K] in
theorem scal_ne_one {r : ℕ} {d : Bool} {c : K} (hc : c ≠ 1) : scal r d c ≠ 1 := by
  have hinj : Function.Injective (iterateFrobenius K 2 r) := (iterateFrobenius K 2 r).injective
  have e : c ^ 2 ^ r ≠ 1 := fun h => hc (hinj (by rw [iterateFrobenius_def, h, map_one]))
  cases d
  · exact e
  · exact fun h => e (inv_eq_one.1 h)

omit [Fintype K] in
/-- `c · I` acts on `V^{[r]}` and `V^{[r]*}` by `scal r d c`. -/
theorem twistDual_scalar (s : GL (Fin n) K) {c : K} (hc0 : c ≠ 0)
    (hsc : (s : Matrix (Fin n) (Fin n) K) = c • 1) (r : ℕ) (d : Bool) :
    ((twistDualHom 2 n r d s : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = scal r d c • 1 := by
  set φ : K →+* K := iterateFrobenius K 2 r
  have hsinv : ((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c⁻¹ • 1 := by
    set Si := ((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have e1 : (c • (1 : Matrix (Fin n) (Fin n) K)) * (c⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc0,
        one_smul]
    calc Si = Si * ((c • 1) * (c⁻¹ • 1)) := by rw [e1, Matrix.mul_one]
      _ = (Si * (c • 1)) * (c⁻¹ • 1) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ • 1 := by rw [← hsc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hmapsc : ∀ a : K, (a • (1 : Matrix (Fin n) (Fin n) K)).map φ = φ a • 1 := fun a => by
    ext i j; by_cases h : i = j <;> simp [h]
  cases d
  · change (s : Matrix (Fin n) (Fin n) K).map φ = _
    rw [hsc, hmapsc]
    simp [scal, φ, iterateFrobenius_def]
  · simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply]
    change ((((twistHom 2 n r s)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [← map_inv]
    change (((s⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φ)ᵀ = _
    rw [hsinv, hmapsc, Matrix.transpose_smul, Matrix.transpose_one]
    simp [scal, φ, iterateFrobenius_def]

omit [Fintype K] in
/-- **Central scalars on `V^{[r]}` and `V^{[r]*}`** (`family:binary-acyclic`): a scalar `c ≠ 1` of
norm one is central in `U(σ, H)` and acts by `c^{± 2^r} ≠ 1`, so `H^1(U(σ, H), V^{[r]}) = 0` and
`H^1(U(σ, H), V^{[r]*}) = 0`. -/
theorem u_vec_h1 (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (r : ℕ) (d : Bool) : H1Zero ((matRep (twistDualHom 2 n r d)).comp (uG σ H).subtype) := by
  obtain ⟨hσ, hσσ, -, -⟩ := hV
  obtain ⟨c, hc0, hcσ, hc1⟩ := exists_norm_one_ne_one σ hσ hσσ
  obtain ⟨s, hsc, hs⟩ := exists_central_scalar σ H c hc0 hcσ
  have hμ1 : IsUnit (scal r d c - 1) := isUnit_iff_ne_zero.2 (sub_ne_zero.2 (scal_ne_one hc1))
  have key := h1QuotZero_of_central_scalar ((matRep (twistDualHom 2 n r d)).comp (uG σ H).subtype)
    (N := ⊤) (P := ⊥) s hs _ hμ1 fun x _ => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, matRep_apply,
        twistDual_scalar (s : GL (Fin n) K) hc0 hsc, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self]
      exact Submodule.zero_mem _
  rwa [Submodule.top_toAddSubgroup, Submodule.bot_toAddSubgroup] at key

/-- **`H^1(SU(σ, H), V^{[r]}) = 0` and `H^1(SU(σ, H), V^{[r]*}) = 0`** for `n ≥ 5`: central
scalars of `U(σ, H)` (`u_vec_h1`) and `family:unitary-h1-transfer` in an orthonormal basis
(`unitary_frame`, `vec_weights`, `P6bC2BA.h1Zero_su_of_u`). -/
theorem su_vec_h1 (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (hn : 5 ≤ n) (r : ℕ) (d : Bool) :
    H1Zero ((matRep (twistDualHom 2 n r d)).comp (suG σ H).subtype) := by
  obtain ⟨P, hP⟩ := unitary_frame σ H hV
  exact h1Zero_su_of_u σ hV.1 hV.2.1 H P hP _ 1 (vec_weights σ H P hP r d) (by omega)
    (u_vec_h1 σ H hV r d)

end GroupIso.W4PrB
