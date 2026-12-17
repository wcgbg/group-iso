import GroupIso.Classical.CharTwo.Orthogonal

/-!
# Characteristic two (Appendix C.4): part QuadCoords

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix

/-! ## Quadratic forms in characteristic two, in coordinates -/

section QuadCoords

variable {K : Type} [Field K] {n : ℕ}

theorem polarMat_eq_toMatrix₂' (Q : QuadraticForm K (Fin n → K)) :
    polarMat Q = LinearMap.toMatrix₂' K (QuadraticMap.polarBilin Q) := by
  ext i j; simp [polarMat, QuadraticMap.polarBilin_apply_apply]

/-- `b_Q(x, y) = xᵀ J y` for the polar Gram matrix `J`. -/
theorem polar_eq_dot (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    QuadraticMap.polar Q x y = x ⬝ᵥ (polarMat Q).mulVec y := by
  rw [polarMat_eq_toMatrix₂', ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  rfl

theorem polarMat_transpose (Q : QuadraticForm K (Fin n → K)) : (polarMat Q)ᵀ = polarMat Q := by
  ext i j; simp [polarMat, QuadraticMap.polar_comm]

theorem polarMat_diag [CharP K 2] (Q : QuadraticForm K (Fin n → K)) (i : Fin n) :
    polarMat Q i i = 0 := by
  simp [polarMat, QuadraticMap.polar_self, CharTwo.two_eq_zero]

theorem polarMat_det_ne_zero (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) : (polarMat Q).det ≠ 0 := by
  rw [← Matrix.nondegenerate_iff_det_ne_zero, polarMat_eq_toMatrix₂',
    LinearMap.nondegenerate_toMatrix₂'_iff]
  exact hV

/-- `Q(v) = vᵀ U v` for the upper-triangular matrix `U = qMat Q`. -/
theorem quad_eq_dot (Q : QuadraticForm K (Fin n → K)) (v : Fin n → K) :
    Q v = v ⬝ᵥ (qMat Q).mulVec v := by
  have hU : qMat Q = LinearMap.toMatrix₂' K (Q.toBilin (Pi.basisFun K (Fin n))) := by
    ext i j
    rw [LinearMap.toMatrix₂'_apply, ← Pi.basisFun_apply K, ← Pi.basisFun_apply K,
      QuadraticMap.toBilin_apply]
    simp [qMat]
  conv_lhs => rw [← QuadraticMap.toQuadraticMap_toBilin Q (Pi.basisFun K (Fin n))]
  rw [hU, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  rfl

theorem qMat_add_transpose [CharP K 2] (Q : QuadraticForm K (Fin n → K)) :
    qMat Q + (qMat Q)ᵀ = polarMat Q := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, qMat, polarMat]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', not_lt.2 h.le]
  · simp [QuadraticMap.polar_self, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]
  · simp [h, h.ne, h.ne', not_lt.2 h.le, QuadraticMap.polar_comm]

theorem sqX_qRepX [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) : sqX (qRepX Q) = omegaMat (polarMat Q) := by
  have hJ := polarMat_det_ne_zero Q hV
  have hJu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 hJ
  have hsym : ((polarMat Q)⁻¹)ᵀ = (polarMat Q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, polarMat_transpose]
  show qRepX Q + (qRepX Q)ᵀ = (polarMat Q)⁻¹
  simp only [qRepX, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
  rw [← Matrix.mul_add, ← Matrix.add_mul, qMat_add_transpose, Matrix.mul_nonsing_inv _ hJu,
    Matrix.mul_one]


theorem mem_altSub_iff [CharP K 2] (Y : Matrix (Fin n) (Fin n) K) :
    Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ↔ Yᵀ = Y ∧ ∀ i, Y i i = 0 := by
  constructor
  · rintro ⟨Z, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · show (Z + Zᵀ)ᵀ = Z + Zᵀ
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · show (Z + Zᵀ) i i = 0
      simp [CharTwo.add_self_eq_zero]
  · rintro ⟨hs, hd⟩
    refine ⟨Matrix.of fun i j => if i < j then Y i j else 0, ?_⟩
    ext i j
    show (if i < j then Y i j else 0) + (if j < i then Y j i else 0) = Y i j
    have hji : Y j i = Y i j := by
      have := congrFun (congrFun hs i) j
      simpa using this
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hd]
    · simp [h, not_lt.2 h.le, hji]

theorem transpose_eq_of_sqX_eq_zero [CharP K 2] {Y : Matrix (Fin n) (Fin n) K}
    (h : sqX Y = 0) : Yᵀ = Y := by
  ext i j
  have := congrFun (congrFun h j) i
  change Y j i + Y i j = 0 at this
  rw [Matrix.transpose_apply]
  have h2 := eq_neg_of_add_eq_zero_left this
  rwa [CharTwo.neg_eq] at h2

/-- An isometry of `Q` preserves the polar Gram matrix: `gᵀ J g = J`. -/
theorem oG_gram (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    ((g : Matrix (Fin n) (Fin n) K))ᵀ * polarMat Q * g = polarMat Q := by
  apply (Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K)).injective
  refine LinearMap.ext₂ fun x y => ?_
  rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', ← polar_eq_dot,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← polar_eq_dot]
  have hg' : ∀ v, Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v := hg
  simp only [QuadraticMap.polar, ← Matrix.mulVec_add, hg']

/-- `g J⁻¹ gᵀ = J⁻¹` for an isometry `g`. -/
theorem oG_inv_gram (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    (g : Matrix (Fin n) (Fin n) K) * (polarMat Q)⁻¹ * (g : Matrix (Fin n) (Fin n) K)ᵀ =
      (polarMat Q)⁻¹ := by
  have hJu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)
  set G := (g : Matrix (Fin n) (Fin n) K)
  set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have h1 : G * Gi = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hG := oG_gram Q hg
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc G * (polarMat Q)⁻¹ * Gᵀ * polarMat Q
      = G * (polarMat Q)⁻¹ * (Gᵀ * polarMat Q * G) * Gi := by
        simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = 1 := by
        rw [hG, Matrix.mul_assoc G, Matrix.nonsing_inv_mul _ hJu, Matrix.mul_one, h1]

theorem diag_conj (A X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (A * X * Aᵀ) i i = A i ⬝ᵥ X *ᵥ A i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `wᵀ X w = Q(J⁻¹ w)` for the quadratic representative `X = J⁻¹ U J⁻¹`. -/
theorem qRepX_quad (Q : QuadraticForm K (Fin n → K)) (w : Fin n → K) :
    w ⬝ᵥ qRepX Q *ᵥ w = Q ((polarMat Q)⁻¹ *ᵥ w) := by
  have hsym : ((polarMat Q)⁻¹)ᵀ = (polarMat Q)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, polarMat_transpose]
  rw [quad_eq_dot, qRepX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

/-- **`family:dickson`**, first part: `g X gᵀ - X ∈ A` for `g ∈ O(Q)`. -/
theorem dickson_mem_altSub [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    (g : Matrix (Fin n) (Fin n) K) * qRepX Q * (g : Matrix (Fin n) (Fin n) K)ᵀ - qRepX Q ∈
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  set G := (g : Matrix (Fin n) (Fin n) K)
  rw [mem_altSub_iff]
  refine ⟨transpose_eq_of_sqX_eq_zero ?_, fun i => ?_⟩
  · have hx := sqX_qRepX Q hV
    change qRepX Q + (qRepX Q)ᵀ = (polarMat Q)⁻¹ at hx
    change (G * qRepX Q * Gᵀ - qRepX Q) + (G * qRepX Q * Gᵀ - qRepX Q)ᵀ = 0
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have : G * qRepX Q * Gᵀ - qRepX Q + (G * ((qRepX Q)ᵀ * Gᵀ) - (qRepX Q)ᵀ) =
        G * (qRepX Q + (qRepX Q)ᵀ) * Gᵀ - (qRepX Q + (qRepX Q)ᵀ) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    rw [this, hx, oG_inv_gram Q hV hg, sub_self]
  · rw [Matrix.sub_apply, diag_conj, sub_eq_zero]
    have hX : qRepX Q i i = Pi.single i 1 ⬝ᵥ qRepX Q *ᵥ Pi.single i 1 := by
      simp
    rw [hX, qRepX_quad, qRepX_quad]
    -- `J⁻¹ (row i of g) = g⁻¹ J⁻¹ e_i`
    have hrow : G i = Gᵀ *ᵥ Pi.single i 1 := by
      ext k; simp
    set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have h2 : Gi * G = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    have hJG : (polarMat Q)⁻¹ * Gᵀ = Gi * (polarMat Q)⁻¹ := by
      calc (polarMat Q)⁻¹ * Gᵀ = Gi * (G * (polarMat Q)⁻¹ * Gᵀ) := by
            simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
        _ = Gi * (polarMat Q)⁻¹ := by rw [oG_inv_gram Q hV hg]
    rw [hrow, Matrix.mulVec_mulVec, hJG, ← Matrix.mulVec_mulVec]
    have hgi : g⁻¹ ∈ oG Q := (oG Q).inv_mem hg
    exact hgi _

/-- `ℓ(W + Wᵀ) = tr(W J)` for a symmetric `J` with zero diagonal. -/
theorem ellMat_sqX (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = J) (hJd : ∀ i, J i i = 0)
    (W : Matrix (Fin n) (Fin n) K) : ellMat J (sqX W) = Matrix.trace (W * J) := by
  have hJs : ∀ i j, J j i = J i j := fun i j => by simpa using congrFun (congrFun hJ i) j
  change (∑ i, ∑ j, if i < j then (W + Wᵀ) i j * J i j else 0) = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, add_mul]
  have e1 : ∀ i j, (if i < j then W i j * J i j + W j i * J i j else 0) =
      (if i < j then W i j * J i j else 0) + (if i < j then W j i * J i j else 0) := by
    intro i j; split <;> simp
  have e2 : ∀ i j, W i j * J j i =
      (if i < j then W i j * J i j else 0) + (if j < i then W i j * J j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le, hJs]
    · simp [hJd]
    · simp [h, not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e2 i j]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- `ℓ` is invariant under isometries on `A`. -/
theorem ellMat_conj (Q : QuadraticForm K (Fin n → K)) [CharP K 2] {g : GL (Fin n) K}
    (hg : g ∈ oG Q) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ellMat (polarMat Q) ((g : Matrix (Fin n) (Fin n) K) * a * (g : Matrix (Fin n) (Fin n) K)ᵀ) =
      ellMat (polarMat Q) a := by
  obtain ⟨Z, rfl⟩ := ha
  set G := (g : Matrix (Fin n) (Fin n) K)
  have hc : G * sqX Z * Gᵀ = sqX (G * Z * Gᵀ) := by
    change G * (Z + Zᵀ) * Gᵀ = G * Z * Gᵀ + (G * Z * Gᵀ)ᵀ
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hc, ellMat_sqX _ (polarMat_transpose Q) (polarMat_diag Q),
    ellMat_sqX _ (polarMat_transpose Q) (polarMat_diag Q), Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, oG_gram Q hg]

/-- The matrix coefficient `φ(g) = ℓ(g X gᵀ - X)`. -/
noncomputable def dickPhi (Q : QuadraticForm K (Fin n → K)) (g : GL (Fin n) K) : K :=
  ellMat (polarMat Q) ((g : Matrix (Fin n) (Fin n) K) * qRepX Q *
    (g : Matrix (Fin n) (Fin n) K)ᵀ - qRepX Q)

theorem dickPhi_mul [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) {g h : GL (Fin n) K} (hg : g ∈ oG Q) (hh : h ∈ oG Q) :
    dickPhi Q (g * h) = dickPhi Q g + dickPhi Q h := by
  set G := (g : Matrix (Fin n) (Fin n) K)
  set H := (h : Matrix (Fin n) (Fin n) K)
  have e : G * H * qRepX Q * (G * H)ᵀ - qRepX Q =
      G * (H * qRepX Q * Hᵀ - qRepX Q) * Gᵀ + (G * qRepX Q * Gᵀ - qRepX Q) := by
    simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  simp only [dickPhi, Units.val_mul]
  rw [e, map_add, ellMat_conj Q hg (dickson_mem_altSub Q hV hh), add_comm]

/-- A vector with `Q(v) ≠ 0` exists when `n > 0`. -/
theorem exists_quad_ne_zero (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) : ∃ v, Q v ≠ 0 := by
  by_contra h
  push Not at h
  have : polarMat Q = 0 := by
    ext i j; simp [polarMat, QuadraticMap.polar, h]
  have hne := polarMat_det_ne_zero Q hV
  rw [this] at hne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hne Matrix.det_zero

section Reflection

variable [CharP K 2] (Q : QuadraticForm K (Fin n → K))

/-- The orthogonal reflection (transvection) `w ↦ w + Q(v)⁻¹ b(v, w) v` as a matrix. -/
noncomputable def reflMat (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + (Q v)⁻¹ • vecMulVec v (polarMat Q *ᵥ v)

theorem polarMat_mulVec_dot_self (v : Fin n → K) : (polarMat Q *ᵥ v) ⬝ᵥ v = 0 := by
  rw [dotProduct_comm, ← polar_eq_dot]
  simp [QuadraticMap.polar_self, CharTwo.two_eq_zero]

theorem reflMat_mul_self (v : Fin n → K) : reflMat Q v * reflMat Q v = 1 := by
  have hM : vecMulVec v (polarMat Q *ᵥ v) * vecMulVec v (polarMat Q *ᵥ v) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, polarMat_mulVec_dot_self, zero_smul]
    ext i j; simp [vecMulVec_apply]
  simp only [reflMat, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hM, smul_zero, add_zero, add_assoc]
  rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- The reflection as an element of `GL(n, K)`. -/
noncomputable def reflGL (v : Fin n → K) : GL (Fin n) K :=
  ⟨reflMat Q v, reflMat Q v, reflMat_mul_self Q v, reflMat_mul_self Q v⟩

omit [CharP K 2] in
theorem reflMat_mulVec (v w : Fin n → K) :
    reflMat Q v *ᵥ w = w + ((Q v)⁻¹ * QuadraticMap.polar Q w v) • v := by
  rw [reflMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul, polar_eq_dot, dotProduct_comm w]

theorem reflGL_mem (v : Fin n → K) (hv : Q v ≠ 0) : reflGL Q v ∈ oG Q := by
  intro w
  change Q (reflMat Q v *ᵥ w) = Q w
  rw [reflMat_mulVec, QuadraticMap.map_add Q, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
  have h1 : (Q v)⁻¹ * Q v = 1 := inv_mul_cancel₀ hv
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  set a := (Q v)⁻¹
  set p := QuadraticMap.polar Q w v
  linear_combination (a * p * p) * h1 + (a * p * p) * h2

theorem reflGL_not_dicksonEven (hV : (ClForm.orthogonal Q).Valid) (v : Fin n → K)
    (hv : Q v ≠ 0) : ¬dicksonEven (reflGL Q v) := by
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, QuadraticMap.map_zero])
  have hu0 : polarMat Q *ᵥ v ≠ 0 := fun h =>
    hv0 (Matrix.mulVec_injective_of_det_ne_zero (polarMat_det_ne_zero Q hV)
      (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨k, hk⟩ : ∃ k, (polarMat Q *ᵥ v) k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (funext h)
  have himg : ∀ w, (1 - reflMat Q v) *ᵥ w = (-((Q v)⁻¹ * QuadraticMap.polar Q w v)) • v := by
    intro w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, reflMat_mulVec, neg_smul]; abel
  have hrange : LinearMap.range (1 - reflMat Q v).mulVecLin = K ∙ v := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, himg]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hp : QuadraticMap.polar Q (Pi.single k 1) v = (polarMat Q *ᵥ v) k := by
        rw [polar_eq_dot, single_one_dotProduct]
      have hc : -((Q v)⁻¹ * QuadraticMap.polar Q (Pi.single k 1) v) ≠ 0 := by
        rw [hp]; exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hv) hk)
      refine ⟨(-((Q v)⁻¹ * QuadraticMap.polar Q (Pi.single k 1) v))⁻¹ • Pi.single k 1, ?_⟩
      rw [map_smul, Matrix.mulVecLin_apply, himg, smul_smul, inv_mul_cancel₀ hc, one_smul]
  intro he
  unfold dicksonEven Matrix.rank at he
  have : (1 - ((reflGL Q v : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) = 1 - reflMat Q v := rfl
  rw [this, hrange, finrank_span_singleton hv0] at he
  exact Nat.not_even_one he

theorem dickPhi_refl (hV : (ClForm.orthogonal Q).Valid) (v : Fin n → K) (hv : Q v ≠ 0) :
    dickPhi Q (reflGL Q v) = 1 := by
  have hJu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)
  set J := polarMat Q
  set u := J *ᵥ v
  set a := (Q v)⁻¹
  set X := qRepX Q
  set N : Matrix (Fin n) (Fin n) K := a • vecMulVec v u
  have hR : ((reflGL Q v : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 + N := rfl
  have hXt : Xᵀ = X + J⁻¹ := by
    have hx := sqX_qRepX Q hV
    change X + Xᵀ = J⁻¹ at hx
    ext i j
    have := congrFun (congrFun hx i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at this ⊢
    linear_combination this - X i j * (CharTwo.two_eq_zero : (2 : K) = 0)
  have hJv : J⁻¹ *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mulVec]
  have huXu : u ⬝ᵥ X *ᵥ u = Q v := by rw [qRepX_quad, hJv]
  have hNt : Nᵀ = a • vecMulVec u v := by
    simp [N, Matrix.transpose_smul]
  have hJN : J⁻¹ * Nᵀ = a • vecMulVec v v := by
    rw [hNt, Matrix.mul_smul, Matrix.mul_vecMulVec, hJv]
  have haQ : a * Q v = 1 := inv_mul_cancel₀ hv
  have hNXN : N * X * Nᵀ = a • vecMulVec v v := by
    rw [hNt]
    simp only [N, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, huXu]
    have : vecMulVec v (Q v • v) = Q v • vecMulVec v v := by
      ext i j; simp [vecMulVec_apply]; ring
    rw [this, smul_smul, mul_assoc, haQ, mul_one]
  have hc : (1 + N) * X * (1 + N)ᵀ - X = sqX (N * X) := by
    change _ = N * X + (N * X)ᵀ
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hXt]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [hNXN, ← hJN]
    abel
  have htr : Matrix.trace (N * X * J) = 1 := by
    simp only [N, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul,
      Matrix.trace_vecMulVec, smul_eq_mul]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, huXu, haQ]
  rw [dickPhi, hR, hc, ellMat_sqX _ (polarMat_transpose Q) (polarMat_diag Q), htr]

end Reflection

/-- **`family:dickson`**, second part: in the stable range, `ℓ(g X gᵀ - X)` is the Dickson
invariant `rank(I - g) mod 2`, from Taylor's description of `Ω(Q)` and the Dickson homomorphism. -/
theorem dickPhi_eq [CharP K 2] [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    dickPhi Q g = if Even (1 - (g : Matrix (Fin n) (Fin n) K)).rank then 0 else 1 := by
  -- `φ` vanishes on `Ω(Q) = [O(Q), O(Q)]`
  have hφ1 : dickPhi Q 1 = 0 := by simp [dickPhi]
  have hφinv : ∀ a ∈ oG Q, dickPhi Q a⁻¹ = - dickPhi Q a := by
    intro a ha
    have := dickPhi_mul Q hV ha ((oG Q).inv_mem ha)
    rw [mul_inv_cancel, hφ1] at this
    linear_combination -this
  let S : Subgroup (GL (Fin n) K) :=
    { carrier := {a | a ∈ oG Q ∧ dickPhi Q a = 0}
      one_mem' := ⟨(oG Q).one_mem, hφ1⟩
      mul_mem' := fun {a b} ha hb => ⟨(oG Q).mul_mem ha.1 hb.1, by
        rw [dickPhi_mul Q hV ha.1 hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨(oG Q).inv_mem ha.1, by rw [hφinv a ha.1, ha.2, neg_zero]⟩ }
  have hΩ : omegaG Q ≤ S := by
    refine Subgroup.commutator_le.2 fun a ha b hb => ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact (oG Q).mul_mem ((oG Q).mul_mem ((oG Q).mul_mem ha hb) ((oG Q).inv_mem ha))
        ((oG Q).inv_mem hb)
    · have hab := (oG Q).mul_mem ha hb
      have habi := (oG Q).mul_mem hab ((oG Q).inv_mem ha)
      rw [commutatorElement_def, dickPhi_mul Q hV habi ((oG Q).inv_mem hb),
        dickPhi_mul Q hV hab ((oG Q).inv_mem ha), dickPhi_mul Q hV ha hb, hφinv a ha,
        hφinv b hb]
      ring
  have hker := GroupIso.Cited.taylor92_omega_two Q hV hS
  split_ifs with he
  · have : g ∈ omegaG Q := by
      have hmem : g ∈ dicksonKer Q := ⟨hg, he⟩
      rw [← hker] at hmem
      exact hmem
    exact (hΩ this).2
  · obtain ⟨v, hv⟩ := exists_quad_ne_zero Q hV (by have := hS.1; omega)
    have hr := reflGL_mem Q v hv
    have hro := reflGL_not_dicksonEven Q hV v hv
    have hgr : dicksonEven (g * reflGL Q v) :=
      (GroupIso.Cited.taylor92_dickson_mul Q hV hS hg hr).2 (iff_of_false he hro)
    have hmem : g * reflGL Q v ∈ omegaG Q := by
      have : g * reflGL Q v ∈ dicksonKer Q := ⟨(oG Q).mul_mem hg hr, hgr⟩
      rw [← hker] at this
      exact this
    have h0 := (hΩ hmem).2
    rw [dickPhi_mul Q hV hg hr, dickPhi_refl Q hV v hv] at h0
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination h0 - h2

/-! ### Dimension counts for the orthogonal quotient maps -/

theorem sqX_sqX [CharP K 2] (Y : Matrix (Fin n) (Fin n) K) : sqX (sqX Y) = 0 := by
  change (Y + Yᵀ) + (Y + Yᵀ)ᵀ = 0
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [show Y i j + Y j i + (Y j i + Y i j) = (Y i j + Y j i) + (Y i j + Y j i) by ring]
  exact CharTwo.add_self_eq_zero _

theorem altSub_le_symSub [CharP K 2] :
    (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ symSub := by
  rintro _ ⟨Y, rfl⟩
  exact sqX_sqX Y

theorem finrank_sup_span_singleton {W : Submodule K (Matrix (Fin n) (Fin n) K)}
    {x : Matrix (Fin n) (Fin n) K} (hx : x ∉ W) :
    Module.finrank K ↥(W ⊔ K ∙ x) = Module.finrank K W + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have hinf : W ⊓ K ∙ x = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyW, hy⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hyW) hx
  have := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ x)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at this
  exact this

theorem finrank_symSub [CharP K 2] :
    Module.finrank K (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) =
      Module.finrank K (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) + n := by
  let d : (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) →ₗ[K] (Fin n → K) :=
    (Matrix.diagLinearMap (Fin n) K K).comp (symSub : Submodule K _).subtype
  have hrange : LinearMap.range d = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine ⟨⟨Matrix.diagonal w, ?_⟩, ?_⟩
    · change Matrix.diagonal w + (Matrix.diagonal w)ᵀ = 0
      rw [Matrix.diagonal_transpose]
      ext i j
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
    · ext i; simp [d]
  have hker : LinearMap.ker d = (altSub : Submodule K _).comap (symSub : Submodule K _).subtype := by
    ext ⟨Y, hY⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_altSub_iff]
    have hYt : Yᵀ = Y := transpose_eq_of_sqX_eq_zero hY
    constructor
    · intro h
      exact ⟨hYt, fun i => congrFun h i⟩
    · rintro ⟨-, h⟩
      funext i
      exact h i
  have := LinearMap.finrank_range_add_finrank_ker d
  rw [hrange, finrank_top, Module.finrank_fin_fun, hker,
    (Submodule.comapSubtypeEquivOfLe altSub_le_symSub).finrank_eq] at this
  omega

theorem polPair_vecMulVec (J Y : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    polPair J Y (vecMulVec v v) = (J *ᵥ v) ⬝ᵥ Y *ᵥ (J *ᵥ v) := by
  have inner : ∀ a b, (∑ c, ∑ d, Y a b * vecMulVec v v c d * J a c * J b d) =
      (J *ᵥ v) a * Y a b * (J *ᵥ v) b := by
    intro a b
    simp only [vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp only [polPair, inner]
  set u := J *ᵥ v
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem fQ_vecMulVec (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (v : Fin n → K) : fQ (polarMat Q) (qRepX Q) (vecMulVec v v) = Q v := by
  have hJu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)
  change polPair _ _ _ = _
  rw [polPair_vecMulVec, qRepX_quad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu,
    Matrix.one_mulVec]

/-- `↥(p.prod q) ≃ₗ ↥p × ↥q`. -/
def subProdEquiv {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (p : Submodule K M) (q : Submodule K N) : ↥(p.prod q) ≃ₗ[K] ↥p × ↥q where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.2 ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_subProd {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K M] [FiniteDimensional K N] (p : Submodule K M) (q : Submodule K N) :
    Module.finrank K ↥(p.prod q) = Module.finrank K p + Module.finrank K q := by
  rw [(subProdEquiv p q).finrank_eq, Module.finrank_prod]

theorem omegaMat_ne_zero (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) : omegaMat (polarMat Q) ≠ 0 := by
  have hJu : IsUnit (polarMat Q).det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := Matrix.mul_nonsing_inv (polarMat Q) hJu
  rw [show (polarMat Q)⁻¹ = 0 from h, Matrix.mul_zero] at h1
  exact zero_ne_one h1

end QuadCoords

end GroupIso.Classical
