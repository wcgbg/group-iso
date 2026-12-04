import GroupIso.Classical.P6bPrCubA.TPair

/-!
# Helpers for `binary_distinct_factors`: special linear and symplectic factors are `Rich`

Namespace `GroupIso.Classical.P6bPrCubA`. Transvection pairs as elements of `GL(n, K)`
(`tpairGL`, characteristic 2), a criterion for membership in the isometry group of a form
(`mem_formStab_of`), and `Rich` for `SL(n, K)` (`rich_linear`: elementary transvections
`1 + E_ab`, `1 + E_ba`) and `Sp(J)` (`rich_symplectic`: symplectic transvections
`x ↦ x + b(x, v) v`, `x ↦ x + b(x, w) w` with `b(v, w) = 1`). Elementary.
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical

section GLPair

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

theorem tv_mul_self {v p : Fin n → K} (h : p ⬝ᵥ v = 0) : tv v p * tv v p = 1 := by
  apply mat_ext
  intro u
  rw [← Matrix.mulVec_mulVec, tv_mulVec, tv_mulVec, dotProduct_add, dotProduct_smul, h,
    smul_eq_mul, mul_zero, add_zero, Matrix.one_mulVec, add_assoc, ← add_smul,
    CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- A transvection `1 + v pᵀ` with `p·v = 0`, an involution in characteristic 2. -/
noncomputable def tvGL (v p : Fin n → K) (h : p ⬝ᵥ v = 0) : GL (Fin n) K :=
  ⟨tv v p, tv v p, tv_mul_self h, tv_mul_self h⟩

theorem det_tv {v p : Fin n → K} (h : p ⬝ᵥ v = 0) : (tv v p).det = 1 := by
  have h1 := congrArg Matrix.det (tv_mul_self h)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  set d := (tv v p).det
  have : (d + 1) * (d + 1) = 0 := by linear_combination h1 + (1 + d) * h2
  have hd : d + 1 = 0 := mul_self_eq_zero.1 this
  have : d = -1 := eq_neg_of_add_eq_zero_left hd
  rw [this, CharTwo.neg_eq]

/-- The transvection pair as an element of `GL(n, K)`. -/
noncomputable def tpairGL {v w p q : Fin n → K} (h : TQ v w p q) : GL (Fin n) K :=
  tvGL v p h.1 * tvGL w q h.2.1

theorem tpairGL_coe {v w p q : Fin n → K} (h : TQ v w p q) :
    (tpairGL h : Matrix (Fin n) (Fin n) K) = tpair v w p q := rfl

theorem tpairGL_pow_three {v w p q : Fin n → K} (h : TQ v w p q) : tpairGL h ^ 3 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, tpairGL_coe, tpair_pow_three h, Units.val_one])

theorem tpairGL_moves {v w p q : Fin n → K} (h : TQ v w p q) {u : Fin n → K}
    (hu : p ⬝ᵥ u ≠ 0 ∨ q ⬝ᵥ u ≠ 0) : (tpairGL h : Matrix (Fin n) (Fin n) K) *ᵥ u ≠ u := by
  rw [tpairGL_coe]
  exact tpair_mul_self_mulVec_ne h hu

theorem tpairGL_moves_transpose {v w p q : Fin n → K} (h : TQ v w p q) {u : Fin n → K}
    (hu : w ⬝ᵥ u ≠ 0 ∨ v ⬝ᵥ u ≠ 0) : (tpairGL h : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ u ≠ u := by
  rw [tpairGL_coe, tpair_transpose]
  exact tpair_mul_self_mulVec_ne (tq_transpose h) hu

theorem det_tpairGL {v w p q : Fin n → K} (h : TQ v w p q) :
    Matrix.GeneralLinearGroup.det (tpairGL h) = 1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, tpairGL_coe, tpair, Matrix.det_mul,
    det_tv h.1, det_tv h.2.1, mul_one, Units.val_one]

end GLPair

/-! ## Linear algebra -/

section LA

variable {K : Type} [Field K] {n : ℕ}

theorem exists_dot_eq_one {a : Fin n → K} (ha : a ≠ 0) : ∃ y, a ⬝ᵥ y = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  exact ⟨Pi.single k (a k)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hk]⟩

/-- Membership in the isometry group of a sesquilinear form, from the form identity. -/
theorem mem_formStab_of (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) (g : GL (Fin n) K)
    (hg : ∀ a b : Fin n → K, (fun i => σ (((g : Matrix (Fin n) (Fin n) K) *ᵥ a) i)) ⬝ᵥ
      J *ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ b) = (fun i => σ (a i)) ⬝ᵥ J *ᵥ b) :
    g ∈ formStab σ J := by
  show (((g : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * J * (g : Matrix (Fin n) (Fin n) K) = J
  have hc : ∀ (M : Matrix (Fin n) (Fin n) K) (j : Fin n),
      M *ᵥ Pi.single j 1 = fun k => M k j := by
    intro M j; funext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine Matrix.ext fun i j => ?_
  have h := hg (Pi.single i 1) (Pi.single j 1)
  have e1 : (fun k => σ ((Pi.single i (1 : K) : Fin n → K) k)) = Pi.single i 1 := by
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [e1, single_one_dotProduct, hc, hc, hc] at h
  beta_reduce at h
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end LA

/-! ## Special linear factors -/

section Linear

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- **`SL(n, K)` is `Rich`** (`n ≥ 2`): the pair `(1 + E_ab)(1 + E_ba)`, with `u_a ≠ 0`. -/
theorem rich_linear (hn : 2 ≤ n) : Rich (ClForm.linear : ClForm K n) := by
  intro u hu
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b ≠ a := by
    by_cases h0 : (a : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by rw [← h])⟩
  have hTQ : TQ (Pi.single a (1 : K)) (Pi.single b 1) (Pi.single b 1) (Pi.single a 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dotProduct_single, hb, Ne.symm hb]
  have hmem : tpairGL hTQ ∈ (ClForm.linear : ClForm K n).derived := by
    show tpairGL hTQ ∈ (Matrix.GeneralLinearGroup.det).ker
    rw [MonoidHom.mem_ker]
    exact det_tpairGL hTQ
  have hau : (Pi.single a (1 : K)) ⬝ᵥ u ≠ 0 := by rw [single_one_dotProduct]; exact ha
  exact ⟨⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves hTQ (Or.inr hau)⟩,
    ⟨_, hmem, tpairGL_pow_three hTQ, tpairGL_moves_transpose hTQ (Or.inr hau)⟩⟩

end Linear

/-! ## Symplectic factors -/

section Symplectic

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
/-- An alternating Gram matrix: `x·Jx = 0`. -/
theorem alt_self (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0)
    (x : Fin n → K) : x ⬝ᵥ J *ᵥ x = 0 := by
  have hJs : ∀ i j, J j i = - J i j := fun i j => by
    have := congrFun (congrFun hJ i) j
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have key : ∀ i j : Fin n, x i * (J i j * x j) =
      (if i < j then x i * (J i j * x j) else 0) - (if j < i then x j * (J j i * x i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hJd]
    · simp [h, not_lt.2 h.le, hJs i j]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then x j * (J j i * x i) else 0), sub_self]

omit [CharP K 2] in
theorem alt_skew (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J) (x y : Fin n → K) :
    x ⬝ᵥ J *ᵥ y = - (y ⬝ᵥ J *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hJ, Matrix.vecMul_neg,
    dotProduct_neg, neg_neg, dotProduct_comm]

/-- A symplectic transvection `x ↦ x + b(x, v) v` lies in `Sp(J)`. -/
theorem tvGL_mem_spG (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0)
    (v : Fin n → K) (h : (J *ᵥ v) ⬝ᵥ v = 0) : tvGL v (J *ᵥ v) h ∈ spG J := by
  refine mem_formStab_of _ J _ fun a b => ?_
  simp only [RingHom.id_apply]
  show (tv v (J *ᵥ v) *ᵥ a) ⬝ᵥ J *ᵥ (tv v (J *ᵥ v) *ᵥ b) = a ⬝ᵥ J *ᵥ b
  have hc : ∀ z, (J *ᵥ v) ⬝ᵥ z = z ⬝ᵥ J *ᵥ v := fun z => dotProduct_comm _ _
  rw [tv_mulVec, tv_mulVec, hc, hc, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, alt_self J hJ hJd v, alt_skew J hJ v b]
  simp only [smul_eq_mul]
  ring

theorem tpairGL_mem_spG (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0)
    {v w : Fin n → K} (h : TQ v w (J *ᵥ v) (J *ᵥ w)) : tpairGL h ∈ spG J :=
  (spG J).mul_mem (tvGL_mem_spG J hJ hJd v h.1) (tvGL_mem_spG J hJ hJd w h.2.1)

/-- The relations of the symplectic pair `(x, y)` with `b(x, y) = 1`. -/
theorem tq_sympl (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0)
    {x y : Fin n → K} (hxy : x ⬝ᵥ J *ᵥ y = 1) : TQ x y (J *ᵥ x) (J *ᵥ y) := by
  have hc : ∀ a b, (J *ᵥ a) ⬝ᵥ b = b ⬝ᵥ J *ᵥ a := fun a b => dotProduct_comm _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, alt_self J hJ hJd]
  · rw [hc, alt_self J hJ hJd]
  · rw [hc, alt_skew J hJ, hxy, CharTwo.neg_eq]
  · rw [hc, hxy]

/-- **`Sp(J)` is `Rich`**: symplectic transvection pairs. -/
theorem rich_symplectic (J : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.symplectic J : ClForm K n).Valid) : Rich (ClForm.symplectic J : ClForm K n) := by
  obtain ⟨hJ, hJd, hJu⟩ := hV
  have hinj := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
  have hvJ : ∀ x : Fin n → K, x ≠ 0 → x ᵥ* J ≠ 0 := fun x hx h =>
    hx (hinj (show x ᵥ* J = 0 ᵥ* J by rw [h, Matrix.zero_vecMul]))
  -- a partner `y` of a nonzero `x`
  have partner : ∀ x : Fin n → K, x ≠ 0 → ∃ y, x ⬝ᵥ J *ᵥ y = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_dot_eq_one (hvJ x hx)
    exact ⟨y, by rw [Matrix.dotProduct_mulVec, hy]⟩
  intro u hu
  constructor
  · obtain ⟨x, hx⟩ := exists_dot_eq_one (hvJ u hu)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨y, hy⟩ := partner x hx0
    have hTQ := tq_sympl J hJ hJd hy
    refine ⟨tpairGL hTQ, tpairGL_mem_spG J hJ hJd hTQ, tpairGL_pow_three hTQ,
      tpairGL_moves hTQ (Or.inl ?_)⟩
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, hx]; exact one_ne_zero
  · obtain ⟨x, hx⟩ := exists_dot_eq_one hu
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨y, hy⟩ := partner x hx0
    have hTQ := tq_sympl J hJ hJd hy
    refine ⟨tpairGL hTQ, tpairGL_mem_spG J hJ hJd hTQ, tpairGL_pow_three hTQ,
      tpairGL_moves_transpose hTQ (Or.inr ?_)⟩
    rw [dotProduct_comm, hx]; exact one_ne_zero

end Symplectic

end GroupIso.Classical.P6bPrCubA
