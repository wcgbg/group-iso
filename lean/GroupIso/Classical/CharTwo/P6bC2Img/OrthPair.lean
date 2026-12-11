import GroupIso.Classical.CharTwo.Density
import GroupIso.Classical.OddWhole.Sym.Basic

/-!
# The tensor polar pairing and explicit elements of the orthogonal algebra `𝓑`

Helpers for `GroupIso.Classical.orthInjModels_spec` (`family:orthogonal-image`). On `T = Mat(n, K)` (characteristic two) the tensor polar pairing
`⟨Y, Z⟩ = tr(Yᵀ J Z J)` (`polPair`, here the bilinear map `pp J`) is symmetric and nondegenerate,
`x = 1 + τ` is self-adjoint with `x² = 0`, `A = im x` and `Γ = ker x` are mutually orthogonal, and,
with `ω = J⁻¹ = x X`,

* `y(Y) = ⟨Y, ω⟩ ω` (`yOp_eq`), so `y` is self-adjoint;
* `ℓ(a) = ⟨a, X⟩` for `a ∈ A` (`ell_alt`), so `ker ℓ = {a ∈ A : ⟨a, X⟩ = 0}`;
* `ℓ(ω) = m` for `n = 2m` (`ell_omega`);
* the orthogonal complements of `Γ`, `ω`, `ker ℓ` and `Γ ∩ X^⊥` are `A`, `K ω`, `Γ + K X` and
  `A + K X` (`perp_sym`, `perp_omega`, `perp_ellKer`, `perp_kerfQ`).

The rank-one operators `r_{u,v} : Y ↦ ⟨Y, v⟩ u` (`rk`) have adjoint `r_{v,u}`; we use the elements
`r_{u,v}` (`u, v ∈ Γ` with conditions, `rk_mem`) and `s_{u,v} = r_{u, x v} + r_{x u, v}`
(`u, v ∈ ω^⊥`, `sk_mem`) of `𝓑` (`orthAlg`), via the membership criterion `mem_orthAlg_of`.
-/

namespace GroupIso.Classical.P6bC2Img

open GroupIso.Classical Matrix

section Pairing

variable {K : Type} [Field K] {n : ℕ}

/-- The tensor polar pairing `polPair J` as a bilinear map. -/
def pp (J : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K :=
  LinearMap.mk₂ K (polPair J)
    (fun Y Y' Z => by simp only [polPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c Y Z => by
      simp only [polPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun Y Z Z' => by
      simp only [polPair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c Y Z => by
      simp only [polPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem pp_apply (J Y Z : Matrix (Fin n) (Fin n) K) : pp J Y Z = polPair J Y Z := rfl

/-- `⟨Y, Z⟩ = Σ_{a,b} Y_ab (J Z Jᵀ)_ab`. -/
theorem pp_eq_sum (J Y Z : Matrix (Fin n) (Fin n) K) :
    pp J Y Z = ∑ a, ∑ b, Y a b * (J * Z * Jᵀ) a b := by
  simp only [pp_apply, polPair, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mul_eq_trace' (P M : Matrix (Fin n) (Fin n) K) :
    ∑ a, ∑ b, P a b * M a b = Matrix.trace (Pᵀ * M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- `⟨Y, Z⟩ = tr(Yᵀ J Z Jᵀ)`. -/
theorem pp_eq_trace (J Y Z : Matrix (Fin n) (Fin n) K) :
    pp J Y Z = Matrix.trace (Yᵀ * (J * Z * Jᵀ)) := by
  rw [pp_eq_sum, sum_mul_eq_trace']

theorem sum_single (Y : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ∑ a, ∑ b, Y a b * Matrix.single i j (1 : K) a b = Y i j := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by
      rw [Matrix.single_apply_of_row_ne (Ne.symm ha), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Standing hypotheses on the polar Gram matrix `J` and the representative `X`
(`J` symmetric with zero diagonal and invertible, `x X = ω = J⁻¹`). -/
structure OD (J X : Matrix (Fin n) (Fin n) K) : Prop where
  symm : Jᵀ = J
  diag : ∀ i, J i i = 0
  unit : IsUnit J.det
  sqX_X : sqX X = omegaMat J

theorem od_of [CharP K 2] (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid) :
    OD (polarMat Q) (qRepX Q) :=
  ⟨polarMat_transpose Q, polarMat_diag Q, isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV),
    sqX_qRepX Q hV⟩

variable {J X : Matrix (Fin n) (Fin n) K}

theorem OD.omega_symm (h : OD J X) : (omegaMat J)ᵀ = omegaMat J := by
  rw [omegaMat, Matrix.transpose_nonsing_inv, h.symm]

theorem OD.J_omega (h : OD J X) : J * omegaMat J = 1 := Matrix.mul_nonsing_inv _ h.unit

theorem OD.omega_J (h : OD J X) : omegaMat J * J = 1 := Matrix.nonsing_inv_mul _ h.unit

theorem pp_comm (h : OD J X) (Y Z : Matrix (Fin n) (Fin n) K) : pp J Y Z = pp J Z Y := by
  rw [pp_eq_trace, pp_eq_trace, ← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h.symm]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [show Y * (J * (Zᵀ * J)) = (Y * J) * (Zᵀ * J) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pp_transpose (h : OD J X) (Y Z : Matrix (Fin n) (Fin n) K) :
    pp J Yᵀ Z = pp J Y Zᵀ := by
  rw [pp_eq_trace, pp_eq_trace, ← Matrix.trace_transpose (Yᵀ * _)]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h.symm]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `x` is self-adjoint. -/
theorem pp_sqX (h : OD J X) (Y Z : Matrix (Fin n) (Fin n) K) :
    pp J (sqX Y) Z = pp J Y (sqX Z) := by
  change pp J (Y + Yᵀ) Z = pp J Y (Z + Zᵀ)
  rw [map_add, map_add, LinearMap.add_apply, pp_transpose h]

theorem pp_sqX_sqX [CharP K 2] (h : OD J X) (Y Z : Matrix (Fin n) (Fin n) K) :
    pp J (sqX Y) (sqX Z) = 0 := by
  rw [pp_sqX h, sqX_sqX, map_zero]

/-- `J (J⁻¹ M J⁻¹) Jᵀ = M`. -/
theorem OD.conj_inv (h : OD J X) (M : Matrix (Fin n) (Fin n) K) :
    J * (omegaMat J * M * omegaMat J) * Jᵀ = M := by
  rw [h.symm]
  simp only [← Matrix.mul_assoc, h.J_omega, Matrix.one_mul]
  rw [Matrix.mul_assoc, h.omega_J, Matrix.mul_one]

/-- Nondegeneracy of the tensor polar pairing. -/
theorem pp_nondeg (h : OD J X) {Y : Matrix (Fin n) (Fin n) K} (hY : ∀ Z, pp J Y Z = 0) :
    Y = 0 := by
  ext i j
  have := hY (omegaMat J * Matrix.single i j 1 * omegaMat J)
  rwa [pp_eq_sum, h.conj_inv, sum_single] at this

theorem pp_nondeg' (h : OD J X) {Y : Matrix (Fin n) (Fin n) K} (hY : ∀ Z, pp J Z Y = 0) :
    Y = 0 :=
  pp_nondeg h fun Z => by rw [pp_comm h]; exact hY Z

theorem omega_ne_zero (h : OD J X) (hn : 0 < n) : omegaMat J ≠ 0 := by
  intro h0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := h.J_omega
  rw [h0, Matrix.mul_zero] at h1
  exact zero_ne_one h1

/-- `A ⊥ Γ`. -/
theorem pp_alt_sym [CharP K 2] (h : OD J X) {a γ : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) (hγ : γ ∈ symSub) :
    pp J a γ = 0 := by
  obtain ⟨Z, rfl⟩ := ha
  rw [pp_sqX h, show sqX γ = 0 from hγ, map_zero]

theorem pp_sym_alt [CharP K 2] (h : OD J X) {a γ : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) (hγ : γ ∈ symSub) :
    pp J γ a = 0 := by
  rw [pp_comm h]; exact pp_alt_sym h ha hγ

theorem omega_mem_alt (h : OD J X) :
    omegaMat J ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
  ⟨X, h.sqX_X⟩

theorem omega_mem_sym [CharP K 2] (h : OD J X) :
    omegaMat J ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
  altSub_le_symSub (omega_mem_alt h)

theorem sqX_omega [CharP K 2] (h : OD J X) : sqX (omegaMat J) = 0 := omega_mem_sym h

theorem pp_omega_omega [CharP K 2] (h : OD J X) : pp J (omegaMat J) (omegaMat J) = 0 :=
  pp_alt_sym h (omega_mem_alt h) (omega_mem_sym h)

/-- `ℓ(x Y) = ⟨Y, ω⟩`. -/
theorem ell_sqX (h : OD J X) (Y : Matrix (Fin n) (Fin n) K) :
    ellMat J (sqX Y) = pp J Y (omegaMat J) := by
  rw [ellMat_sqX J h.symm h.diag, pp_eq_trace, h.J_omega, Matrix.one_mul, h.symm,
    ← Matrix.trace_transpose, Matrix.transpose_mul, h.symm, Matrix.trace_mul_comm]

/-- `ℓ(a) = ⟨a, X⟩` on `A`. -/
theorem ell_alt (h : OD J X) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ellMat J a = pp J a X := by
  obtain ⟨Z, rfl⟩ := ha
  rw [ell_sqX h, pp_sqX h, h.sqX_X]

theorem mem_ellKer (h : OD J X) (a : Matrix (Fin n) (Fin n) K) :
    a ∈ ellKer J ↔ a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ∧ pp J a X = 0 := by
  unfold ellKer
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← ell_alt h h1]⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by rwa [ell_alt h h1]⟩⟩

theorem ellKer_le_sym [CharP K 2] (h : OD J X) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ ellKer J) : a ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
  altSub_le_symSub ((mem_ellKer h a).1 ha).1

/-- `y(Y) = ⟨Y, ω⟩ ω`. -/
theorem yOp_eq (h : OD J X) (Y : Matrix (Fin n) (Fin n) K) :
    yOp J Y = pp J Y (omegaMat J) • omegaMat J := by
  change ellMat J (sqX Y) • omegaMat J = _
  rw [ell_sqX h]

theorem exists_pp_omega_one (h : OD J X) (hn : 0 < n) :
    ∃ Y, pp J Y (omegaMat J) = 1 := by
  by_contra hc
  push Not at hc
  apply omega_ne_zero h hn
  refine pp_nondeg' h fun Z => ?_
  by_contra hZ
  exact hc ((pp J Z (omegaMat J))⁻¹ • Z) (by rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ hZ])

end Pairing

/-! ## Orthogonal complements -/

section Perp

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {J X : Matrix (Fin n) (Fin n) K}

/-- `Γ^⊥ ≤ A`. -/
theorem perp_sym (h : OD J X) {Y : Matrix (Fin n) (Fin n) K}
    (hY : ∀ γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), pp J Y γ = 0) :
    Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  have key : ∀ S : Matrix (Fin n) (Fin n) K, Sᵀ = S → ∑ a, ∑ b, Y a b * S a b = 0 := by
    intro S hS
    have hγ : omegaMat J * S * omegaMat J ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
      change _ + _ = (0 : Matrix (Fin n) (Fin n) K)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, h.omega_symm, hS, ← Matrix.mul_assoc]
      ext i j
      exact CharTwo.add_self_eq_zero _
    have := hY _ hγ
    rwa [pp_eq_sum, h.conj_inv] at this
  rw [mem_altSub_iff]
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    have := key (Matrix.single i j 1 + Matrix.single j i 1) (by
      rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm])
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, sum_single] at this
    rw [Matrix.transpose_apply]
    have h2 := eq_neg_of_add_eq_zero_left this
    rwa [CharTwo.neg_eq, eq_comm] at h2
  · have := key (Matrix.single i i 1) (Matrix.transpose_single i i 1)
    rwa [sum_single] at this

omit [CharP K 2] in
/-- `(ω^⊥)^⊥ = K ω`. -/
theorem perp_omega (h : OD J X) (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) K}
    (hY : ∀ Z, pp J Z (omegaMat J) = 0 → pp J Y Z = 0) : Y ∈ K ∙ omegaMat J := by
  obtain ⟨Y₀, hY₀⟩ := exists_pp_omega_one h hn
  rw [Submodule.mem_span_singleton]
  refine ⟨pp J Y Y₀, (sub_eq_zero.1 (pp_nondeg h fun Z => ?_)).symm⟩
  have hZ := hY (Z - pp J Z (omegaMat J) • Y₀) (by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hY₀, smul_eq_mul, mul_one,
      sub_self])
  rw [map_sub, map_smul, smul_eq_mul] at hZ
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pp_comm h (omegaMat J) Z]
  rw [sub_eq_zero] at hZ
  rw [hZ]; ring

omit [CharP K 2] in
/-- `(ker ℓ)^⊥ ≤ Γ + K X`. -/
theorem perp_ellKer (h : OD J X) (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) K}
    (hY : ∀ a ∈ ellKer J, pp J Y a = 0) :
    Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X := by
  have hx : sqX Y ∈ K ∙ omegaMat J := perp_omega h hn fun Z hZ => by
    rw [pp_sqX h]
    refine hY _ ((mem_ellKer h _).2 ⟨⟨Z, rfl⟩, ?_⟩)
    rw [pp_sqX h, h.sqX_X, hZ]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  refine Submodule.mem_sup.2 ⟨Y - c • X, ?_, c • X, Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self X), sub_add_cancel _ _⟩
  change sqX (Y - c • X) = 0
  rw [map_sub, map_smul, h.sqX_X, hc, sub_self]

/-- `(Γ ∩ X^⊥)^⊥ ≤ A + K X`, given `γ₀ ∈ Γ` with `⟨X, γ₀⟩ = 1`. -/
theorem perp_kerfQ (h : OD J X) {γ₀ : Matrix (Fin n) (Fin n) K}
    (hγ₀ : γ₀ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K))) (h1 : pp J X γ₀ = 1)
    {Y : Matrix (Fin n) (Fin n) K}
    (hY : ∀ γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), pp J X γ = 0 → pp J Y γ = 0) :
    Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X := by
  have ha : Y - pp J Y γ₀ • X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    refine perp_sym h fun γ hγ => ?_
    have := hY (γ - pp J X γ • γ₀) (Submodule.sub_mem _ hγ (Submodule.smul_mem _ _ hγ₀)) (by
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, this]
    ring
  exact Submodule.mem_sup.2 ⟨_, ha, pp J Y γ₀ • X, Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self X), sub_add_cancel _ _⟩

/-- `ω = Σ_k (q_k q'_kᵀ + q'_k q_kᵀ)` in a symplectic basis of the polar form, `n = 2 m'`
(copied, for a general index type `Fin n`, from `P6bC2Sq.omega_eq` on another branch). -/
theorem omega_eq_sum (h : OD J X) :
    ∃ (m' : ℕ) (q q' : Fin m' → Fin n → K), 2 * m' = n ∧
      omegaMat J = ∑ k, (vecMulVec (q k) (q' k) + vecMulVec (q' k) (q k)) ∧
      ∀ k, q k ⬝ᵥ J *ᵥ q' k = 1 := by
  have hJt : Jᵀ = -J := by
    rw [h.symm]; ext i j; simp [CharTwo.neg_eq]
  obtain ⟨m', Q, Q', hm', hQQ', hQ'Q, hQJ⟩ := P6Sym.exists_sympl_change J hJt h.diag h.unit
  refine ⟨m', fun k i => Q i (Sum.inl k), fun k i => Q i (Sum.inr k), hm', ?_, fun k => ?_⟩
  · set Ω : Matrix (Fin n) (Fin n) K :=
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

/-- `ℓ(ω) = m` for `n = 2m` (`family:sp-injectives`, `family:orthogonal-statements`). -/
theorem ell_omega (h : OD J X) : ellMat J (omegaMat J) = ((n / 2 : ℕ) : K) := by
  obtain ⟨m', q, q', hm', hω, hq⟩ := omega_eq_sum h
  rw [hω, map_sum]
  simp only [ellMat_sym J h.symm h.diag, hq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  omega

/-- `⟨ω, X⟩ = ℓ(ω) = m`. -/
theorem pp_omega_X (h : OD J X) : pp J (omegaMat J) X = ((n / 2 : ℕ) : K) := by
  rw [← ell_alt h (omega_mem_alt h), ell_omega h]

theorem pp_omega_X_odd (h : OD J X) (hm : Odd (n / 2)) : pp J (omegaMat J) X = 1 := by
  rw [pp_omega_X h]
  obtain ⟨k, hk⟩ := hm
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul, zero_add,
    Nat.cast_one]

theorem pp_omega_X_even (h : OD J X) (hm : Even (n / 2)) : pp J (omegaMat J) X = 0 := by
  rw [pp_omega_X h]
  obtain ⟨k, hk⟩ := hm
  rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]

/-- `ker ℓ ≰ K ω` (dimension count, `n ≥ 3`). -/
theorem exists_ellKer_not_omega (h : OD J X) (hn : 3 ≤ n) :
    ∃ a ∈ ellKer J, a ∉ K ∙ omegaMat J := by
  by_contra hc
  push Not at hc
  have hle : ellKer J ≤ K ∙ omegaMat J := hc
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_singleton (omega_ne_zero h (by omega))] at h1
  -- `dim A = n(n-1)/2`
  have hA := LinearMap.finrank_range_add_finrank_ker (sqX : Matrix (Fin n) (Fin n) K →ₗ[K] _)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hA
  have hΓ := finrank_symSub (K := K) (n := n)
  change Module.finrank K (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) +
    Module.finrank K (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) = n * n at hA
  -- `dim ker ℓ ≥ dim A - 1`
  let f := (ellMat J).comp (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).subtype
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank K (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f)
    rwa [Module.finrank_self] at this
  have hker : LinearMap.ker f = (ellKer J).comap
      (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).subtype := by
    ext ⟨Y, hY⟩
    simp [f, ellKer]
  have hle' : ellKer J ≤ altSub := inf_le_left
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle').finrank_eq] at hf
  have h3 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- A diagonal matrix unit lies in `Γ` but not in `A`. -/
theorem exists_sym_not_alt (hn : 0 < n) :
    ∃ δ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), δ ∉ altSub := by
  refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1, ?_, fun hδ => ?_⟩
  · change _ + _ = (0 : Matrix (Fin n) (Fin n) K)
    rw [Matrix.transpose_single]
    ext i j
    exact CharTwo.add_self_eq_zero _
  · have := ((mem_altSub_iff _).1 hδ).2 ⟨0, hn⟩
    rw [Matrix.single_apply_same] at this
    exact one_ne_zero this

omit [CharP K 2] in
theorem ex_omega (h : OD J X) (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) K}
    (hY : Y ∉ K ∙ omegaMat J) : ∃ v, pp J v (omegaMat J) = 0 ∧ pp J Y v ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hY (perp_omega h hn hc)

theorem ex_sym (h : OD J X) {Y : Matrix (Fin n) (Fin n) K}
    (hY : Y ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ∃ γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), pp J Y γ ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hY (perp_sym h hc)

omit [CharP K 2] in
theorem ex_ellKer (h : OD J X) (hn : 0 < n) {Y : Matrix (Fin n) (Fin n) K}
    (hY : Y ∉ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X) :
    ∃ a ∈ ellKer J, pp J Y a ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hY (perp_ellKer h hn hc)

theorem ex_kerfQ (h : OD J X) {γ₀ : Matrix (Fin n) (Fin n) K}
    (hγ₀ : γ₀ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K))) (h1 : pp J X γ₀ = 1)
    {Y : Matrix (Fin n) (Fin n) K}
    (hY : Y ∉ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X) :
    ∃ γ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), pp J X γ = 0 ∧ pp J Y γ ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hY (perp_kerfQ h hγ₀ h1 hc)

/-- `f_Q` is onto on `Γ`: some `γ₀ ∈ Γ` has `⟨X, γ₀⟩ = 1`. -/
theorem exists_gamma0 (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hn : 0 < n) : ∃ γ₀ ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
      pp (polarMat Q) (qRepX Q) γ₀ = 1 := by
  obtain ⟨v, hv⟩ := exists_quad_ne_zero Q hV hn
  refine ⟨(Q v)⁻¹ • vecMulVec v v, Submodule.smul_mem _ _ ?_, ?_⟩
  · change vecMulVec v v + (vecMulVec v v)ᵀ = 0
    rw [Matrix.transpose_vecMulVec]
    ext i j
    exact CharTwo.add_self_eq_zero _
  · rw [map_smul, smul_eq_mul, pp_apply, ← fQ_vecMulVec Q hV v] at *
    exact inv_mul_cancel₀ hv

omit [CharP K 2] in
/-- Some `a₁ ∈ A` has `ℓ(a₁) = ⟨a₁, X⟩ = 1`. -/
theorem exists_alt_one (h : OD J X) (hn : 0 < n) :
    ∃ a₁ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)), pp J a₁ X = 1 := by
  obtain ⟨Y₀, hY₀⟩ := exists_pp_omega_one h hn
  exact ⟨sqX Y₀, ⟨Y₀, rfl⟩, by rw [pp_sqX h, h.sqX_X, hY₀]⟩

end Perp

/-! ## Rank-one operators and the orthogonal algebra -/

section Ops

variable {K : Type} [Field K] {n : ℕ}

/-- `r_{u,v} : Y ↦ ⟨Y, v⟩ u`. -/
def rk (J u v : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun Y := pp J Y v • u
  map_add' Y Y' := by rw [map_add, LinearMap.add_apply, add_smul]
  map_smul' c Y := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]; rfl

theorem rk_apply (J u v Y : Matrix (Fin n) (Fin n) K) : rk J u v Y = pp J Y v • u := rfl

theorem rk_adj {J X : Matrix (Fin n) (Fin n) K} (h : OD J X) (u v Y Z : Matrix (Fin n) (Fin n) K) :
    pp J (rk J u v Y) Z = pp J Y (rk J v u Z) := by
  simp only [rk_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [pp_comm h u Z]; ring

/-- `s_{u,v} = r_{u, x v} + r_{x u, v}`. -/
def sk (J u v : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) :=
  rk J u (sqX v) + rk J (sqX u) v

theorem sk_apply (J u v Y : Matrix (Fin n) (Fin n) K) :
    sk J u v Y = pp J Y (sqX v) • u + pp J Y v • sqX u := rfl

variable [CharP K 2]

/-- Membership in `𝓑` (`orthAlg`), with the commutation with `y` derived from `a ω = c ω`,
`a' ω = c ω` and adjointness. -/
theorem mem_orthAlg_of (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {a a' : Module.End K (Matrix (Fin n) (Fin n) K)} (c : K)
    (hx : ∀ Y, a (sqX Y) = sqX (a Y))
    (hadj : ∀ Y Z, pp (polarMat Q) (a Y) Z = pp (polarMat Q) Y (a' Z))
    (hω : a (omegaMat (polarMat Q)) = c • omegaMat (polarMat Q))
    (hω' : a' (omegaMat (polarMat Q)) = c • omegaMat (polarMat Q))
    (hX : a (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q))
    (hX' : a' (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q)) : a ∈ orthAlg Q := by
  have h := od_of Q hV
  show a ∈ commutant ({sqX, yOp (polarMat Q)} : Set _) ∧ ∃ (c : K)
    (a' : Module.End K (Matrix (Fin n) (Fin n) K)),
    a (omegaMat (polarMat Q)) = c • omegaMat (polarMat Q) ∧
    (∀ Y Z, polPair (polarMat Q) (a Y) Z = polPair (polarMat Q) Y (a' Z)) ∧
    a (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q) ∧
    a' (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q)
  refine ⟨?_, c, a', hω, fun Y Z => hadj Y Z, hX, hX'⟩
  intro s hs
  rcases hs with rfl | hs
  · exact LinearMap.ext fun Y => hx Y
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    refine LinearMap.ext fun Y => ?_
    change a (yOp (polarMat Q) Y) = yOp (polarMat Q) (a Y)
    rw [yOp_eq h, yOp_eq h, map_smul, hω, hadj, hω', map_smul, smul_eq_mul, smul_smul, mul_comm]

omit [CharP K 2] in
/-- The data of an element of `𝓑`. -/
theorem orthAlg_props (Q : QuadraticForm K (Fin n → K))
    {b : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ orthAlg Q) :
    (∀ Y, b (sqX Y) = sqX (b Y)) ∧ ∃ (c : K) (b' : Module.End K (Matrix (Fin n) (Fin n) K)),
      b (omegaMat (polarMat Q)) = c • omegaMat (polarMat Q) ∧
      (∀ Y Z, pp (polarMat Q) (b Y) Z = pp (polarMat Q) Y (b' Z)) ∧
      b (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q) ∧
      b' (qRepX Q) - c • qRepX Q ∈ ellKer (polarMat Q) := by
  obtain ⟨hc, c, b', h1, h2, h3, h4⟩ := hb
  exact ⟨fun Y => LinearMap.congr_fun (hc sqX (Set.mem_insert _ _)) Y, c, b', h1, h2, h3, h4⟩

/-- `r_{u,v} ∈ 𝓑` for `u, v ∈ Γ` with `⟨X, v⟩ = 0` or `u ∈ ker ℓ`, and `⟨X, u⟩ = 0` or
`v ∈ ker ℓ`. -/
theorem rk_mem (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {u v : Matrix (Fin n) (Fin n) K} (hu : u ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)))
    (hv : v ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)))
    (h1 : pp (polarMat Q) (qRepX Q) v = 0 ∨ u ∈ ellKer (polarMat Q))
    (h2 : pp (polarMat Q) (qRepX Q) u = 0 ∨ v ∈ ellKer (polarMat Q)) :
    rk (polarMat Q) u v ∈ orthAlg Q := by
  have h := od_of Q hV
  have hu0 : sqX u = 0 := hu
  have hv0 : sqX v = 0 := hv
  refine mem_orthAlg_of Q hV (a' := rk (polarMat Q) v u) 0 (fun Y => ?_) (fun Y Z => rk_adj h _ _ _ _)
    ?_ ?_ ?_ ?_
  · rw [rk_apply, rk_apply, pp_sqX h, hv0, map_zero, zero_smul, map_smul, hu0, smul_zero]
  · rw [rk_apply, zero_smul, pp_alt_sym h (omega_mem_alt h) hv, zero_smul]
  · rw [rk_apply, zero_smul, pp_alt_sym h (omega_mem_alt h) hu, zero_smul]
  · rw [rk_apply, zero_smul, sub_zero]
    rcases h1 with h1 | h1
    · rw [h1, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ h1
  · rw [rk_apply, zero_smul, sub_zero]
    rcases h2 with h2 | h2
    · rw [h2, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ h2

omit [CharP K 2] in
theorem sqX_mem_ellKer {J X : Matrix (Fin n) (Fin n) K} (h : OD J X)
    {u : Matrix (Fin n) (Fin n) K} (hu : pp J u (omegaMat J) = 0) : sqX u ∈ ellKer J :=
  (mem_ellKer h _).2 ⟨⟨u, rfl⟩, by rw [pp_sqX h, h.sqX_X, hu]⟩

/-- `s_{u,v} ∈ 𝓑` for `u, v ∈ ω^⊥`. -/
theorem sk_mem (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    {u v : Matrix (Fin n) (Fin n) K} (hu : pp (polarMat Q) u (omegaMat (polarMat Q)) = 0)
    (hv : pp (polarMat Q) v (omegaMat (polarMat Q)) = 0) :
    sk (polarMat Q) u v ∈ orthAlg Q := by
  have h := od_of Q hV
  have hXs : ∀ w, pp (polarMat Q) (qRepX Q) (sqX w) = pp (polarMat Q) w (omegaMat (polarMat Q)) :=
    fun w => by rw [← pp_sqX h, h.sqX_X, pp_comm h]
  refine mem_orthAlg_of Q hV (a' := sk (polarMat Q) v u) 0 (fun Y => ?_) (fun Y Z => ?_) ?_ ?_ ?_ ?_
  · rw [sk_apply, sk_apply, pp_sqX_sqX h, zero_smul, zero_add, pp_sqX h, map_add, map_smul,
      map_smul, sqX_sqX, smul_zero, add_zero]
  · rw [sk_apply, sk_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, pp_comm h u Z, pp_comm h (sqX u) Z]
    ring
  · rw [sk_apply, ← pp_sqX h, sqX_omega h, map_zero, LinearMap.zero_apply, zero_smul, zero_add,
      pp_comm h, hv, zero_smul, zero_smul]
  · rw [sk_apply, ← pp_sqX h, sqX_omega h, map_zero, LinearMap.zero_apply, zero_smul, zero_add,
      pp_comm h, hu, zero_smul, zero_smul]
  · rw [sk_apply, hXs, hv, zero_smul, zero_add, zero_smul, sub_zero]
    exact Submodule.smul_mem _ _ (sqX_mem_ellKer h hu)
  · rw [sk_apply, hXs, hu, zero_smul, zero_add, zero_smul, sub_zero]
    exact Submodule.smul_mem _ _ (sqX_mem_ellKer h hv)

end Ops

end GroupIso.Classical.P6bC2Img
