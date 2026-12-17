import GroupIso.Classical.W5CubH1.SUStab
import GroupIso.Classical.C2BA.SUAdjHom
import GroupIso.Deg2.R2b.SU
import GroupIso.MatrixGroup.LC.SelNonalt

/-!
# Hyperbolic coordinates adapted to a maximal totally isotropic subspace (wave 6, key `CubH1`)

Helpers for the even-dimensional case of `GroupIso.Classical.su_cubic_h1_stab_trivChar` (`tensor:su-cubic-cohomology`: "For `n = 2m` put `A = K^m` and write `V = A ⊕ A^{σ,*}`"), namespace
`GroupIso.W6CubH1`. For a nondegenerate `σ`-Hermitian form on `K^n` over a finite field of
characteristic two and a maximal totally isotropic subspace `W`:

* `exists_hyp_dual`: a basis `w` of a totally isotropic subspace has a dual family `v` of
  isotropic, pairwise orthogonal vectors with `h(w_i, v_j) = δ_{ij}` (the unitary analogue of
  `P6bC2OrthH1.exists_dual_family`);
* `finrank_maxTotIso`: if `n = 2m`, then `dim W = m` (a smaller `W` has a two-dimensional
  complement in `W^⊥`, which contains an isotropic vector, `Nonalt.su_isotropic`);
* `exists_hyp_coords`: a matrix `Q : K^{m ⊕ m} → K^n` with inverse `Q'`, `Qᴴ H Q = hypH`, and
  `v ∈ W ↔ (Q' v)_{inr} = 0`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W5CubH1 Matrix Module

variable {K : Type} [Field K] {n : ℕ}

theorem linIndep_cv (σ : K ≃+* K) {d : ℕ} {w : Fin d → Fin n → K}
    (hw : LinearIndependent K w) : LinearIndependent K (fun i j => σ (w i j)) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro c hc i
  have h := hw (fun i => σ.symm (c i)) (by
    funext j
    have := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have := congrArg σ.symm this
    simpa [map_sum, map_mul] using this) i
  simpa using h

/-- **Dual vectors for an independent family** (the form is nondegenerate). -/
theorem exists_dual (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hHu : IsUnit H.det) {d : ℕ}
    (w : Fin d → Fin n → K) (hw : LinearIndependent K w) :
    ∃ v : Fin d → Fin n → K, ∀ i j, herm σ H (w i) (v j) = if i = j then 1 else 0 := by
  classical
  set B : Matrix (Fin d) (Fin n) K := Matrix.of fun i => (fun j => σ (w i j)) ᵥ* H
  have hB : ∀ x i, (B *ᵥ x) i = herm σ H (w i) x := by
    intro x i
    simp only [B, herm, Matrix.mulVec, Matrix.of_apply, Matrix.dotProduct_mulVec]
  have hrows : LinearIndependent K B.row := by
    have := (linIndep_cv σ hw).map' (Matrix.vecMulLinear H) (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have := congrArg (fun z => z ᵥ* ((H⁻¹ : Matrix (Fin n) (Fin n) K))) hxy
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hHu, Matrix.vecMul_one] at this
      exact this)
    exact this
  have hrank : finrank K (LinearMap.range B.mulVecLin) = d := by
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows,
      Fintype.card_fin]
  have htop : LinearMap.range B.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, finrank_fin_fun])
  choose v hv using fun j => (LinearMap.range_eq_top.1 htop) (Pi.single j (1 : K))
  refine ⟨v, fun i j => ?_⟩
  rw [← hB, ← Matrix.mulVecLin_apply, hv j, Pi.single_apply]

section Herm

variable (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

theorem herm_sub_right (u v v' : Fin n → K) :
    herm σ H u (v - v') = herm σ H u v - herm σ H u v' := by
  simp [herm, Matrix.mulVec_sub, dotProduct_sub]

theorem herm_sum_right {ι : Type*} (s : Finset ι) (u : Fin n → K) (f : ι → Fin n → K) :
    herm σ H u (∑ k ∈ s, f k) = ∑ k ∈ s, herm σ H u (f k) := by
  simp [herm, Matrix.mulVec_sum, dotProduct_sum]

theorem herm_sum_left {ι : Type*} (s : Finset ι) (v : Fin n → K) (f : ι → Fin n → K) :
    herm σ H (∑ k ∈ s, f k) v = ∑ k ∈ s, herm σ H (f k) v := by
  simp only [herm, Finset.sum_apply, map_sum]
  rw [← sum_dotProduct]
  congr 1
  ext i
  simp

end Herm

/-- **A hyperbolic dual family** for a totally isotropic family: `h(w_i, v_j) = δ_{ij}` and the
`v_j` are isotropic and pairwise orthogonal (`tensor:su-cubic-cohomology`, `V = A ⊕ A^{σ,*}`). -/
theorem exists_hyp_dual [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hσσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H) (hHu : IsUnit H.det) {θ : K}
    (hθ : θ + σ θ = 1) {d : ℕ} (w : Fin d → Fin n → K) (hw : LinearIndependent K w)
    (hiso : ∀ i j, herm σ H (w i) (w j) = 0) :
    ∃ v : Fin d → Fin n → K, (∀ i j, herm σ H (w i) (v j) = if i = j then 1 else 0) ∧
      ∀ i j, herm σ H (v i) (v j) = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_dual σ H hHu w hw
  set S : Fin d → Fin d → K := fun i j => herm σ H (v₀ i) (v₀ j) with hSdef
  have hS : ∀ i j, S j i = σ (S i j) := fun i j => herm_symm hσσ hH _ _
  have hvw : ∀ i l, herm σ H (v₀ i) (w l) = if l = i then 1 else 0 := by
    intro i l
    rw [herm_symm hσσ hH, hv₀]
    split_ifs <;> simp
  set T : Fin d → Fin d → K := fun k j => if k < j then S k j else if k = j then θ * S j j else 0
    with hTdef
  refine ⟨fun j => v₀ j - ∑ k, T k j • w k, fun i j => ?_, fun i j => ?_⟩
  · rw [herm_sub_right, herm_sum_right, hv₀]
    simp [herm_smul_right, hiso]
  · have e : herm σ H (v₀ i - ∑ k, T k i • w k) (v₀ j - ∑ l, T l j • w l) =
        S i j - T i j - σ (T j i) := by
      rw [herm_sub_left, herm_sub_right, herm_sub_right, herm_sum_left, herm_sum_left,
        herm_sum_right]
      simp only [herm_smul_left, herm_smul_right, herm_sum_right, hiso, hvw, hv₀, mul_zero,
        Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    rw [e]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [hTdef, h, not_lt.2 h.le, h.ne']
    · have hSi : σ (S i i) = S i i := (hS i i).symm
      simp only [hTdef, lt_irrefl, ite_false, ite_true, map_mul, hSi]
      have h1 : S i i - θ * S i i - σ θ * S i i = S i i * (1 - (θ + σ θ)) := by ring
      rw [h1, hθ, sub_self, mul_zero]
    · simp only [hTdef, h, not_lt.2 h.le, h.ne, h.ne', ite_false, sub_zero, ite_true]
      rw [← hS j i, sub_self]

/-- The Frobenius description of the involution of `K = F_{2^{2f}}`: `σ(x) = x^{2^f}`. -/
theorem sigma_eq_pow [Fintype K] [CharP K 2] (σ : K ≃+* K) (hσ1 : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (x : K) :
    σ x = x ^ 2 ^ f := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, h⟩ := MatrixGroup.LCSel.involution_eq_of_finite (p := 2) σ hσ1 (RingEquiv.ext hσσ)
  have hcard : Fintype.card K = 2 ^ finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hf : finrank (ZMod 2) K = 2 * f :=
    Nat.pow_right_injective (le_refl 2) (hcard.symm.trans hK)
  rw [h, hf, Nat.mul_div_cancel_left f two_pos]

/-- **Maximal totally isotropic subspaces of an even-dimensional Hermitian space** have dimension
`n/2` (`tensor:su-cubic-cohomology`). -/
theorem finrank_maxTotIso [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (hf : 1 ≤ f)
    {m : ℕ} (hn : n = m + m) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
    finrank K W = m := by
  classical
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV
  obtain ⟨θ, hθ⟩ := P6bC2BA.exists_add_inv_eq_one₂ σ hσ1 hσσ
  set d := finrank K W
  set b := Module.finBasis K W
  set w : Fin d → Fin n → K := fun i => (b i : Fin n → K)
  have hw : LinearIndependent K w := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hiso : ∀ i j, herm σ H (w i) (w j) = 0 := fun i j => hW.1 _ (b i).2 _ (b j).2
  apply le_antisymm
  · -- the hyperbolic family `w, v` is independent
    obtain ⟨v, hv, -⟩ := exists_hyp_dual σ H hσσ hH hHu hθ w hw hiso
    have hind : LinearIndependent K (Sum.elim w v) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hv0 : ∀ k, c (Sum.inr k) = 0 := by
        intro k
        have := congrArg (herm σ H (w k)) hc
        rw [herm_sum_right, herm_zero_right] at this
        simpa [Fintype.sum_sum_type, herm_smul_right, hiso, hv] using this
      have hw0 := (Fintype.linearIndependent_iff.1 hw) (fun i => c (Sum.inl i)) (by
        simpa [Fintype.sum_sum_type, hv0] using hc)
      rintro (i | k)
      · exact hw0 i
      · exact hv0 k
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin, finrank_fin_fun] at this
    omega
  · -- a smaller `W` is not maximal
    by_contra hlt
    push Not at hlt
    have hr : ∀ x, σ x = x ^ 2 ^ f := sigma_eq_pow σ hσ1 hσσ hK
    set O := Deg2.R2b.orth (σ : K →+* K) H W
    have hO : n ≤ finrank K O + d := Deg2.R2b.finrank_orth (σ := (σ : K →+* K)) (G := H) W
    have hWO : W ≤ O := fun x hx y hy => hW.1 y hy x hx
    set W' : Submodule K O := W.comap O.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W'
    have hW'd : finrank K W' = d := by
      have : W'.map O.subtype = W := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype]
        exact inf_eq_right.2 hWO
      calc finrank K W' = finrank K (W'.map O.subtype) :=
            (Submodule.finrank_map_subtype_eq _ _).symm
        _ = d := by rw [this]
    have hCd := Submodule.finrank_add_eq_of_isCompl hC
    obtain ⟨U', hU'C, hU'⟩ := Deg2.R2b.exists_le_finrank_eq C (d := 2) (by omega)
    set U := U'.map O.subtype
    have hU : finrank K U = 2 := by rw [Submodule.finrank_map_subtype_eq, hU']
    have hsym := Deg2.R2b.su_hsym (σ := (σ : K →+* K)) hσσ hH
    obtain ⟨u, huU, hu0, huu⟩ := Deg2.R2b.su_isotropic (r := 2 ^ f)
      (by calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ f := Nat.pow_le_pow_right two_pos hf)
      (by rw [hK, ← pow_add, two_mul]) hr hsym U hU
    obtain ⟨y, hyU', rfl⟩ := huU
    have huO : (y : Fin n → K) ∈ O := y.2
    -- `W + K u` is totally isotropic
    have hiso' : IsTotIso σ H (W ⊔ K ∙ (y : Fin n → K)) := by
      intro x hx z hz
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
      have h1 : herm σ H x₁ z₁ = 0 := hW.1 _ hx₁ _ hz₁
      have h2 : herm σ H x₁ (y : Fin n → K) = 0 := huO x₁ hx₁
      have h3 : herm σ H (y : Fin n → K) z₁ = 0 := by
        rw [herm_symm hσσ hH]
        have := huO z₁ hz₁
        change herm σ H z₁ (y : Fin n → K) = 0 at this
        rw [this, map_zero]
      have h4 : herm σ H (y : Fin n → K) (y : Fin n → K) = 0 := huu
      rw [herm_add_left, herm_add_right, herm_add_right, herm_smul_right, herm_smul_left,
        herm_smul_left, herm_smul_right, h1, h2, h3, h4]
      ring
    have heq := hW.2 _ le_sup_left hiso'
    have hyW : (y : Fin n → K) ∈ W := heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hy0 : y ∈ C ⊓ W' := ⟨hU'C hyU', hyW⟩
    rw [hC.symm.inf_eq_bot, Submodule.mem_bot] at hy0
    exact hu0 (by rw [hy0]; rfl)

theorem cT_mul_mul_apply (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) {ι : Type}
    [Fintype ι] (Q : Matrix (Fin n) ι K) (c c' : ι) :
    (P6Unit.cT σ Q * H * Q) c c' = herm σ H (fun r => Q r c) (fun r => Q r c') := by
  simp only [Matrix.mul_apply, P6Unit.cT_apply, herm, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem hypH_mul_self (m : ℕ) : P6bC2BA.hypH (K := K) m * P6bC2BA.hypH m = 1 := by
  simp [P6bC2BA.hypH, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- **Hyperbolic coordinates adapted to `W`** (`tensor:su-cubic-cohomology`): for a maximal totally
isotropic `W` in even dimension `n = m + m`, a matrix `Q : K^{m ⊕ m} → K^n` with inverse `Q'`,
`Qᴴ H Q = [[0, 1], [1, 0]]`, mapping the first half onto `W`. -/
theorem exists_hyp_coords [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (hf : 1 ≤ f)
    {m : ℕ} (hn : n = m + m) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
    ∃ (Q : Matrix (Fin n) (P6Sym.Ix m) K) (Q' : Matrix (P6Sym.Ix m) (Fin n) K),
      Q' * Q = 1 ∧ Q * Q' = 1 ∧ P6Unit.cT σ Q * H * Q = P6bC2BA.hypH m ∧
      ∀ v, v ∈ W ↔ ∀ j, (Q' *ᵥ v) (Sum.inr j) = 0 := by
  classical
  have hdim := finrank_maxTotIso σ H hV hK hf hn hW
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV
  obtain ⟨θ, hθ⟩ := P6bC2BA.exists_add_inv_eq_one₂ σ hσ1 hσσ
  set b := Module.finBasisOfFinrankEq K W hdim
  set w : Fin m → Fin n → K := fun i => (b i : Fin n → K)
  have hw : LinearIndependent K w := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hiso : ∀ i j, herm σ H (w i) (w j) = 0 := fun i j => hW.1 _ (b i).2 _ (b j).2
  obtain ⟨v, hv, hvv⟩ := exists_hyp_dual σ H hσσ hH hHu hθ w hw hiso
  set Q : Matrix (Fin n) (P6Sym.Ix m) K := Matrix.of fun r c => Sum.elim (fun i => w i r)
    (fun j => v j r) c
  have hcol : ∀ c, (fun r => Q r c) = Sum.elim w v c := fun c => by cases c <;> rfl
  have hG : P6Unit.cT σ Q * H * Q = P6bC2BA.hypH m := by
    ext c c'
    rw [cT_mul_mul_apply, hcol, hcol]
    rcases c with i | i <;> rcases c' with j | j
    · simp [hiso, P6bC2BA.hypH]
    · simp [hv, P6bC2BA.hypH, Matrix.one_apply]
    · rw [Sum.elim_inr, Sum.elim_inl, herm_symm hσσ hH, hv]
      simp [P6bC2BA.hypH, Matrix.one_apply, eq_comm]
    · simp [hvv, P6bC2BA.hypH]
  set Q' : Matrix (P6Sym.Ix m) (Fin n) K := P6bC2BA.hypH m * P6Unit.cT σ Q * H
  have h1 : Q' * Q = 1 := by
    simp only [Q', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P6Unit.cT σ Q), hG, hypH_mul_self]
  have h2 : Q * Q' = 1 := by
    let e : P6Sym.Ix m ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
    have hBA : Q'.submatrix e.symm id * Q.submatrix id e.symm = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1, Matrix.submatrix_one_equiv]
    have hAB := mul_eq_one_comm.1 hBA
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, Matrix.submatrix_id_id] at hAB
    exact hAB
  refine ⟨Q, Q', h1, h2, hG, fun x => ⟨fun hx j => ?_, fun hx => ?_⟩⟩
  · have hQ'w : ∀ i, Q' *ᵥ w i = Pi.single (Sum.inl i) 1 := by
      intro i
      have : w i = Q *ᵥ Pi.single (Sum.inl i) 1 := by
        rw [Matrix.mulVec_single_one]
        exact (congrFun (hcol (Sum.inl i)) ·) |> funext |>.symm
      rw [this, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • w i := by
      have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hx', Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul, hQ'w]
  · have hx' : x = Q *ᵥ (Q' *ᵥ x) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have hQmul : ∀ y : P6Sym.Ix m → K,
        Q *ᵥ y = ∑ i, y (Sum.inl i) • w i + ∑ j, y (Sum.inr j) • v j := by
      intro y
      funext r
      simp [Q, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    rw [hx', hQmul]
    simp only [hx, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2

end GroupIso.W6CubH1
