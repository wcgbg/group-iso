import GroupIso.Classical.W6CubH1.SUCoords
import GroupIso.Classical.W4AdjR.SUOddGroup

/-!
# Coordinates adapted to a maximal totally isotropic subspace, odd dimension (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`: "For
`n = 2m + 1`, put `A = K^m`, choose a nonzero vector `t` on the middle anisotropic line, order
`V = A ⊕ K t ⊕ A^{σ,*}`"), namespace `GroupIso.W6CubH1`. For a nondegenerate `σ`-Hermitian form
on `K^n`, `n = 2m + 1`, over `K = F_{2^{2f}}` and a maximal totally isotropic subspace `W`:

* `finrank_maxTotIso_odd`: `dim W = m`;
* `norm_surj`: the norm `x ↦ x σ(x)` maps `K^×` onto the nonzero `σ`-fixed elements;
* `exists_t`: a vector `t ⊥ W` with `h(t, t) = 1` (a vector of `W^⊥ ∖ W` is anisotropic by
  maximality);
* `exists_odd_coords`: a matrix `Q : K^{(m ⊕ m) ⊕ 1} → K^n` with inverse `Q'`,
  `Qᴴ H Q = hypO = diag([[0, 1], [1, 0]], 1)`, mapping the first block onto `W`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical GroupIso.W5CubH1 Matrix Module

variable {K : Type} [Field K] {n : ℕ}

/-- **The norm of `F_{2^{2f}}` onto `F_{2^f}` is onto.** -/
theorem norm_surj [Fintype K] [CharP K 2] (σ : K ≃+* K) {f : ℕ} (hf : 1 ≤ f)
    (hK : Fintype.card K = 2 ^ (2 * f)) (hσ : ∀ x, σ x = x ^ 2 ^ f) {h : K} (h0 : h ≠ 0)
    (hh : σ h = h) : ∃ l : K, l * σ l = h := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  obtain ⟨k, hk⟩ := hg (Units.mk0 h h0)
  have hk' : g ^ k = Units.mk0 h h0 := hk
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ f = b + 1 := ⟨2 ^ f - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hb1 : 1 ≤ b := by
    have : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ f := Nat.pow_le_pow_right two_pos hf
    omega
  have hcard : Fintype.card K = (b + 1) * (b + 1) := by rw [hK, two_mul, pow_add, hb]
  have hord : orderOf g = b * (b + 2) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => ?_), Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
    · apply Nat.sub_eq_of_eq_add
      ring
    · obtain ⟨j, hj⟩ := hg x
      exact ⟨j, by simp [← hj]⟩
  -- `h^{2^f - 1} = 1`
  have hpow : g ^ (b * k) = 1 := by
    have h1 : (Units.mk0 h h0) ^ (b + 1) = Units.mk0 h h0 := by
      ext
      simp [← hb, ← hσ, hh]
    rw [mul_comm, pow_mul, hk']
    have : (Units.mk0 h h0) ^ b * Units.mk0 h h0 = Units.mk0 h h0 := by rw [← pow_succ, h1]
    simpa using this
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b) hdvd
  refine ⟨((g ^ j : Kˣ) : K), ?_⟩
  have : ((g ^ j : Kˣ) : K) * σ ((g ^ j : Kˣ) : K) = ((g ^ k : Kˣ) : K) := by
    rw [hσ, hb, ← pow_succ', hj, pow_mul]
    push_cast
    ring
  rw [this, hk']
  rfl

/-- **Maximal totally isotropic subspaces of an odd-dimensional Hermitian space** have dimension
`(n - 1)/2` (`tensor:su-cubic-cohomology`). -/
theorem finrank_maxTotIso_odd [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (hf : 1 ≤ f)
    {m : ℕ} (hn : n = 2 * m + 1) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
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

/-- **A hyperbolic dual family orthogonal to an anisotropic vector `t ⊥ W`**: `h(w_i, v_j) = δ_{ij}`,
the `v_j` are isotropic, pairwise orthogonal and orthogonal to `t` (`tensor:su-cubic-cohomology`). -/
theorem exists_hyp_dual_t [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hσσ : ∀ x, σ (σ x) = x) (hH : (H.map σ)ᵀ = H) (hHu : IsUnit H.det) {θ : K}
    (hθ : θ + σ θ = 1) {d : ℕ} (w : Fin d → Fin n → K) (hw : LinearIndependent K w)
    (hiso : ∀ i j, herm σ H (w i) (w j) = 0) (t : Fin n → K) (htw : ∀ i, herm σ H t (w i) = 0)
    (htt : herm σ H t t = 1) :
    ∃ v : Fin d → Fin n → K, (∀ i j, herm σ H (w i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j, herm σ H (v i) (v j) = 0) ∧ ∀ j, herm σ H t (v j) = 0 := by
  classical
  have hind : LinearIndependent K (Fin.snoc w t : Fin (d + 1) → Fin n → K) := by
    refine linearIndependent_finSnoc.2 ⟨hw, fun hmem => ?_⟩
    have hzero : ∀ x ∈ Submodule.span K (Set.range w), herm σ H t x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact htw i
      | zero => exact herm_zero_right _
      | add x y _ _ hx hy => rw [herm_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [herm_smul_right, hx, mul_zero]
    have := hzero t hmem
    rw [htt] at this
    exact one_ne_zero this
  obtain ⟨u, hu⟩ := exists_dual σ H hHu _ hind
  set v₀ : Fin d → Fin n → K := fun j => u (Fin.castSucc j)
  have hv₀ : ∀ i j, herm σ H (w i) (v₀ j) = if i = j then 1 else 0 := by
    intro i j
    have := hu (Fin.castSucc i) (Fin.castSucc j)
    simpa [Fin.snoc_castSucc, Fin.castSucc_inj] using this
  have ht₀ : ∀ j, herm σ H t (v₀ j) = 0 := by
    intro j
    have := hu (Fin.last d) (Fin.castSucc j)
    simpa [Fin.snoc_last, (Fin.castSucc_lt_last j).ne'] using this
  set S : Fin d → Fin d → K := fun i j => herm σ H (v₀ i) (v₀ j) with hSdef
  have hS : ∀ i j, S j i = σ (S i j) := fun i j => herm_symm hσσ hH _ _
  have hvw : ∀ i l, herm σ H (v₀ i) (w l) = if l = i then 1 else 0 := by
    intro i l
    rw [herm_symm hσσ hH, hv₀]
    split_ifs <;> simp
  set T : Fin d → Fin d → K := fun k j => if k < j then S k j else if k = j then θ * S j j else 0
    with hTdef
  refine ⟨fun j => v₀ j - ∑ k, T k j • w k, fun i j => ?_, fun i j => ?_, fun j => ?_⟩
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
  · rw [herm_sub_right, herm_sum_right, ht₀]
    simp [herm_smul_right, htw]

/-- **An anisotropic vector orthogonal to `W`** (`tensor:su-cubic-cohomology`: "choose a nonzero vector `t` on
the middle anisotropic line"): a vector of `W^⊥` outside `W` is anisotropic by maximality, and is
normalized by the surjectivity of the norm. -/
theorem exists_t [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (hf : 1 ≤ f)
    {m : ℕ} (hn : n = 2 * m + 1) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
    ∃ t : Fin n → K, (∀ w ∈ W, herm σ H w t = 0) ∧ herm σ H t t = 1 := by
  classical
  have hdim := finrank_maxTotIso_odd σ H hV hK hf hn hW
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV
  have hr : ∀ x, σ x = x ^ 2 ^ f := sigma_eq_pow σ hσ1 hσσ hK
  set O := Deg2.R2b.orth (σ : K →+* K) H W
  have hO : n ≤ finrank K O + finrank K W := Deg2.R2b.finrank_orth (σ := (σ : K →+* K)) (G := H) W
  obtain ⟨t₀, ht₀O, ht₀W⟩ : ∃ t₀ ∈ O, t₀ ∉ W := by
    by_contra hcon
    push Not at hcon
    have := Submodule.finrank_mono (show O ≤ W from hcon)
    omega
  have hO' : ∀ w ∈ W, herm σ H w t₀ = 0 := fun w hw => ht₀O w hw
  -- `t₀` is anisotropic
  have hh0 : herm σ H t₀ t₀ ≠ 0 := by
    intro h0
    have hiso' : IsTotIso σ H (W ⊔ K ∙ t₀) := by
      intro x hx z hz
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
      have h1 : herm σ H x₁ z₁ = 0 := hW.1 _ hx₁ _ hz₁
      have h2 : herm σ H x₁ t₀ = 0 := hO' x₁ hx₁
      have h3 : herm σ H t₀ z₁ = 0 := by rw [herm_symm hσσ hH, hO' z₁ hz₁, map_zero]
      rw [herm_add_left, herm_add_right, herm_add_right, herm_smul_right, herm_smul_left,
        herm_smul_left, herm_smul_right, h1, h2, h3, h0]
      ring
    have heq := hW.2 _ le_sup_left hiso'
    exact ht₀W (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  set h := herm σ H t₀ t₀
  have hhσ : σ h = h := (herm_symm hσσ hH t₀ t₀).symm
  obtain ⟨l, hl⟩ := norm_surj σ hf hK hr (inv_ne_zero hh0) (by rw [map_inv₀, hhσ])
  refine ⟨l • t₀, fun w hw => ?_, ?_⟩
  · rw [herm_smul_right, hO' w hw, mul_zero]
  · rw [herm_smul_left, herm_smul_right, ← mul_assoc, mul_comm (σ l), hl, inv_mul_cancel₀ hh0]

/-- **Coordinates adapted to `W`, odd dimension** (`tensor:su-cubic-cohomology`): for a maximal totally
isotropic `W` in dimension `n = 2m + 1`, a matrix `Q : K^{(m ⊕ m) ⊕ 1} → K^n` with inverse `Q'`,
`Qᴴ H Q = hypO`, mapping the first block onto `W`. -/
theorem exists_odd_coords [Fintype K] [CharP K 2] (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) {f : ℕ} (hK : Fintype.card K = 2 ^ (2 * f)) (hf : 1 ≤ f)
    {m : ℕ} (hn : n = 2 * m + 1) {W : Submodule K (Fin n → K)} (hW : IsMaxTotIso σ H W) :
    ∃ (Q : Matrix (Fin n) (W4AdjR.Io m) K) (Q' : Matrix (W4AdjR.Io m) (Fin n) K),
      Q' * Q = 1 ∧ Q * Q' = 1 ∧ P6Unit.cT σ Q * H * Q = W4AdjR.hypO m ∧
      ∀ v, v ∈ W ↔ (∀ j, (Q' *ᵥ v) (Sum.inl (Sum.inr j)) = 0) ∧ (Q' *ᵥ v) (Sum.inr 0) = 0 := by
  classical
  have hdim := finrank_maxTotIso_odd σ H hV hK hf hn hW
  obtain ⟨t, htW, htt⟩ := exists_t σ H hV hK hf hn hW
  have hV' := hV
  obtain ⟨hσ1, hσσ, hH, hHu⟩ := hV'
  obtain ⟨θ, hθ⟩ := P6bC2BA.exists_add_inv_eq_one₂ σ hσ1 hσσ
  set b := Module.finBasisOfFinrankEq K W hdim
  set w : Fin m → Fin n → K := fun i => (b i : Fin n → K)
  have hw : LinearIndependent K w := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hiso : ∀ i j, herm σ H (w i) (w j) = 0 := fun i j => hW.1 _ (b i).2 _ (b j).2
  have htw : ∀ i, herm σ H t (w i) = 0 := fun i => by
    rw [herm_symm hσσ hH, htW _ (b i).2, map_zero]
  obtain ⟨v, hv, hvv, htv⟩ := exists_hyp_dual_t σ H hσσ hH hHu hθ w hw hiso t htw htt
  set col : W4AdjR.Io m → Fin n → K := fun c => Sum.elim (Sum.elim w v) (fun _ => t) c
  set Q : Matrix (Fin n) (W4AdjR.Io m) K := Matrix.of fun r c => col c r
  have hcol : ∀ c, (fun r => Q r c) = col c := fun c => rfl
  have hwt : ∀ i, herm σ H (w i) t = 0 := fun i => htW _ (b i).2
  have hvt : ∀ j, herm σ H (v j) t = 0 := fun j => by rw [herm_symm hσσ hH, htv, map_zero]
  have hvw : ∀ i j, herm σ H (v i) (w j) = if i = j then 1 else 0 := fun i j => by
    rw [herm_symm hσσ hH, hv]
    by_cases h : j = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  have hG : P6Unit.cT σ Q * H * Q = W4AdjR.hypO m := by
    ext c c'
    rw [cT_mul_mul_apply, hcol, hcol]
    rcases c with (i | i) | i <;> rcases c' with (j | j) | j <;>
      simp [col, hiso, hv, hvv, hvw, htv, htw, hwt, hvt, htt, W4AdjR.hypO, W4AdjR.B3,
        Matrix.one_apply, Fin.fin_one_eq_zero]
  set Q' : Matrix (W4AdjR.Io m) (Fin n) K := W4AdjR.hypO m * P6Unit.cT σ Q * H
  have h1 : Q' * Q = 1 := by
    simp only [Q', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P6Unit.cT σ Q), hG, W4AdjR.hypO_mul_self]
  have h2 : Q * Q' = 1 := by
    have hcard : Fintype.card (W4AdjR.Io m) = Fintype.card (Fin n) := by
      simp [W4AdjR.Io, P6Sym.Ix, hn]
      ring
    let e : W4AdjR.Io m ≃ Fin n := Fintype.equivOfCardEq hcard
    have hBA : Q'.submatrix e.symm id * Q.submatrix id e.symm = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1, Matrix.submatrix_one_equiv]
    have hAB := mul_eq_one_comm.1 hBA
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, Matrix.submatrix_id_id] at hAB
    exact hAB
  refine ⟨Q, Q', h1, h2, hG, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hQ'w : ∀ i, Q' *ᵥ w i = Pi.single (Sum.inl (Sum.inl i)) 1 := by
      intro i
      have : w i = Q *ᵥ Pi.single (Sum.inl (Sum.inl i)) 1 := by
        rw [Matrix.mulVec_single_one]
        rfl
      rw [this, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • w i := by
      have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hx', Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul, hQ'w]
  · obtain ⟨hx1, hx2⟩ := hx
    have hx' : x = Q *ᵥ (Q' *ᵥ x) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have hQmul : ∀ y : W4AdjR.Io m → K, Q *ᵥ y = ∑ i, y (Sum.inl (Sum.inl i)) • w i +
        ∑ j, y (Sum.inl (Sum.inr j)) • v j + y (Sum.inr 0) • t := by
      intro y
      funext r
      simp [Q, col, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    rw [hx', hQmul]
    simp only [hx1, hx2, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2

end GroupIso.W6CubH1
