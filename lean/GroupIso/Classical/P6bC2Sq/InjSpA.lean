import GroupIso.Classical.P6bC2Sq.SpForm
import GroupIso.Classical.P6bC2Sq.SpGen

/-!
# The symplectic injective models `I_H = T/Kω` and `I_W = T/A`

Helpers for `GroupIso.Classical.sp_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`). `𝒜 = End_C(T)` is the
commutant of `x` and `y`. As for `End_{K[x]}(T)` (`InjGL.lean`) we use explicit elements of `𝒜`:

* `sOp_mem_sp`: `X ↦ ψ(X) S` for `ψ` vanishing on `A` and `S` symmetric;
* `aOp_mem_sp`: `X ↦ φ(X) M + φ(Xᵀ) Mᵀ` for `φ(ω) = 0` and `ℓ(x M) = 0`;
* `sqX_mem_sp`, `one_mem_sp`: `x` and `1`.

`isAInjectiveK_prod` and `isIndecK_prod` adapt the criterion `isAInjectiveK_of_functional`
(equation `family:dual-right-evaluation`) and the socle argument to subquotients
`(T ⊕ 0)/(P₀ ⊕ 0)` of `T ⊕ T`. The idempotents are the projections onto a summand `C/(y)`
(`aOp φ M` with `M = J_ac E_ab - J_ab E_ac`, `hModels`) and onto a trivial summand (`sOp δ E₀₀`,
`wModel`); the socles are `ker ℓ ∩ A` modulo `Kω` and `Γ` modulo `A`.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Wrappers

variable {K : Type} [Field K]

/-- `a ↦ a ⊕ a`, `End(W) → End(W ⊕ W)`. -/
def diagEnd (W : Type*) [AddCommGroup W] [Module K W] :
    Module.End K W →ₗ[K] Module.End K (W × W) where
  toFun a := a.prodMap a
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

/-- The criterion of `isAInjectiveK_of_functional` for `(W ⊕ 0)/(P₀ ⊕ 0)` inside `W ⊕ W`. -/
theorem isAInjectiveK_prod {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (P₀ : Submodule K W) (hP₀ : ∀ g, ∀ x ∈ P₀, ρ g x ∈ P₀)
    (e : Module.End K W) (he : e ∈ envAlg ρ) (hee : e * e = e) (μ : W →ₗ[K] K)
    (hμP : ∀ t ∈ P₀, μ t = 0)
    (huniq : ∀ t, (∀ b ∈ envAlg ρ, μ ((e * b) t) = 0) → t ∈ P₀)
    (hsurj : ∀ χ : Module.End K W →ₗ[K] K, (∀ b ∈ envAlg ρ, χ (e * b) = χ b) →
      ∃ t, ∀ b ∈ envAlg ρ, μ ((e * b) t) = χ b) :
    IsAInjectiveK ρ (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod P₀ ⊥) := by
  refine isAInjectiveK_of_functional ρ (prodRep ρ ρ) _ _ ?_ ?_ (diagEnd W) (fun _ => rfl) e he hee
    (μ.comp (LinearMap.fst K W W)) ?_ ?_ ?_
  · rintro g ⟨x₁, x₂⟩ ⟨-, hx₂⟩
    refine ⟨trivial, ?_⟩
    change x₂ ∈ (⊥ : Submodule K W) at hx₂
    change ρ g x₂ ∈ (⊥ : Submodule K W)
    rw [Submodule.mem_bot] at hx₂ ⊢
    rw [hx₂, map_zero]
  · rintro g ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    refine ⟨hP₀ g x₁ hx₁, ?_⟩
    change x₂ ∈ (⊥ : Submodule K W) at hx₂
    change ρ g x₂ ∈ (⊥ : Submodule K W)
    rw [Submodule.mem_bot] at hx₂ ⊢
    rw [hx₂, map_zero]
  · rintro ⟨t₁, t₂⟩ ⟨ht₁, -⟩
    exact hμP t₁ ht₁
  · rintro ⟨t₁, t₂⟩ ⟨-, ht₂⟩ h
    refine ⟨huniq t₁ fun b hb => h b hb, ht₂⟩
  · intro χ hχ
    obtain ⟨t, ht⟩ := hsurj χ hχ
    exact ⟨(t, 0), ⟨trivial, Submodule.zero_mem _⟩, fun b hb => ht b hb⟩

/-- Indecomposability of `(W ⊕ 0)/(P₀ ⊕ 0)` from an essential socle `S₀/P₀`. -/
theorem isIndecK_prod {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (P₀ S₀ : Submodule K W) (hlt : P₀ < ⊤) (hS : ¬ S₀ ≤ P₀)
    (hsoc : ∀ X : Submodule K W, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → P₀ < X → S₀ ≤ X) :
    IsIndecK (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod P₀ ⊥) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := IsConcreteLE.exists_of_lt hlt
    refine lt_of_le_of_ne (Submodule.prod_mono le_top le_rfl) fun h => ht ?_
    have : (t, (0 : W)) ∈ Submodule.prod P₀ ⊥ := h ▸ ⟨trivial, Submodule.zero_mem _⟩
    exact this.1
  intro N₁ N₂ hP₁ hP₂ h₁ h₂ hinf hsup
  by_contra hne
  push Not at hne
  have key : ∀ N : Submodule K (W × W), Submodule.prod P₀ ⊥ ≤ N →
      (∀ g, ∀ x ∈ N, prodRep ρ ρ g x ∈ N) → N ≤ Submodule.prod ⊤ ⊥ → N ≠ Submodule.prod P₀ ⊥ →
      ∀ s ∈ S₀, ((s, 0) : W × W) ∈ N := by
    intro N hP hN hle hne s hs
    let X := N.comap (LinearMap.inl K W W)
    have hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X := fun g x hx => by
      have := hN g _ hx
      change (ρ g x, ρ g 0) ∈ N at this
      rwa [map_zero] at this
    have hPX : P₀ < X := by
      refine lt_of_le_of_ne (fun p hp => hP ⟨hp, Submodule.zero_mem _⟩) fun h => hne ?_
      refine le_antisymm (fun z hz => ?_) hP
      have hz2 : z.2 = 0 := (Submodule.mem_bot K).1 (hle hz).2
      refine ⟨?_, by rw [hz2]; exact Submodule.zero_mem _⟩
      have : z.1 ∈ X := by
        change (z.1, (0 : W)) ∈ N
        rw [← hz2]
        exact hz
      rw [← h] at this
      exact this
    exact hsoc X hX hPX hs
  have hle₁ : N₁ ≤ Submodule.prod ⊤ ⊥ := hsup ▸ le_sup_left
  have hle₂ : N₂ ≤ Submodule.prod ⊤ ⊥ := hsup ▸ le_sup_right
  apply hS
  intro s hs
  have : ((s, 0) : W × W) ∈ N₁ ⊓ N₂ :=
    ⟨key N₁ hP₁ h₁ hle₁ hne.1 s hs, key N₂ hP₂ h₂ hle₂ hne.2 s hs⟩
  rw [hinf] at this
  exact this.1

end Wrappers

section Operators

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

/-- `𝒜 = End_C(T)`. -/
noncomputable abbrev spComm (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Submodule K (Module.End K Tm) :=
  commutant ({sqX, yOp J} : Set (Module.End K Tm))

omit [CharP K 2] in
theorem sqX_symm (X : Tm) : (sqX X)ᵀ = sqX X := by
  change (X + Xᵀ)ᵀ = X + Xᵀ
  rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem add_self_mat (X : Tm) : X + X = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

theorem sqX_sqX (X : Tm) : sqX (sqX X) = 0 := by
  change sqX X + (sqX X)ᵀ = 0
  rw [sqX_symm, add_self_mat]

theorem sqX_of_symm {S : Tm} (hS : Sᵀ = S) : sqX S = 0 := by
  change S + Sᵀ = 0
  rw [hS, add_self_mat]

omit [CharP K 2] in
theorem sqX_transpose (X : Tm) : sqX Xᵀ = sqX X := by
  change Xᵀ + Xᵀᵀ = X + Xᵀ
  rw [Matrix.transpose_transpose, add_comm]

theorem sOp_mem_sp {J : Tm} (hJ : (ClForm.symplectic J).Valid) {ψ : Module.Dual K Tm}
    (hψ : ∀ X ∈ (altSub : Submodule K Tm), ψ X = 0) {S : Tm} (hS : Sᵀ = S) :
    sOp ψ S ∈ spComm J := by
  rw [spComm, mem_spComm_iff]
  refine ⟨(mem_commutant_sqX_iff' _).1 (sOp_mem (symm_of_alt hψ) hS), fun X => ?_⟩
  have h1 : sOp ψ S (yOp J X) = 0 := by
    rw [sOp_apply, yOp_apply, map_smul, hψ _ (omega_mem_alt hJ), smul_zero, zero_smul]
  have h2 : yOp J (sOp ψ S X) = 0 := by
    rw [yOp_apply, sOp_apply, map_smul, map_smul, sqX_of_symm hS, map_zero, smul_zero, zero_smul]
  rw [h1, h2]

theorem aOp_mem_sp {J : Tm} (hJ : (ClForm.symplectic J).Valid) {φ : Module.Dual K Tm}
    (hφ : φ (omegaMat J) = 0) {M : Tm} (hM : ellMat J (sqX M) = 0) :
    aOp φ M ∈ spComm J := by
  rw [spComm, mem_spComm_iff]
  refine ⟨(mem_commutant_sqX_iff' _).1 (aOp_mem φ M), fun X => ?_⟩
  have h1 : aOp φ M (yOp J X) = 0 := by
    simp [aOp_apply, yOp_apply, omega_symm hJ, hφ]
  have h2 : yOp J (aOp φ M X) = 0 := by
    rw [yOp_apply, aOp_apply, map_add, map_smul, map_smul, sqX_transpose, map_add, map_smul,
      map_smul, hM, smul_zero, smul_zero, add_zero, zero_smul]
  rw [h1, h2]

theorem sqX_mem_sp {J : Tm} (hJ : (ClForm.symplectic J).Valid) :
    (sqX : Module.End K Tm) ∈ spComm J := by
  rw [spComm, mem_spComm_iff]
  refine ⟨fun X => by rw [sqX_transpose, sqX_symm], fun X => ?_⟩
  rw [yOp_apply, yOp_apply, map_smul, sqX_of_symm (omega_symm hJ), smul_zero, sqX_sqX, map_zero,
    zero_smul]

omit [CharP K 2] in
theorem one_mem_sp (J : Tm) : (1 : Module.End K Tm) ∈ spComm J := fun s _ => by
  rw [one_mul, mul_one]

omit [CharP K 2] in
/-- `𝒜` is closed under products. -/
theorem mul_mem_sp {J : Tm} {a b : Module.End K Tm} (ha : a ∈ spComm J) (hb : b ∈ spComm J) :
    a * b ∈ spComm J := fun s hs => by
  rw [mul_assoc, hb s hs, ← mul_assoc, ha s hs, mul_assoc]

omit [CharP K 2] in
/-- `ℓ(b a) ω = ℓ(a) b ω` for `b ∈ 𝒜` and `a ∈ A`. -/
theorem ell_comm {J : Tm} {b : Module.End K Tm} (hb : b ∈ spComm J) {a : Tm}
    (ha : a ∈ (altSub : Submodule K Tm)) :
    ellMat J (b a) • omegaMat J = ellMat J a • b (omegaMat J) := by
  obtain ⟨Y, rfl⟩ := ha
  have hy := ((mem_spComm_iff J b).1 hb).2 Y
  have hx := LinearMap.congr_fun (hb sqX (Or.inl rfl)) Y
  change b (sqX Y) = sqX (b Y) at hx
  rw [yOp_apply, yOp_apply, map_smul, ← hx] at hy
  exact hy.symm

/-- A vector `v` with `ℓ(x v) = 1`. -/
theorem exists_ell_one {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) :
    ∃ a b : Fin (2 * m), a < b ∧ J a b ≠ 0 := by
  have hdet := hJ.2.2
  let a : Fin (2 * m) := ⟨0, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, J a b ≠ 0 := by
    by_contra h
    push Not at h
    exact (isUnit_iff_ne_zero.1 hdet) (Matrix.det_eq_zero_of_row_eq_zero a h)
  have hab : a ≠ b := fun h => hb (h ▸ hJ.2.1 a)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, hb⟩
  · refine ⟨b, a, h, ?_⟩
    have := congrFun (congrFun (J_symm hJ) a) b
    rw [Matrix.transpose_apply] at this
    rwa [this]

theorem ell_sqX_single {J : Tm} (hJ : (ClForm.symplectic J).Valid) (a b : Fin (2 * m)) :
    ellMat J (sqX (Matrix.single a b (1 : K))) = J a b := by
  have h := ellMat_sym J (J_symm hJ) hJ.2.1 (Pi.single a 1) (Pi.single b 1)
  rw [← Matrix.single_eq_single_vecMulVec_single, ← Matrix.single_eq_single_vecMulVec_single] at h
  change ellMat J (Matrix.single a b 1 + (Matrix.single a b 1)ᵀ) = _
  rw [Matrix.transpose_single, h]
  simp [Matrix.mulVec_single, single_dotProduct]

/-- `b ω ∈ Kω` for `b ∈ 𝒜`. -/
theorem omega_inv {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) {b : Module.End K Tm}
    (hb : b ∈ spComm J) : b (omegaMat J) ∈ (K ∙ omegaMat J) := by
  obtain ⟨a, c, -, hac⟩ := exists_ell_one hJ hm
  have hℓ : ellMat J (sqX ((J a c)⁻¹ • Matrix.single a c (1 : K))) = 1 := by
    rw [map_smul, map_smul, ell_sqX_single hJ, smul_eq_mul, inv_mul_cancel₀ hac]
  have h := ell_comm hb (a := sqX ((J a c)⁻¹ • Matrix.single a c (1 : K))) ⟨_, rfl⟩
  rw [hℓ, one_smul] at h
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Operators

end GroupIso.Classical.P6bC2Sq
