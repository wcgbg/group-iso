import GroupIso.Classical.P6bC2Sq.InjSpA

/-!
# The symplectic injective models `I_W = T/A` and `I_H = T/Kω`

Helpers for `GroupIso.Classical.sp_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`), in the notation of
`InjSpA.lean`.

* `wModel`: `T/A` is injective over `𝒜 = End_C(T)` (the idempotent `X ↦ X₀₀ E₀₀` onto a trivial
  summand) and indecomposable (every `𝒜`-submodule strictly above `A` contains `Γ`).
* `hModel`: `T/Kω` is injective (the idempotent `aOp φ M` onto a summand `C/(y)`, with
  `M = J_ac E_ab - J_ab E_ac`, `ℓ(x M) = 0`, and `φ(M) = 1`, `φ(Mᵀ) = φ(ω) = 0`) and
  indecomposable (every `𝒜`-submodule strictly above `Kω` contains `A ∩ ker ℓ`).
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Models

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

omit [CharP K 2] in
theorem exists_not_mem_finset {n : ℕ} (s : Finset (Fin n)) (hs : s.card < n) : ∃ i, i ∉ s := by
  by_contra h
  push Not at h
  have := Finset.card_le_card (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

omit [CharP K 2] in
/-- `A` is invariant under `𝒜`. -/
theorem alt_inv_sp {J : Tm} {b : Module.End K Tm} (hb : b ∈ spComm J) :
    ∀ x ∈ (altSub : Submodule K Tm), b x ∈ altSub := by
  rintro _ ⟨Y, rfl⟩
  refine ⟨b Y, ?_⟩
  have hx := LinearMap.congr_fun (hb sqX (Or.inl rfl)) Y
  exact hx.symm

/-- `I_W = T/A`. -/
theorem wModel {G : Type*} [Group G] {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m)
    (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J) :
    IsAInjectiveK ρ (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod altSub ⊥) ∧
      IsIndecK (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod altSub ⊥) := by
  have hinv : ∀ X : Submodule K Tm, (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X := fun X hX b hb => mem_of_envAlg ρ X hX (hρ ▸ hb)
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  refine ⟨?_, ?_⟩
  · let δ : Module.Dual K Tm :=
      (LinearMap.proj i0).comp (LinearMap.proj (R := K) (φ := fun _ : Fin (2 * m) => Fin (2 * m) → K) i0)
    have hδ : ∀ X : Tm, δ X = X i0 i0 := fun X => rfl
    let E : Tm := Matrix.single i0 i0 1
    have hEs : Eᵀ = E := by simp [E]
    have hE : ∀ c : K, (c • E) i0 i0 = c := fun c => by simp [E]
    have hδA : ∀ t ∈ (altSub : Submodule K Tm), δ t = 0 := fun t ht => diag_alt ht i0
    let e := sOp δ E
    have hem : e ∈ envAlg ρ := hρ ▸ sOp_mem_sp hJ hδA hEs
    have hee : e * e = e := by
      ext X : 1
      change sOp δ E (sOp δ E X) = sOp δ E X
      simp only [sOp_apply, hδ, hE]
    have heb : ∀ Y, δ (e Y) = δ Y := fun Y => by
      change (δ Y • E) i0 i0 = Y i0 i0
      rw [hE, hδ]
    refine isAInjectiveK_prod ρ altSub (fun g => alt_inv_sp (hgA g)) e hem hee δ hδA ?_ ?_
    · intro t ht
      by_contra htA
      obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
      have h := ht (sOp ψ E) (hρ ▸ sOp_mem_sp hJ hψA hEs)
      rw [mul_apply_eq_comp, heb, hδ, sOp_apply, hE, hψ] at h
      exact one_ne_zero h
    · intro χ hχ
      let lam : Module.Dual K (Module.Dual K Tm) := χ.comp (sOpL E)
      refine ⟨(Module.evalEquiv K _).symm lam, fun b hb => ?_⟩
      have heq : e * b = sOp (δ.comp b) E := rfl
      rw [mul_apply_eq_comp, heb, ← hχ b hb, heq]
      change δ (b _) = lam (δ.comp b)
      rw [← LinearMap.comp_apply δ b, Module.apply_evalEquiv_symm_apply]
  · have hS : ¬ (symSub : Submodule K Tm) ≤ altSub := fun h =>
      single00_not_alt (K := K) (by omega) (h (single00_sym (by omega)))
    refine isIndecK_prod ρ altSub symSub (lt_top_iff_ne_top.2 fun h => hS (h ▸ le_top)) hS ?_
    intro X hX hlt
    obtain ⟨t, htX, htA⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
    intro S hS
    have hSt : Sᵀ = S := by
      have h : S + Sᵀ = 0 := hS
      calc Sᵀ = S + Sᵀ + S := by rw [add_comm S, add_assoc, add_self_mat, add_zero]
        _ = S := by rw [h, zero_add]
    have := hinv X hX _ (sOp_mem_sp hJ hψA hSt) t htX
    rwa [sOp_apply, hψ, one_smul] at this

/-- The data of the summand `C/(y)`: indices `a, b, c, d, e` with `J_ab ≠ 0`, `c ∉ {a, b}`,
`d ∉ {a, b, c}` and `ω_de ≠ 0`. -/
theorem exists_hData {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 2 ≤ m) :
    ∃ a b c d e : Fin (2 * m), J a b ≠ 0 ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      omegaMat J d e ≠ 0 := by
  classical
  obtain ⟨a, b, -, hab⟩ := exists_ell_one hJ (by omega)
  obtain ⟨c, hc⟩ := exists_not_mem_finset {a, b} (by
    have := Finset.card_le_two (a := a) (b := b); omega)
  obtain ⟨d, hd⟩ := exists_not_mem_finset {a, b, c} (by
    have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  obtain ⟨e, he⟩ : ∃ e, omegaMat J d e ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : omegaMat J * J = 1 := Matrix.nonsing_inv_mul J hJ.2.2
    have h2 := congrFun (congrFun h1 d) d
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
    simp [h] at h2
  exact ⟨a, b, c, d, e, hab, hc.1, hc.2, hd.1, hd.2.1, hd.2.2, he⟩

/-- `I_H = T/Kω`. -/
theorem hModel {G : Type*} [Group G] {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 2 ≤ m)
    (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J) :
    IsAInjectiveK ρ (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod (K ∙ omegaMat J) ⊥) ∧
      IsIndecK (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod (K ∙ omegaMat J) ⊥) := by
  have hinv : ∀ X : Submodule K Tm, (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X := fun X hX b hb => mem_of_envAlg ρ X hX (hρ ▸ hb)
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  set ω := omegaMat J with hωdef
  obtain ⟨a, b, c, d, e, hab, hca, hcb, hda, hdb, hdc, hde⟩ := exists_hData hJ hm
  -- the matrix `M = J_ac E_ab - J_ab E_ac`
  set M : Tm := J a c • Matrix.single a b 1 - J a b • Matrix.single a c 1 with hMdef
  have hMac : M a c = - J a b := by simp [hMdef, Ne.symm hcb]
  have hMac0 : M a c ≠ 0 := by rw [hMac]; exact neg_ne_zero.2 hab
  have hMca : M c a = 0 := by simp [hMdef, hca, Ne.symm hca]
  have hMde : M d e = 0 := by simp [hMdef, Ne.symm hda]
  have hMed : M e d = 0 := by simp [hMdef, Ne.symm hdb, Ne.symm hdc]
  have hMℓ : ellMat J (sqX M) = 0 := by
    rw [hMdef, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ell_sqX_single hJ,
      ell_sqX_single hJ, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  -- the functional `φ`
  let φ : Module.Dual K Tm :=
    { toFun := fun X => (M a c * ω d e)⁻¹ * (X a c * ω d e - X d e * ω a c)
      map_add' := fun X Y => by simp only [Matrix.add_apply]; ring
      map_smul' := fun k X => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ : ∀ X : Tm, φ X = (M a c * ω d e)⁻¹ * (X a c * ω d e - X d e * ω a c) := fun X => rfl
  have hφM : φ M = 1 := by
    rw [hφ, hMde, zero_mul, sub_zero]
    exact inv_mul_cancel₀ (mul_ne_zero hMac0 hde)
  have hφMt : φ Mᵀ = 0 := by
    rw [hφ, Matrix.transpose_apply, Matrix.transpose_apply, hMca, hMed]; ring
  have hφω : φ ω = 0 := by rw [hφ]; ring
  have hlin : ∀ X : Tm, X d e = 0 → X a c ≠ 0 → X ∉ (K ∙ ω) := by
    intro X hX1 hX2 hX
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hX
    have h1 := congrFun (congrFun hk d) e
    rw [Matrix.smul_apply, hX1, smul_eq_mul] at h1
    have hk0 : k = 0 := (mul_eq_zero.1 h1).resolve_right hde
    rw [hk0, zero_smul] at hk
    exact hX2 (by rw [← hk]; rfl)
  have hωinv : ∀ g, ∀ x ∈ (K ∙ ω), ρ g x ∈ (K ∙ ω) := fun g x hx => by
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ (omega_inv hJ (by omega) (hgA g))
  have hdual : ∀ t, t ∉ (K ∙ ω) → ∃ φ' : Module.Dual K Tm, φ' ω = 0 ∧ φ' t = 1 := by
    intro t ht
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    refine ⟨(f t)⁻¹ • f, ?_, inv_mul_cancel₀ hf⟩
    have : f ω ∈ (K ∙ ω).map f := ⟨ω, Submodule.mem_span_singleton_self _, rfl⟩
    rw [hmap, Submodule.mem_bot] at this
    simp [this]
  refine ⟨?_, ?_⟩
  · let E := aOp φ M
    have hem : E ∈ envAlg ρ := hρ ▸ aOp_mem_sp hJ hφω hMℓ
    have hEY : ∀ Y, φ (E Y) = φ Y := fun Y => by
      change φ (φ Y • M + φ Yᵀ • Mᵀ) = φ Y
      rw [map_add, map_smul, map_smul, hφM, hφMt, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
        add_zero]
    have hEYt : ∀ Y, φ (E Y)ᵀ = φ Yᵀ := fun Y => by
      change φ (φ Y • M + φ Yᵀ • Mᵀ)ᵀ = φ Yᵀ
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_transpose, map_add, map_smul, map_smul, hφM, hφMt, smul_eq_mul,
        smul_eq_mul, mul_one, mul_zero, zero_add]
    have hee : E * E = E := by
      ext X : 1
      change aOp φ M (E X) = E X
      rw [aOp_apply, hEY, hEYt]
      rfl
    refine isAInjectiveK_prod ρ (K ∙ ω) hωinv E hem hee φ
      (fun t ht => by
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 ht
        rw [map_smul, hφω, smul_zero]) ?_ ?_
    · intro t ht
      by_contra htω
      obtain ⟨φ', hφ'ω, hφ't⟩ := hdual t htω
      have h := ht (aOp φ' M) (hρ ▸ aOp_mem_sp hJ hφ'ω hMℓ)
      rw [mul_apply_eq_comp, hEY, aOp_apply, map_add, map_smul, map_smul, hφM, hφMt, hφ't,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at h
      exact one_ne_zero h
    · intro χ hχ
      let lam : Module.Dual K (Module.Dual K Tm) := χ.comp (aOpL M)
      refine ⟨(Module.evalEquiv K _).symm lam, fun b hb => ?_⟩
      have hb' : b ∈ spComm J := hρ ▸ hb
      have hbc : ∀ X, b Xᵀ = (b X)ᵀ := ((mem_spComm_iff J b).1 hb').1
      have heq : E * b = aOp (φ.comp b) M := by
        ext X : 1
        change aOp φ M (b X) = aOp (φ.comp b) M X
        simp only [aOp_apply, LinearMap.comp_apply, hbc]
      rw [mul_apply_eq_comp, hEY, ← hχ b hb, heq]
      change φ (b _) = lam (φ.comp b)
      rw [← LinearMap.comp_apply φ b, Module.apply_evalEquiv_symm_apply]
  · -- the socle `A ∩ ker ℓ`
    have hxM : sqX M ∈ ellKer J := ⟨⟨M, rfl⟩, hMℓ⟩
    have hxMω : sqX M ∉ (K ∙ ω) := hlin _ (by
        change M d e + M e d = 0; rw [hMde, hMed, add_zero])
      (by change M a c + M c a ≠ 0; rw [hMca, add_zero]; exact hMac0)
    refine isIndecK_prod ρ (K ∙ ω) (ellKer J)
      (lt_top_iff_ne_top.2 fun h => hlin M hMde hMac0 (h ▸ trivial))
      (fun h => hxMω (h hxM)) ?_
    intro X hX hlt
    obtain ⟨t, htX, htω⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨φ', hφ'ω, hφ't⟩ := hdual t htω
    rintro _ ⟨⟨Y, rfl⟩, hY⟩
    change ellMat J (sqX Y) = 0 at hY
    have hYt : ellMat J (sqX Yᵀ) = 0 := by rw [sqX_transpose]; exact hY
    have h1 := hinv X hX _ (aOp_mem_sp hJ hφ'ω hY) t htX
    have h2 := hinv X hX _ (aOp_mem_sp hJ hφ'ω hYt) t htX
    rw [aOp_apply, hφ't, one_smul] at h1 h2
    rw [Matrix.transpose_transpose] at h2
    set k := φ' tᵀ
    change Y + Yᵀ ∈ X
    by_cases hk : k = 1
    · rw [hk, one_smul] at h1
      exact h1
    · have h3 := X.add_mem h1 h2
      have hk1 : 1 + k ≠ 0 := by
        intro h
        apply hk
        rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
        exact h
      have : (1 + k) • (Y + Yᵀ) ∈ X := by
        convert h3 using 1
        module
      have h4 := X.smul_mem (1 + k)⁻¹ this
      rwa [smul_smul, inv_mul_cancel₀ hk1, one_smul] at h4

end Models

end GroupIso.Classical.P6bC2Sq
