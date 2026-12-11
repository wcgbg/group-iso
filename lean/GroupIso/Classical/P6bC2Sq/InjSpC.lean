import GroupIso.Classical.P6bC2Sq.InjSpB

/-!
# The symplectic injective model `I_0` for odd `m`

Helper for `GroupIso.Classical.sp_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`), in the notation of
`InjSpA.lean`. For `m` odd, `ℓ(ω) = 1`, `y` restricted to `A` is the projection `a ↦ ℓ(a) ω`, and
`u` (the strictly upper part of `ω`, `x u = ω`) spans with `ω` a summand `C/(x + y)` of `T`. The
projection onto it is `e X = ℓ(x X) u + ℓ(Xᵀ) ω` (`opO`), and `I_0 = T/(A ∩ ker ℓ)` is the dual of
`e 𝒜` through `μ X = ℓ(Xᵀ)` (`oddModel`); its socle is `A/(A ∩ ker ℓ)`.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Odd

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

omit [CharP K 2] in
/-- `X ↦ Xᵀ`. -/
def trL : Module.End K Tm where
  toFun X := Xᵀ
  map_add' X Y := Matrix.transpose_add X Y
  map_smul' c X := Matrix.transpose_smul c X

omit [CharP K 2] in
@[simp] theorem trL_apply (X : Tm) : trL X = Xᵀ := rfl

/-- `β ↦ (X ↦ (β X + β Xᵀ) u + β X ω)`. -/
noncomputable def opOL (J : Tm) : Module.Dual K Tm →ₗ[K] Module.End K Tm where
  toFun β :=
    { toFun := fun X => (β X + β Xᵀ) • uOm J + β X • omegaMat J
      map_add' := fun X Y => by
        simp only [map_add, Matrix.transpose_add, add_smul]; abel
      map_smul' := fun c X => by
        simp only [map_smul, Matrix.transpose_smul, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul, mul_add] }
  map_add' β γ := by
    ext X : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_smul]
    abel
  map_smul' c β := by
    ext X : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_add, smul_smul, mul_add]

omit [CharP K 2] in
theorem opOL_apply (J : Tm) (β : Module.Dual K Tm) (X : Tm) :
    opOL J β X = (β X + β Xᵀ) • uOm J + β X • omegaMat J := rfl

theorem natCast_odd (hm : ¬ Even m) : (m : K) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hm
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

theorem natCast_even (hm : Even m) : (m : K) = 0 := by
  obtain ⟨k, rfl⟩ := hm
  push_cast
  rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

theorem uOm_transpose {J : Tm} (hJ : (ClForm.symplectic J).Valid) :
    (uOm J)ᵀ = uOm J + omegaMat J := by
  have h : uOm J + (uOm J)ᵀ = omegaMat J := sqX_uOm hJ
  rw [← h, ← add_assoc, add_self_mat, zero_add]

theorem ell_uOm {J : Tm} (hJ : (ClForm.symplectic J).Valid) :
    ellMat J (uOm J) = ellMat J (omegaMat J) := by
  have h : uOm J + (uOm J)ᵀ = omegaMat J := sqX_uOm hJ
  rw [← h, map_add, ell_uOm_transpose, add_zero]

omit [CharP K 2] in
theorem ell_sqX (J X : Tm) : ellMat J (sqX X) = ellMat J X + ellMat J Xᵀ := by
  change ellMat J (X + Xᵀ) = _
  rw [map_add]

/-- `I_0 = T/(A ∩ ker ℓ)` for odd `m`. -/
theorem oddModel {G : Type*} [Group G] {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm1 : 1 ≤ m)
    (hm : ¬ Even m) (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J) :
    IsAInjectiveK ρ (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod (ellKer J) ⊥) ∧
      IsIndecK (prodRep ρ ρ) (Submodule.prod ⊤ ⊥) (Submodule.prod (ellKer J) ⊥) := by
  have hinv : ∀ X : Submodule K Tm, (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X := fun X hX b hb => mem_of_envAlg ρ X hX (hρ ▸ hb)
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  set ω := omegaMat J with hωdef
  set u := uOm J with hudef
  have hℓω : ellMat J ω = 1 := by rw [ell_omega hJ, natCast_odd hm]
  have hω0 : ω ≠ 0 := fun h => by rw [h, map_zero] at hℓω; exact zero_ne_one hℓω
  have hωs : ωᵀ = ω := omega_symm hJ
  have hxu : sqX u = ω := sqX_uOm hJ
  have hxω : sqX ω = 0 := sqX_of_symm hωs
  have hℓut : ellMat J uᵀ = 0 := ell_uOm_transpose J
  have hut : uᵀ = u + ω := uOm_transpose hJ
  have hωA : ω ∈ (altSub : Submodule K Tm) := omega_mem_alt hJ
  set μ : Module.Dual K Tm := (ellMat J).comp trL with hμdef
  have hμ : ∀ X, μ X = ellMat J Xᵀ := fun X => rfl
  set e := opOL J μ with hedef
  have he : ∀ X, e X = ellMat J (sqX X) • u + ellMat J Xᵀ • ω := fun X => by
    rw [hedef, opOL_apply, hμ, hμ, Matrix.transpose_transpose, ell_sqX, add_comm (ellMat J X)]
  -- `e ∈ 𝒜`
  have hem : e ∈ spComm J := by
    rw [spComm, mem_spComm_iff]
    refine ⟨fun X => ?_, fun X => ?_⟩
    · have h2 : ∀ c : K, c • ω + c • ω = 0 := fun c => by
        rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
      have h3 : ∀ a c : K, (a + c) • ω + c • ω = a • ω := fun a c => by
        rw [add_smul, add_assoc, h2, add_zero]
      rw [he, he, sqX_transpose, Matrix.transpose_transpose, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_smul, hut, hωs, ell_sqX, smul_add,
        add_assoc ((ellMat J X + ellMat J Xᵀ) • u), h3]
    · have h1 : e (yOp J X) = ellMat J (sqX X) • ω := by
        rw [yOp_apply, ← hωdef, map_smul, he, hxω, map_zero, zero_smul, zero_add, hωs, hℓω,
          one_smul]
      have h2 : yOp J (e X) = ellMat J (sqX X) • ω := by
        rw [yOp_apply, ← hωdef, he, map_add, map_smul, map_smul, hxu, hxω, smul_zero, add_zero,
          map_smul, hℓω, smul_eq_mul, mul_one]
      rw [h1, h2]
  have hμe : ∀ Y, μ (e Y) = μ Y := fun Y => by
    rw [he, hμ, hμ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, map_add,
      map_smul, map_smul, hℓut, hωs, hℓω, smul_zero, zero_add, smul_eq_mul, mul_one]
  have hxe : ∀ X, ellMat J (sqX (e X)) = ellMat J (sqX X) := fun X => by
    rw [he, map_add, map_smul, map_smul, hxu, hxω, smul_zero, add_zero, map_smul, hℓω,
      smul_eq_mul, mul_one]
  have hee : e * e = e := by
    ext X : 1
    change e (e X) = e X
    rw [he (e X), hxe, ← hμ, hμe, hμ, ← he]
  have hkerinv : ∀ g, ∀ x ∈ ellKer J, ρ g x ∈ ellKer J := by
    rintro g x ⟨hxA, hxℓ⟩
    refine ⟨alt_inv_sp (hgA g) x hxA, ?_⟩
    change ellMat J x = 0 at hxℓ
    have h := ell_comm (hgA g) hxA
    rw [hxℓ, zero_smul] at h
    exact (smul_eq_zero.1 h).resolve_right hω0
  have hμker : ∀ t ∈ ellKer J, μ t = 0 := by
    rintro t ⟨⟨Y, rfl⟩, ht⟩
    rw [hμ, sqX_symm]
    exact ht
  refine ⟨?_, ?_⟩
  · refine isAInjectiveK_prod ρ (ellKer J) hkerinv e (hρ ▸ hem) hee μ hμker ?_ ?_
    · intro t ht
      have ht' : ∀ b ∈ spComm J, μ (b t) = 0 := fun b hb => by
        have := ht b (hρ ▸ hb)
        rwa [mul_apply_eq_comp, hμe] at this
      have htA : t ∈ (altSub : Submodule K Tm) := by
        by_contra htA
        obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
        have h := ht' _ (sOp_mem_sp hJ hψA hωs)
        rw [sOp_apply, hψ, one_smul, hμ, hωs, hℓω] at h
        exact one_ne_zero h
      refine ⟨htA, ?_⟩
      have h := ht' 1 (one_mem_sp J)
      obtain ⟨Y, rfl⟩ := htA
      rw [one_apply_eq_self, hμ, sqX_symm] at h
      exact h
    · intro χ hχ
      let lam : Module.Dual K (Module.Dual K Tm) := χ.comp (opOL J)
      refine ⟨(Module.evalEquiv K _).symm lam, fun b hb => ?_⟩
      have hb' : b ∈ spComm J := hρ ▸ hb
      have hbc : ∀ X, b Xᵀ = (b X)ᵀ := ((mem_spComm_iff J b).1 hb').1
      have heq : e * b = opOL J (μ.comp b) := by
        ext X : 1
        change opOL J μ (b X) = opOL J (μ.comp b) X
        simp only [opOL_apply, LinearMap.comp_apply, hbc]
      rw [mul_apply_eq_comp, hμe, ← hχ b hb, heq]
      change μ (b _) = lam (μ.comp b)
      rw [← LinearMap.comp_apply μ b, Module.apply_evalEquiv_symm_apply]
  · have hnot : ¬ (altSub : Submodule K Tm) ≤ ellKer J := fun h => by
      have := (h hωA).2
      change ellMat J ω = 0 at this
      rw [hℓω] at this
      exact one_ne_zero this
    have hlt : ellKer J < ⊤ := lt_top_iff_ne_top.2 fun h => by
      have hmem : Matrix.single (⟨0, by omega⟩ : Fin (2 * m)) (⟨0, by omega⟩ : Fin (2 * m))
          (1 : K) ∈ ellKer J := h ▸ Submodule.mem_top
      exact single00_not_alt (K := K) (by omega) hmem.1
    refine isIndecK_prod ρ (ellKer J) altSub hlt hnot ?_
    intro X hX hltX
    obtain ⟨t, htX, htk⟩ := IsConcreteLE.exists_of_lt hltX
    have hker : ellKer J ≤ X := hltX.le
    -- `ω ∈ X`
    have hωX : ω ∈ X := by
      by_cases htA : t ∈ (altSub : Submodule K Tm)
      · have hℓt : ellMat J t ≠ 0 := fun h => htk ⟨htA, h⟩
        have h1 : t - ellMat J t • ω ∈ ellKer J := by
          refine ⟨Submodule.sub_mem _ htA (Submodule.smul_mem _ _ hωA), ?_⟩
          change ellMat J (t - ellMat J t • ω) = 0
          rw [map_sub, map_smul, hℓω, smul_eq_mul, mul_one, sub_self]
        have h2 := X.sub_mem htX (hker h1)
        rw [sub_sub_cancel] at h2
        have h3 := X.smul_mem (ellMat J t)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ hℓt, one_smul] at h3
      · obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
        have := hinv X hX _ (sOp_mem_sp hJ hψA hωs) t htX
        rwa [sOp_apply, hψ, one_smul] at this
    intro a ha
    have h1 : a - ellMat J a • ω ∈ ellKer J := by
      refine ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hωA), ?_⟩
      change ellMat J (a - ellMat J a • ω) = 0
      rw [map_sub, map_smul, hℓω, smul_eq_mul, mul_one, sub_self]
    have := X.add_mem (hker h1) (X.smul_mem (ellMat J a) hωX)
    rwa [sub_add_cancel] at this

end Odd

end GroupIso.Classical.P6bC2Sq
