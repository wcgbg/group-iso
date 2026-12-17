import GroupIso.Classical.P6bC2Sq.InjSpC

/-!
# The symplectic injective model `I_0` for even `m`

Helper for `GroupIso.Classical.sp_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`), in the notation of
`InjSpA.lean`. For `m` even, `ℓ(ω) = 0`, and `T` has the summand `R = ⟨u, v | y u = 0, y v = x u⟩`
of `family:sp-injectives`, with `u` the strictly upper part of `ω` (`x u = ω`) and
`v = J_ab⁻¹ E_ab`, `a < b` (`ℓ(x v) = 1`); `R` is spanned by `u, v, ω, w = x v`. The projection onto
`R` is
`e X = α(x X) u + ℓ(x X) v + α(X) ω + ℓ(Xᵀ) w`,
where `α X = ω_ij⁻¹ X_ij` for a nonzero strictly lower entry `ω_ij`, `(i, j) ≠ (b, a)`, so that
`α(ω) = 1` and `α(u) = α(v) = α(w) = 0`. The dual of `e 𝒜` is `(T ⊕ T)/{(a, ℓ(a) ω)}` through
`μ(Y₁, Y₂) = ℓ(Y₁ᵀ) + α(Y₂)` (the two generators of `R^* ≅ R`, `family:sp-injectives`), and the socle is
spanned by the class of `(0, ω)` (`evenModel`).
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Even

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

omit [CharP K 2] in
/-- `β ↦ (X ↦ β(x X) P + β(X) Q)`. -/
def opEL (P Q : Tm) : Module.Dual K Tm →ₗ[K] Module.End K Tm where
  toFun β :=
    { toFun := fun X => β (sqX X) • P + β X • Q
      map_add' := fun X Y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c X => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  map_add' β γ := by
    ext X : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_smul]
    abel
  map_smul' c β := by
    ext X : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, smul_add, smul_smul]

omit [CharP K 2] in
theorem opEL_apply (P Q : Tm) (β : Module.Dual K Tm) (X : Tm) :
    opEL P Q β X = β (sqX X) • P + β X • Q := rfl

theorem char2_smul_left (a c : K) (Z : Tm) : (a + c) • Z + a • Z = c • Z := by
  rw [add_smul, add_right_comm, ← add_smul a a, CharTwo.add_self_eq_zero, zero_smul, zero_add]

theorem char2_smul_right (a c : K) (Z : Tm) : (a + c) • Z + c • Z = a • Z := by
  rw [add_comm a c, char2_smul_left]

/-- A nonzero strictly lower entry `ω_ij` of `ω` with `(i, j) ≠ (b, a)`. -/
theorem exists_lowData {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 2 ≤ m) (a b : Fin (2 * m)) :
    ∃ i j : Fin (2 * m), j < i ∧ omegaMat J i j ≠ 0 ∧ ¬ (i = b ∧ j = a) := by
  classical
  obtain ⟨r, hr⟩ := exists_not_mem_finset {a, b} (by
    have := Finset.card_le_two (a := a) (b := b); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨s, hs⟩ : ∃ s, omegaMat J r s ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : omegaMat J * J = 1 := Matrix.nonsing_inv_mul J hJ.2.2
    have h2 := congrFun (congrFun h1 r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
    simp [h] at h2
  have hrs : r ≠ s := fun h => hs (h ▸ omega_diag hJ r)
  rcases lt_or_gt_of_ne hrs with h | h
  · refine ⟨s, r, h, ?_, fun h' => hr.1 h'.2⟩
    have := congrFun (congrFun (omega_symm hJ) s) r
    rw [Matrix.transpose_apply] at this
    rwa [← this]
  · exact ⟨r, s, h, hs, fun h' => hr.2 h'.1⟩

/-- `I_0 = (T ⊕ T)/{(a, ℓ(a) ω) : a ∈ A}` for even `m`. -/
theorem evenModel {G : Type*} [Group G] {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm2 : 2 ≤ m)
    (hm : Even m) (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J) :
    IsAInjectiveK ρ (prodRep ρ ρ) ⊤ (I0Den J) ∧ IsIndecK (prodRep ρ ρ) ⊤ (I0Den J) := by
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  set ω := omegaMat J with hωdef
  set u := uOm J with hudef
  have hℓω : ellMat J ω = 0 := by rw [ell_omega hJ, natCast_even hm]
  have hωs : ωᵀ = ω := omega_symm hJ
  have hxu : sqX u = ω := sqX_uOm hJ
  have hxω : sqX ω = 0 := sqX_of_symm hωs
  have hℓut : ellMat J uᵀ = 0 := ell_uOm_transpose J
  have hut : uᵀ = u + ω := uOm_transpose hJ
  have hωA : ω ∈ (altSub : Submodule K Tm) := omega_mem_alt hJ
  -- `v`, `w`
  obtain ⟨a, b, hab, hJab⟩ := exists_ell_one hJ (by omega)
  set v : Tm := (J a b)⁻¹ • Matrix.single a b 1 with hvdef
  set w : Tm := sqX v with hwdef
  have hℓw : ellMat J w = 1 := by
    rw [hwdef, hvdef, map_smul, map_smul, ell_sqX_single hJ, smul_eq_mul, inv_mul_cancel₀ hJab]
  have hws : wᵀ = w := sqX_symm v
  have hxw : sqX w = 0 := sqX_sqX v
  have hvt : vᵀ = v + w := by
    have h : v + vᵀ = w := rfl
    rw [← h, ← add_assoc, add_self_mat, zero_add]
  have hℓvt : ellMat J vᵀ = 0 := ell_lower J _ fun p q hpq => by
    simp only [hvdef, Matrix.transpose_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hpq) (not_lt.2 hab.le)
    · simp
  -- `α`
  obtain ⟨i, j, hji, hωij, hij⟩ := exists_lowData hJ hm2 a b
  let α : Module.Dual K Tm :=
    { toFun := fun X => (ω i j)⁻¹ * X i j
      map_add' := fun X Y => by simp only [Matrix.add_apply]; ring
      map_smul' := fun c X => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hα : ∀ X : Tm, α X = (ω i j)⁻¹ * X i j := fun X => rfl
  have hαω : α ω = 1 := by rw [hα]; exact inv_mul_cancel₀ hωij
  have hαu : α u = 0 := by rw [hα]; simp [hudef, uOm, not_lt.2 hji.le]
  have hvij : v i j = 0 := by
    simp only [hvdef, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hji) (not_lt.2 hab.le)
    · simp
  have hαv : α v = 0 := by rw [hα, hvij, mul_zero]
  have hαw : α w = 0 := by
    rw [hα]
    change (ω i j)⁻¹ * (v i j + v j i) = 0
    rw [hvij]
    simp only [hvdef, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · exact absurd ⟨h.2.symm, h.1.symm⟩ hij
    · simp
  clear_value w v
  -- `μ₁ = ℓ ∘ τ` and the idempotent
  set μ₁ : Module.Dual K Tm := (ellMat J).comp trL with hμ₁def
  have hμ₁ : ∀ X, μ₁ X = ellMat J Xᵀ := fun X => rfl
  have hμ₁x : ∀ X, μ₁ (sqX X) = ellMat J (sqX X) := fun X => by rw [hμ₁, sqX_symm]
  set e : Module.End K Tm := opEL u ω α + opEL v w μ₁ with hedef
  have he : ∀ X, e X = α (sqX X) • u + ellMat J (sqX X) • v + α X • ω + ellMat J Xᵀ • w :=
    fun X => by
      rw [hedef, LinearMap.add_apply, opEL_apply, opEL_apply, hμ₁x, hμ₁]
      abel
  have hαx : ∀ X, α (sqX X) = α X + α Xᵀ := fun X => map_add α X Xᵀ
  have hxe : ∀ X, sqX (e X) = α (sqX X) • ω + ellMat J (sqX X) • w := fun X => by
    simp only [he, map_add, map_smul, hxu, hxω, hxw, ← hwdef, smul_zero, add_zero]
  have hαe : ∀ X, α (e X) = α X := fun X => by
    simp only [he, map_add, map_smul, hαu, hαv, hαω, hαw, smul_eq_mul, mul_zero, mul_one,
      zero_add, add_zero]
  have hμ₁e : ∀ X, μ₁ (e X) = μ₁ X := fun X => by
    simp only [he, hμ₁, Matrix.transpose_add, Matrix.transpose_smul, map_add, map_smul, hℓut,
      hℓvt, hωs, hℓω, hws, hℓw, smul_eq_mul, mul_zero, mul_one, zero_add]
  have hem : e ∈ spComm J := by
    rw [spComm, mem_spComm_iff]
    refine ⟨fun X => ?_, fun X => ?_⟩
    · rw [he, he, sqX_transpose, Matrix.transpose_transpose]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, hut, hvt, hωs, hws, smul_add]
      rw [hαx X, ell_sqX J X, ← char2_smul_left (α X) (α Xᵀ) ω,
        ← char2_smul_right (ellMat J X) (ellMat J Xᵀ) w]
      abel
    · have h1 : e (yOp J X) = ellMat J (sqX X) • ω := by
        rw [yOp_apply, ← hωdef, map_smul, he, hxω, map_zero, map_zero, zero_smul, zero_smul,
          zero_add, zero_add, hαω, one_smul, hωs, hℓω, zero_smul, add_zero]
      have h2 : yOp J (e X) = ellMat J (sqX X) • ω := by
        rw [yOp_apply, ← hωdef, hxe, map_add, map_smul, map_smul, hℓω, hℓw, smul_zero, zero_add,
          smul_eq_mul, mul_one]
      rw [h1, h2]
  have hee : e * e = e := by
    ext X : 1
    change e (e X) = e X
    have h1 : α (sqX (e X)) = α (sqX X) := by rw [hxe]; simp [hαω, hαw]
    have h2 : ellMat J (sqX (e X)) = ellMat J (sqX X) := by rw [hxe]; simp [hℓω, hℓw]
    have h3 : ellMat J (e X)ᵀ = ellMat J Xᵀ := by rw [← hμ₁, hμ₁e, hμ₁]
    rw [he (e X), h1, h2, hαe, h3, ← he]
  -- the functional `μ` on `T ⊕ T`
  let μ : (Tm × Tm) →ₗ[K] K := μ₁.comp (LinearMap.fst K Tm Tm) + α.comp (LinearMap.snd K Tm Tm)
  have hμ : ∀ Y : Tm × Tm, μ Y = ellMat J Y.1ᵀ + α Y.2 := fun Y => rfl
  have hP : ∀ z : Tm × Tm, z ∈ I0Den J ↔ ∃ x ∈ (altSub : Submodule K Tm),
      (x, ellMat J x • ω) = z := fun z => by
    simp only [I0Den, Submodule.mem_map, LinearMap.prod_apply]
    exact Iff.rfl
  have hPinv : ∀ g, ∀ z ∈ I0Den J, prodRep ρ ρ g z ∈ I0Den J := by
    intro g z hz
    obtain ⟨x, hx, rfl⟩ := (hP z).1 hz
    refine (hP _).2 ⟨ρ g x, alt_inv_sp (hgA g) x hx, ?_⟩
    change (ρ g x, ellMat J (ρ g x) • ω) = (ρ g x, ρ g (ellMat J x • ω))
    rw [map_smul, ell_comm (hgA g) hx]
  have hdual : ∀ t, t ∉ (K ∙ ω) → ∃ φ' : Module.Dual K Tm, φ' ω = 0 ∧ φ' t = 1 := by
    intro t ht
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
    refine ⟨(f t)⁻¹ • f, ?_, inv_mul_cancel₀ hf⟩
    have : f ω ∈ (K ∙ ω).map f := ⟨ω, Submodule.mem_span_singleton_self _, rfl⟩
    rw [hmap, Submodule.mem_bot] at this
    simp [this]
  have hxu' : ellMat J (sqX u) = 0 := by rw [hxu, hℓω]
  have hsymA : ∀ t ∈ (altSub : Submodule K Tm), tᵀ = t := by
    rintro _ ⟨Y, rfl⟩; exact sqX_symm Y
  refine ⟨?_, ?_⟩
  · refine isAInjectiveK_of_functional ρ (prodRep ρ ρ) ⊤ (I0Den J) (fun _ _ _ => trivial) hPinv
      (diagEnd Tm) (fun _ => rfl) e (hρ ▸ hem) hee μ ?_ ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (hP z).1 hz
      rw [hμ, hsymA x hx, map_smul, hαω, smul_eq_mul, mul_one, CharTwo.add_self_eq_zero]
    · rintro ⟨t₁, t₂⟩ - ht
      have ht' : ∀ b ∈ spComm J, ellMat J (b t₁)ᵀ + α (b t₂) = 0 := fun b hb => by
        have := ht b (hρ ▸ hb)
        change μ ((e * b) t₁, (e * b) t₂) = 0 at this
        rwa [hμ, mul_apply_eq_comp, mul_apply_eq_comp, ← hμ₁, hμ₁e, hμ₁, hαe] at this
      have hA : ∀ t, (∀ ψ : Module.Dual K Tm, (∀ X ∈ (altSub : Submodule K Tm), ψ X = 0) →
          ψ t = 0) → t ∈ (altSub : Submodule K Tm) := fun t h => by
        by_contra htA
        obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
        exact one_ne_zero (hψ.symm.trans (h ψ hψA))
      have ht₁ : t₁ ∈ (altSub : Submodule K Tm) := hA t₁ fun ψ hψA => by
        have := ht' _ (sOp_mem_sp hJ hψA hws)
        rwa [sOp_apply, sOp_apply, Matrix.transpose_smul, map_smul, map_smul, hws, hℓw, hαw,
          smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at this
      have ht₂ : t₂ ∈ (altSub : Submodule K Tm) := hA t₂ fun ψ hψA => by
        have := ht' _ (sOp_mem_sp hJ hψA hωs)
        rwa [sOp_apply, sOp_apply, Matrix.transpose_smul, map_smul, map_smul, hωs, hℓω, hαω,
          smul_eq_mul, smul_eq_mul, mul_one, mul_zero, zero_add] at this
      have ht₂ω : t₂ ∈ (K ∙ ω) := by
        by_contra hω
        obtain ⟨φ', hφ'ω, hφ't⟩ := hdual t₂ hω
        have := ht' _ (aOp_mem_sp hJ hφ'ω hxu')
        rw [aOp_apply, aOp_apply, hsymA t₁ ht₁, hsymA t₂ ht₂, ← smul_add, ← smul_add,
          show u + uᵀ = ω from hxu, Matrix.transpose_smul, map_smul, map_smul, hωs, hℓω, hαω,
          hφ't, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add] at this
        exact one_ne_zero this
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 ht₂ω
      have h1 := ht' 1 (one_mem_sp J)
      rw [one_apply_eq_self, one_apply_eq_self, hsymA t₁ ht₁, map_smul, hαω, smul_eq_mul,
        mul_one] at h1
      have hk : k = ellMat J t₁ := by
        rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]; exact h1
      exact (hP _).2 ⟨t₁, ht₁, by rw [hk]⟩
    · intro χ hχ
      let lam₁ : Module.Dual K (Module.Dual K Tm) := χ.comp (opEL u ω)
      let lam₂ : Module.Dual K (Module.Dual K Tm) := χ.comp (opEL v w)
      refine ⟨((Module.evalEquiv K _).symm lam₂, (Module.evalEquiv K _).symm lam₁), trivial,
        fun b hb => ?_⟩
      have hb' : b ∈ spComm J := hρ ▸ hb
      have hbx : ∀ X, b (sqX X) = sqX (b X) := fun X =>
        LinearMap.congr_fun (hb' sqX (Or.inl rfl)) X
      have heq : e * b = opEL u ω (α.comp b) + opEL v w (μ₁.comp b) := by
        ext X : 1
        change e (b X) = _
        simp only [hedef, LinearMap.add_apply, opEL_apply, LinearMap.comp_apply, hbx]
      change μ ((e * b) _, (e * b) _) = χ b
      rw [hμ, mul_apply_eq_comp, mul_apply_eq_comp, ← hμ₁, hμ₁e, hαe, ← hχ b hb, heq, map_add]
      show (μ₁.comp b) ((Module.evalEquiv K _).symm lam₂) +
          (α.comp b) ((Module.evalEquiv K _).symm lam₁) = lam₁ (α.comp b) + lam₂ (μ₁.comp b)
      rw [Module.apply_evalEquiv_symm_apply, Module.apply_evalEquiv_symm_apply, add_comm]
  · -- the socle: every invariant `X > P` contains `(0, ω)`
    have hinv2 : ∀ X : Submodule K (Tm × Tm), (∀ g, ∀ z ∈ X, prodRep ρ ρ g z ∈ X) →
        ∀ b ∈ spComm J, ∀ z ∈ X, diagEnd Tm b z ∈ X := fun X hX b hb =>
      act_mem ρ (prodRep ρ ρ) (diagEnd Tm) (fun _ => rfl) X hX (hρ ▸ hb)
    have hsoc : ∀ X : Submodule K (Tm × Tm), (∀ g, ∀ z ∈ X, prodRep ρ ρ g z ∈ X) →
        I0Den J < X → ((0 : Tm), ω) ∈ X := by
      intro X hX hlt
      obtain ⟨⟨t₁, t₂⟩, htX, htP⟩ := IsConcreteLE.exists_of_lt hlt
      have hPX : ∀ x ∈ (altSub : Submodule K Tm), (x, ellMat J x • ω) ∈ X :=
        fun x hx => hlt.le ((hP _).2 ⟨x, hx, rfl⟩)
      by_cases h₂ : t₂ ∈ (altSub : Submodule K Tm)
      · by_cases h₁ : t₁ ∈ (altSub : Submodule K Tm)
        · -- `(0, d)` with `d = t₂ - ℓ(t₁) ω ∈ A \ 0`
          set d := t₂ - ellMat J t₁ • ω
          have hdX : ((0 : Tm), d) ∈ X := by
            have := X.sub_mem htX (hPX t₁ h₁)
            simpa [d] using this
          have hdA : d ∈ (altSub : Submodule K Tm) :=
            Submodule.sub_mem _ h₂ (Submodule.smul_mem _ _ hωA)
          by_cases hdω : d ∈ (K ∙ ω)
          · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hdω
            have hk0 : k ≠ 0 := by
              rintro rfl
              apply htP
              refine (hP _).2 ⟨t₁, h₁, ?_⟩
              rw [zero_smul] at hk
              simp only [Prod.mk.injEq, true_and]
              rw [eq_comm, ← sub_eq_zero]; exact hk.symm
            have := X.smul_mem k⁻¹ hdX
            rwa [Prod.smul_mk, smul_zero, ← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul] at this
          · obtain ⟨φ', hφ'ω, hφ'd⟩ := hdual d hdω
            have := hinv2 X hX _ (aOp_mem_sp hJ hφ'ω hxu') _ hdX
            change (aOp φ' u 0, aOp φ' u d) ∈ X at this
            rwa [map_zero, aOp_apply, hsymA d hdA, hφ'd, one_smul, one_smul,
              show u + uᵀ = ω from hxu] at this
        · obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt h₁
          have h1 := hinv2 X hX _ (sOp_mem_sp hJ hψA hws) _ htX
          change (sOp ψ w t₁, sOp ψ w t₂) ∈ X at h1
          rw [sOp_apply, sOp_apply, hψ, one_smul, hψA t₂ h₂, zero_smul] at h1
          have h2 := X.sub_mem h1 (hPX w ⟨v, hwdef.symm⟩)
          rw [hℓw, one_smul, Prod.mk_sub_mk, sub_self, zero_sub] at h2
          have h3 := X.neg_mem h2
          rwa [Prod.neg_mk, neg_zero, neg_neg] at h3
      · obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt h₂
        have h1 := hinv2 X hX _ (sOp_mem_sp hJ hψA hωs) _ htX
        change (sOp ψ ω t₁, sOp ψ ω t₂) ∈ X at h1
        rw [sOp_apply, sOp_apply, hψ, one_smul] at h1
        have h2 := X.sub_mem h1 (X.smul_mem (ψ t₁) (hPX ω hωA))
        rwa [hℓω, zero_smul, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_self, sub_zero] at h2
    have hω0 : ω ≠ 0 := fun h => by rw [h, map_zero] at hαω; exact zero_ne_one hαω
    have h0ω : ((0 : Tm), ω) ∉ I0Den J := fun h => by
      obtain ⟨x, -, hx⟩ := (hP _).1 h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, hx2⟩ := hx
      rw [map_zero, zero_smul] at hx2
      exact hω0 hx2.symm
    refine ⟨lt_of_le_of_ne le_top fun h => h0ω (h ▸ trivial), ?_⟩
    intro N₁ N₂ hP₁ hP₂ h₁ h₂ hinf _
    by_contra hne
    push Not at hne
    have : ((0 : Tm), ω) ∈ N₁ ⊓ N₂ := Submodule.mem_inf.2
      ⟨hsoc N₁ h₁ (lt_of_le_of_ne hP₁ (Ne.symm hne.1)),
        hsoc N₂ h₂ (lt_of_le_of_ne hP₂ (Ne.symm hne.2))⟩
    rw [hinf] at this
    exact h0ω this

end Even

end GroupIso.Classical.P6bC2Sq
