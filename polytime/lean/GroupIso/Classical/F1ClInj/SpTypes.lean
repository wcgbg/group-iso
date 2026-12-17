import GroupIso.Classical.CharTwo.Squares
import GroupIso.Classical.CharTwo.QuadCoords
import GroupIso.Classical.F1ClInj.Types

/-!
# The indecomposable injective types of `End_C(T)` (symplectic tensor square)

The completeness clause of `family:sp-injectives` ("`End_C(T)` … has three
indecomposable injective types"), in the representation framework of `CharTwo/Common.lean`.

* `GroupIso.F1ClInj.sp_simple_maps`: every simple module over the enveloping algebra `End_C(T)`
  maps nontrivially to one of the three models `I_H = T/Kω`, `I_W = T/A`, `I_0`. A simple module
  is a quotient of a subquotient of `T` (`subqData_of_simple`), hence of one of the factors of the
  invariant chain `0 ≤ Kω ≤ Kω + ker ℓ ≤ A ≤ Γ ≤ T` (with `T/Γ ≅ A` through `x`). The factors are
  simple: `Kω` and `A/(Kω + ker ℓ)` have dimension at most one, `(Kω + ker ℓ)/Kω` is simple by the
  socle computation of `I_H` (`sp_H_socle`), and `Γ/A` by that of `I_W` (`sp_W_socle`). They embed
  in `I_0` (the scalar factors), `I_H` and `I_W`.
* `GroupIso.Classical.family_sp_injectives_types`: the three models are, up to isomorphism, all the
  finite-dimensional indecomposable injective modules over the enveloping algebra of `Sp(V)`
  (`m ≥ 5`), and they are pairwise non-isomorphic (by dimension).
-/

namespace GroupIso.F1ClInj

open GroupIso.Classical GroupIso.Classical.P6bC2Sq Matrix

/-- A subspace of a line is `0` or the line. -/
theorem le_span_singleton_cases {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (v : W)
    (Y : Submodule K W) (hY : Y ≤ K ∙ v) : Y = ⊥ ∨ Y = K ∙ v := by
  by_cases h0 : Y = ⊥
  · exact Or.inl h0
  · right
    refine le_antisymm hY ?_
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hY hy)
    have hc : c ≠ 0 := fun h => hy0 (by rw [h, zero_smul])
    rw [Submodule.span_singleton_le_iff_mem]
    have := Y.smul_mem c⁻¹ hy
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- `N/P ≅ N'/P'` forces `dim N + dim P' = dim N' + dim P`. -/
theorem finrank_of_subquotIso' {K G W W' : Type*} [Field K] [Group G] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    {ρ : Representation K G W} {ρ' : Representation K G W'} {N P : Submodule K W}
    {N' P' : Submodule K W'} (hPN : P ≤ N) (hP'N' : P' ≤ N') (h : SubquotIso ρ N P ρ' N' P') :
    Module.finrank K N + Module.finrank K P' = Module.finrank K N' + Module.finrank K P := by
  obtain ⟨f, hfN, hfP, hfsurj, -⟩ := h
  let Φ : (N × P') →ₗ[K] W' := (f ∘ₗ N.subtype).coprod P'.subtype
  have hΦ : ∀ x : N × P', Φ x = f x.1 + x.2 := fun _ => rfl
  have hrange : LinearMap.range Φ = N' := by
    apply le_antisymm
    · rintro _ ⟨⟨x, p⟩, rfl⟩
      rw [hΦ]
      exact N'.add_mem (hfN x x.2) (hP'N' p.2)
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hfsurj y hy
      refine ⟨(⟨x, hx⟩, ⟨-(f x - y), P'.neg_mem hxy⟩), ?_⟩
      rw [hΦ]
      show f x + -(f x - y) = y
      abel
  let κ : P →ₗ[K] (N × P') :=
    { toFun := fun x => (⟨x, hPN x.2⟩, ⟨-f x, P'.neg_mem ((hfP x (hPN x.2)).2 x.2)⟩)
      map_add' := fun x y => by
        ext
        · rfl
        · show -f ((x : W) + y) = -f x + -f y
          rw [map_add, neg_add]
      map_smul' := fun c x => by
        ext
        · rfl
        · show -f (c • (x : W)) = c • -f x
          rw [map_smul, smul_neg] }
  have hκinj : Function.Injective κ := fun x y hxy => by
    have := congrArg (fun z : N × P' => (z.1 : W)) hxy
    exact Subtype.ext this
  have hκrange : LinearMap.range κ = LinearMap.ker Φ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, hΦ]
      show f x + -f x = 0
      rw [add_neg_cancel]
    · rintro ⟨x, p⟩ hx
      rw [LinearMap.mem_ker, hΦ] at hx
      have hfx : f x ∈ P' := by
        rw [eq_neg_of_add_eq_zero_left hx]; exact P'.neg_mem p.2
      have hxP : (x : W) ∈ P := (hfP x x.2).1 hfx
      refine ⟨⟨x, hxP⟩, ?_⟩
      ext
      · rfl
      · show -f x = p
        rw [eq_neg_of_add_eq_zero_left hx, neg_neg]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, ← hκrange, LinearMap.finrank_range_of_inj hκinj, Module.finrank_prod] at h1
  omega

section Sp

variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

omit [CharP K 2] in
theorem omega_ne_zero_sp {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m) :
    omegaMat J ≠ 0 := by
  intro h
  have h1 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ.2.2
  rw [show J⁻¹ = omegaMat J from rfl, h, Matrix.zero_mul] at h1
  have h2 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h2

omit [CharP K 2] in
/-- `A ∩ ker ℓ` is invariant under `End_C(T)`. -/
theorem ellKer_inv_sp {J : Tm} (hJ : (ClForm.symplectic J).Valid) (hm : 1 ≤ m)
    {b : Module.End K Tm} (hb : b ∈ spComm J) : ∀ x ∈ ellKer J, b x ∈ ellKer J := by
  rintro x ⟨hxA, hxl⟩
  refine ⟨alt_inv_sp hb x hxA, ?_⟩
  have h := ell_comm hb hxA
  rw [show ellMat J x = 0 from hxl, zero_smul] at h
  exact (smul_eq_zero.1 h).resolve_right (omega_ne_zero_sp hJ hm)

/-- **The socle of `I_H`** (`family:general-linear-symplectic-unitary-tensor-squares`): an `End_C(T)`-submodule of `T` strictly containing
`Kω` contains `A ∩ ker ℓ`. -/
theorem sp_H_socle {J : Tm} (hJ : (ClForm.symplectic J).Valid) (X : Submodule K Tm)
    (hX : ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X) (hlt : (K ∙ omegaMat J) < X) : ellKer J ≤ X := by
  obtain ⟨t, htX, htω⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨φ', hφ'ω, hφ't⟩ : ∃ φ' : Module.Dual K Tm, φ' (omegaMat J) = 0 ∧ φ' t = 1 := by
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem htω inferInstance
    refine ⟨(f t)⁻¹ • f, ?_, inv_mul_cancel₀ hf⟩
    have : f (omegaMat J) ∈ (K ∙ omegaMat J).map f :=
      ⟨_, Submodule.mem_span_singleton_self _, rfl⟩
    rw [hmap, Submodule.mem_bot] at this
    simp [this]
  rintro _ ⟨⟨Y, rfl⟩, hY⟩
  change ellMat J (sqX Y) = 0 at hY
  have hYt : ellMat J (sqX Yᵀ) = 0 := by rw [sqX_transpose]; exact hY
  have h1 := hX _ (aOp_mem_sp hJ hφ'ω hY) t htX
  have h2 := hX _ (aOp_mem_sp hJ hφ'ω hYt) t htX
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

/-- **The socle of `I_W`** (`family:general-linear-symplectic-unitary-tensor-squares`): an `End_C(T)`-submodule of `T` strictly containing
`A` contains `Γ`. -/
theorem sp_W_socle {J : Tm} (hJ : (ClForm.symplectic J).Valid) (X : Submodule K Tm)
    (hX : ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X) (hlt : altSub < X) : symSub ≤ X := by
  obtain ⟨t, htX, htA⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨ψ, hψA, hψ⟩ := exists_dual_alt htA
  intro S hS
  have hSt : Sᵀ = S := by
    have h : S + Sᵀ = 0 := hS
    calc Sᵀ = S + Sᵀ + S := by rw [add_comm S, add_assoc, add_self_mat, add_zero]
      _ = S := by rw [h, zero_add]
  have := hX _ (sOp_mem_sp hJ hψA hSt) t htX
  rwa [sOp_apply, hψ, one_smul] at this

omit [CharP K 2] in
/-- The first-copy map `s ↦ (ψ s, 0)` into `(T ⊕ 0)/(P₀ ⊕ 0)`. -/
theorem first_copy_map {G U : Type*} [Group G] [AddCommGroup U] [Module K U]
    (ρ : Representation K G Tm) (σ : Representation K G U) (S : Submodule K U)
    (P₀ : Submodule K Tm) (ψ : U →ₗ[K] Tm)
    (heq : ∀ g, ∀ s ∈ S, ψ (σ g s) - ρ g (ψ s) ∈ P₀) (hne : ∃ s ∈ S, ψ s ∉ P₀) :
    ∃ f : U →ₗ[K] Tm × Tm, (∀ s ∈ S, f s ∈ Submodule.prod (⊤ : Submodule K Tm) ⊥) ∧
      (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ Submodule.prod P₀ ⊥) ∧
      ∃ s ∈ S, f s ∉ Submodule.prod P₀ ⊥ := by
  refine ⟨LinearMap.prod ψ 0, fun s _ => ⟨trivial, (Submodule.mem_bot K).2 rfl⟩,
    fun g s hs => ⟨heq g s hs, (Submodule.mem_bot K).2 (by simp [prodRep])⟩, ?_⟩
  obtain ⟨s, hs, hψs⟩ := hne
  exact ⟨s, hs, fun h => hψs h.1⟩

omit [CharP K 2] in
theorem mem_I0Den_iff {J : Tm} (x y : Tm) :
    (x, y) ∈ I0Den J ↔ x ∈ (altSub : Submodule K Tm) ∧ y = ellMat J x • omegaMat J := by
  constructor
  · rintro ⟨a, ha, he⟩
    have h1 : a = x := congrArg Prod.fst he
    have h2 : ellMat J a • omegaMat J = y := congrArg Prod.snd he
    subst h1
    exact ⟨ha, h2.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- **Every simple module over `End_C(T)` maps nontrivially to `I_H`, `I_W` or `I_0`**
(`family:general-linear-symplectic-unitary-tensor-squares`). -/
theorem sp_simple_maps {G : Type*} [Group G] (hm : 2 ≤ m) {J : Tm}
    (hJ : (ClForm.symplectic J).Valid) (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J)
    (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U] (σ : Representation K G U)
    (hσ : ∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (S : Submodule K U) (hS : IsSimpleInv σ S) :
    ∃ NP ∈ spInjModels J, ∃ f : U →ₗ[K] Tm × Tm, (∀ s ∈ S, f s ∈ NP.1) ∧
      (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ NP.2) ∧ ∃ s ∈ S, f s ∉ NP.2 := by
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  have invOf : ∀ X : Submodule K Tm, (∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X) → IsInv ρ X :=
    fun X h g => h _ (hgA g)
  have spOf : ∀ X : Submodule K Tm, IsInv ρ X → ∀ b ∈ spComm J, ∀ x ∈ X, b x ∈ X :=
    fun X hX b hb => mem_of_envAlg ρ X hX (hρ ▸ hb)
  set ω := omegaMat J with hωdef
  have hω0 : ω ≠ 0 := omega_ne_zero_sp hJ (by omega)
  have hωA : ω ∈ (altSub : Submodule K Tm) := omega_mem_alt hJ
  have hℓω : ellMat J ω = (m : K) := ell_omega hJ
  have hωinv : IsInv ρ (K ∙ ω) := invOf _ fun b hb x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ (omega_inv hJ (by omega) hb)
  have hAinv : IsInv ρ (altSub : Submodule K Tm) := invOf _ fun b hb => alt_inv_sp hb
  have hEinv : IsInv ρ (ellKer J) := invOf _ fun b hb => ellKer_inv_sp hJ (by omega) hb
  have hcomm : ∀ g (X : Tm), sqX (ρ g X) = ρ g (sqX X) := fun g X =>
    (LinearMap.congr_fun (hgA g sqX (Or.inl rfl)) X).symm
  have hGinv : IsInv ρ (symSub : Submodule K Tm) := fun g X hX => by
    show sqX (ρ g X) = 0
    rw [hcomm, show sqX X = 0 from hX, map_zero]
  have hbot : IsInv ρ (⊥ : Submodule K Tm) := fun g x hx => by
    rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  have htop : IsInv ρ (⊤ : Submodule K Tm) := fun _ _ _ => trivial
  set P1 := (K ∙ ω) ⊔ ellKer J with hP1
  have hP1inv : IsInv ρ P1 := isInv_sup hωinv hEinv
  have hEA : ellKer J ≤ altSub := inf_le_left
  have hP1A : P1 ≤ altSub := sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hωA) hEA
  have hAG : (altSub : Submodule K Tm) ≤ symSub := altSub_le_symSub
  -- the three models in the list
  have hHmem : ((Submodule.prod (⊤ : Submodule K Tm) ⊥), Submodule.prod (K ∙ ω) ⊥) ∈
      spInjModels J := by
    have : (sqNum .TmodOmega m : Submodule K (Tm × Tm)) = Submodule.prod ⊤ ⊥ := by simp [sqNum]
    rw [← this]; exact List.mem_cons_self
  have hWmem : ((Submodule.prod (⊤ : Submodule K Tm) ⊥), Submodule.prod altSub ⊥) ∈
      spInjModels J := by
    have : (sqNum .TmodA m : Submodule K (Tm × Tm)) = Submodule.prod ⊤ ⊥ := by simp [sqNum]
    rw [← this]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hI0mem : (sqNum .I0 m, sqDen .I0 m J) ∈ spInjModels J :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- the scalar factor `Kω`
  have caseω : SubqData σ S ρ (K ∙ ω) ⊥ → ∃ NP ∈ spInjModels J, ∃ f : U →ₗ[K] Tm × Tm,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, hψN, hψeq, s₀, hs₀, hψ₀⟩ := SubqData.base hS hbot bot_le
      (fun Y _ _ hY => le_span_singleton_cases ω Y hY) hd
    have hψeq0 : ∀ g, ∀ s ∈ S, ψ (σ g s) = ρ g (ψ s) := fun g s hs => by
      have := hψeq g s hs; rwa [Submodule.mem_bot, sub_eq_zero] at this
    by_cases he : Even m
    · refine ⟨_, hI0mem, LinearMap.prod 0 ψ, fun s _ => by simp [sqNum, he], fun g s hs => ?_,
        s₀, hs₀, fun h => hψ₀ ?_⟩
      · have : (LinearMap.prod 0 ψ) (σ g s) - prodRep ρ ρ g ((LinearMap.prod 0 ψ) s) = 0 := by
          simp [prodRep, hψeq0 g s hs]
        rw [this]; exact Submodule.zero_mem _
      · simp only [sqDen, he, ↓reduceIte] at h
        rw [LinearMap.prod_apply, mem_I0Den_iff] at h
        have h2 : ψ s₀ = 0 := by simpa using h.2
        rw [h2]; exact Submodule.zero_mem _
    · refine ⟨_, hI0mem, ?_⟩
      simp only [sqNum, sqDen, he, and_false, ↓reduceIte]
      refine first_copy_map ρ σ S (ellKer J) ψ (fun g s hs => by
        rw [hψeq0 g s hs, sub_self]; exact Submodule.zero_mem _) ⟨s₀, hs₀, fun h => hψ₀ ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hψN s₀ hs₀)
      have hℓ : ellMat J (ψ s₀) = 0 := h.2
      rw [← hc, map_smul, hℓω, natCast_odd (Nat.not_even_iff_odd.1 he |> fun h => by
        simpa using h), smul_eq_mul, mul_one] at hℓ
      rw [← hc, hℓ, zero_smul]
      exact Submodule.zero_mem _
  -- `ℓ` on `Kω + ker ℓ` is `m ℓ`-multiple of the `ω`-coordinate
  have hℓP1 : ∀ d ∈ P1, ∃ c : K, ellMat J d = c * (m : K) := by
    intro d hd
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hd
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨c, ?_⟩
    rw [map_add, map_smul, hℓω, show ellMat J z = 0 from hz.2, add_zero, smul_eq_mul]
  -- the factor `A / (Kω + ker ℓ)`
  have hsimpA2 : ∀ Y : Submodule K Tm, IsInv ρ Y → P1 ≤ Y → Y ≤ altSub → Y = P1 ∨ Y = altSub := by
    intro Y _ hPY hYA
    by_cases hex : ∃ y ∈ Y, ellMat J y ≠ 0
    · right
      obtain ⟨y, hyY, hy0⟩ := hex
      refine le_antisymm hYA fun a ha => ?_
      have hdiff : a - (ellMat J a / ellMat J y) • y ∈ ellKer J := by
        refine Submodule.mem_inf.2 ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ (hYA hyY)), ?_⟩
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy0, sub_self]
      have := Y.add_mem (hPY (Submodule.mem_sup_right hdiff)) (Y.smul_mem (ellMat J a / ellMat J y) hyY)
      simpa using this
    · left
      push Not at hex
      exact le_antisymm (fun y hy => Submodule.mem_sup_right
        (Submodule.mem_inf.2 ⟨hYA hy, LinearMap.mem_ker.2 (hex y hy)⟩)) hPY
  have caseA2 : SubqData σ S ρ altSub P1 → ∃ NP ∈ spInjModels J, ∃ f : U →ₗ[K] Tm × Tm,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, hψN, hψeq, s₀, hs₀, hψ₀⟩ := SubqData.base hS hP1inv hP1A hsimpA2 hd
    by_cases he : Even m
    · have hm0 : (m : K) = 0 := natCast_even he
      refine ⟨_, hI0mem, LinearMap.prod ψ 0, fun s _ => by simp [sqNum, he], fun g s hs => ?_,
        s₀, hs₀, fun h => hψ₀ ?_⟩
      · simp only [sqDen, he, ↓reduceIte]
        have hd := hψeq g s hs
        obtain ⟨c, hc⟩ := hℓP1 _ hd
        have : (LinearMap.prod ψ 0) (σ g s) - prodRep ρ ρ g ((LinearMap.prod ψ 0) s) =
            (ψ (σ g s) - ρ g (ψ s), 0) := by simp [prodRep]
        rw [this, mem_I0Den_iff]
        exact ⟨hP1A hd, by rw [hc, hm0, mul_zero, zero_smul]⟩
      · simp only [sqDen, he, ↓reduceIte] at h
        rw [LinearMap.prod_apply, mem_I0Den_iff] at h
        obtain ⟨hA, h0⟩ := h
        have h0' : ellMat J (ψ s₀) • ω = 0 := by simpa using h0.symm
        exact Submodule.mem_sup_right
          (Submodule.mem_inf.2 ⟨hA, LinearMap.mem_ker.2 ((smul_eq_zero.1 h0').resolve_right hω0)⟩)
    · exfalso
      have hm1 : (m : K) = 1 := natCast_odd (by simpa using Nat.not_even_iff_odd.1 he)
      apply hψ₀
      have ha := hψN s₀ hs₀
      have hdiff : ψ s₀ - ellMat J (ψ s₀) • ω ∈ ellKer J := by
        refine Submodule.mem_inf.2 ⟨Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hωA), ?_⟩
        rw [LinearMap.mem_ker, map_sub, map_smul, hℓω, hm1, smul_eq_mul, mul_one, sub_self]
      have := P1.add_mem (Submodule.mem_sup_right hdiff)
        (Submodule.mem_sup_left (Submodule.smul_mem _ (ellMat J (ψ s₀))
          (Submodule.mem_span_singleton_self ω)) : ellMat J (ψ s₀) • ω ∈ P1)
      simpa using this
  -- the factor `(Kω + ker ℓ)/Kω`
  have caseH : SubqData σ S ρ P1 (K ∙ ω) → ∃ NP ∈ spInjModels J, ∃ f : U →ₗ[K] Tm × Tm,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    obtain ⟨ψ, -, hψeq, hψ₀⟩ := SubqData.base hS hωinv le_sup_left (fun Y hY hωY hYP => by
      rcases eq_or_lt_of_le hωY with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hYP (sup_le hωY (sp_H_socle hJ Y (spOf Y hY) h)))) hd
    exact ⟨_, hHmem, first_copy_map ρ σ S (K ∙ ω) ψ hψeq hψ₀⟩
  -- the chain of `A`
  have caseA : SubqData σ S ρ altSub ⊥ → ∃ NP ∈ spInjModels J, ∃ f : U →ₗ[K] Tm × Tm,
      (∀ s ∈ S, f s ∈ NP.1) ∧ (∀ g, ∀ s ∈ S, f (σ g s) - prodRep ρ ρ g (f s) ∈ NP.2) ∧
        ∃ s ∈ S, f s ∉ NP.2 := by
    intro hd
    let Y : ℕ → Submodule K Tm := fun k =>
      if k = 0 then ⊥ else if k = 1 then K ∙ ω else if k = 2 then P1 else altSub
    have hYinv : ∀ k, IsInv ρ (Y k) := by
      intro k; simp only [Y]; split_ifs
      exacts [hbot, hωinv, hP1inv, hAinv]
    obtain ⟨k, hk, hdk⟩ := SubqData.chain hS Y hYinv 3 (by simpa [Y] using hd)
    interval_cases k
    · exact caseω (by simpa [Y] using hdk)
    · exact caseH (by simpa [Y] using hdk)
    · exact caseA2 (by simpa [Y] using hdk)
  -- the chain of `T`
  have hd := subqData_of_simple ρ σ hσ hS
  let Y : ℕ → Submodule K Tm := fun k =>
    if k = 0 then ⊥ else if k = 1 then altSub else if k = 2 then symSub else ⊤
  have hYinv : ∀ k, IsInv ρ (Y k) := by
    intro k; simp only [Y]; split_ifs
    exacts [hbot, hAinv, hGinv, htop]
  obtain ⟨k, hk, hdk⟩ := SubqData.chain hS Y hYinv 3 (by simpa [Y] using hd)
  interval_cases k
  · exact caseA (by simpa [Y] using hdk)
  · obtain ⟨ψ, -, hψeq, hψ₀⟩ := SubqData.base hS hAinv hAG (fun Y hY hAY hYG => by
      rcases eq_or_lt_of_le hAY with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hYG (sp_W_socle hJ Y (spOf Y hY) h))) (by simpa [Y] using hdk)
    exact ⟨_, hWmem, first_copy_map ρ σ S altSub ψ hψeq hψ₀⟩
  · exact caseA (SubqData.transfer (ρ₂ := ρ) sqX (fun g x _ => hcomm g x)
      (fun x _ => LinearMap.mem_range_self sqX x)
      (fun x _ hx => (Submodule.mem_bot K).1 hx) (by simpa [Y] using hdk))

/-- The numerators and denominators of the three models are invariant. -/
theorem spInjModels_inv {G : Type*} [Group G] (hm : 1 ≤ m) {J : Tm}
    (hJ : (ClForm.symplectic J).Valid) (ρ : Representation K G Tm) (hρ : envAlg ρ = spComm J) :
    ∀ NP ∈ spInjModels J, IsInv (prodRep ρ ρ) NP.1 ∧ IsInv (prodRep ρ ρ) NP.2 := by
  have hgA : ∀ g, ρ g ∈ spComm J := fun g => hρ ▸ Submodule.subset_span ⟨g, rfl⟩
  have hprod : ∀ P₀ : Submodule K Tm, IsInv ρ P₀ → IsInv (prodRep ρ ρ) (Submodule.prod P₀ ⊥) := by
    rintro P₀ hP₀ g ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨hP₀ g x hx, ?_⟩
    have hy' : y = 0 := (Submodule.mem_bot K).1 hy
    show ρ g y ∈ (⊥ : Submodule K Tm)
    rw [hy', map_zero]; exact Submodule.zero_mem _
  have htop : IsInv ρ (⊤ : Submodule K Tm) := fun _ _ _ => trivial
  have hωinv : IsInv ρ (K ∙ omegaMat J) := fun g x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ (omega_inv hJ hm (hgA g))
  intro NP hNP
  simp only [spInjModels, List.mem_cons, List.not_mem_nil, or_false] at hNP
  rcases hNP with rfl | rfl | rfl
  · simp only [sqNum, sqDen]
    exact ⟨hprod ⊤ htop, hprod _ hωinv⟩
  · simp only [sqNum, sqDen]
    exact ⟨hprod ⊤ htop, hprod _ fun g => alt_inv_sp (hgA g)⟩
  · by_cases he : Even m
    · simp only [sqNum, sqDen, he, and_self, ↓reduceIte]
      refine ⟨fun _ _ _ => trivial, ?_⟩
      rintro g ⟨x, y⟩ hxy
      rw [mem_I0Den_iff] at hxy
      obtain ⟨hx, rfl⟩ := hxy
      show (ρ g x, ρ g (ellMat J x • omegaMat J)) ∈ I0Den J
      rw [mem_I0Den_iff, map_smul]
      exact ⟨alt_inv_sp (hgA g) x hx, (ell_comm (hgA g) hx).symm⟩
    · simp only [sqNum, sqDen, he, and_false, ↓reduceIte]
      exact ⟨hprod ⊤ htop, hprod _ fun g => ellKer_inv_sp hJ hm (hgA g)⟩

omit [CharP K 2] in
/-- The diagonal action on `T ⊕ T` satisfies the linear relations of the action on `T`. -/
theorem prodRep_rel {G : Type*} [Group G] (ρ : Representation K G Tm) :
    ∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • prodRep ρ ρ g) = 0 := by
  intro c hc
  have key : (c.sum fun g k => k • prodRep ρ ρ g) = diagEnd Tm (c.sum fun g k => k • ρ g) := by
    simp only [Finsupp.sum, map_sum, map_smul]
    rfl
  rw [key, hc, map_zero]

end Sp

end GroupIso.F1ClInj

namespace GroupIso.Classical

open GroupIso.F1ClInj

section SpTypes

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "Tm" => Matrix (Fin (2 * m)) (Fin (2 * m)) K

omit [Fintype K] in
theorem finrank_altSub_sp :
    2 * Module.finrank K (altSub : Submodule K Tm) + 2 * m = (2 * m) * (2 * m) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (sqX : Module.End K Tm)
  have h2 := finrank_symSub (K := K) (n := 2 * m)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
  change Module.finrank K (altSub : Submodule K Tm) +
    Module.finrank K (symSub : Submodule K Tm) = _ at h1
  omega

/-- **The indecomposable injective types of `End_C(T)`** (`family:sp-injectives`): whenever a group
acts on `T = Mat(2m, K)` (`m ≥ 5`) with enveloping algebra `End_C(T)`, every finite-dimensional
module over the enveloping algebra that is injective and indecomposable is isomorphic to one of the
three models `I_H = T/Kω`, `I_W = T/A`, `I_0` of `spInjModels`; and two of the models are
isomorphic only if they are equal. -/
theorem sp_injective_types {G : Type*} [Group G] (hm : 5 ≤ m) (J : Tm)
    (hJ : (ClForm.symplectic J).Valid) (ρ : Representation K G Tm)
    (hρ : envAlg ρ = commutant ({sqX, yOp J} : Set (Module.End K Tm))) :
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K G U),
      (∀ c : G →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        ∃ NP ∈ spInjModels J, SubquotIso σ ⊤ ⊥ (prodRep ρ ρ) NP.1 NP.2) ∧
    (∀ NP ∈ spInjModels J, ∀ NP' ∈ spInjModels J,
      SubquotIso (prodRep ρ ρ) NP.1 NP.2 (prodRep ρ ρ) NP'.1 NP'.2 → NP = NP') := by
  have hmodels := sp_injective_models m hm J hJ ρ hρ
  have hinv := spInjModels_inv (by omega) hJ ρ hρ
  refine ⟨fun U _ _ _ σ hσ hinj hind => ?_, ?_⟩
  · exact types_of_simple_maps ρ (prodRep ρ ρ) (prodRep_rel ρ) (spInjModels J)
      (fun NP hNP => ⟨(hmodels NP hNP).1, (hmodels NP hNP).2, (hinv NP hNP).1, (hinv NP hNP).2⟩)
      (fun U _ _ _ σ hσ S hS => sp_simple_maps (by omega) hJ ρ hρ U σ hσ S hS) U σ hσ hinj hind
  · -- dimensions
    intro NP hNP NP' hNP' hiso
    have hd := finrank_of_subquotIso' (hmodels NP hNP).2.1.le (hmodels NP' hNP').2.1.le hiso
    set h := Module.finrank K (altSub : Submodule K Tm)
    have hh := finrank_altSub_sp (K := K) (m := m)
    set N2 := (2 * m) * (2 * m)
    have hN2 : Module.finrank K Tm = N2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have dprod : ∀ P₀ : Submodule K Tm, Module.finrank K ↥(Submodule.prod P₀ (⊥ : Submodule K Tm)) =
        Module.finrank K P₀ := fun P₀ => by rw [finrank_subProd, finrank_bot, add_zero]
    have dtop : Module.finrank K ↥(⊤ : Submodule K Tm) = N2 := by rw [finrank_top, hN2]
    have hω0 := omega_ne_zero_sp hJ (by omega : 1 ≤ m)
    have dω : Module.finrank K ↥(K ∙ omegaMat J) = 1 := finrank_span_singleton hω0
    -- `dim (A ∩ ker ℓ) ≥ h - 1`
    have dE1 : h ≤ Module.finrank K (ellKer J) + 1 := by
      let ℓA := (ellMat J).comp (altSub : Submodule K Tm).subtype
      have h1 := LinearMap.finrank_range_add_finrank_ker ℓA
      have h2 : Module.finrank K (LinearMap.range ℓA) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range ℓA)
        rwa [Module.finrank_self] at this
      have h3 : LinearMap.ker ℓA = (ellKer J).comap (altSub : Submodule K Tm).subtype := by
        ext ⟨x, hx⟩
        simp [ℓA, ellKer]
      rw [h3, (Submodule.comapSubtypeEquivOfLe (p := ellKer J) (q := altSub) inf_le_left).finrank_eq] at h1
      omega
    simp only [spInjModels, List.mem_cons, List.not_mem_nil, or_false] at hNP hNP'
    have h10 : 10 ≤ 2 * m := by omega
    have hN2ge : 10 * (2 * m) ≤ N2 := Nat.mul_le_mul_right (2 * m) h10
    have dtop2 : Module.finrank K ↥(⊤ : Submodule K (Tm × Tm)) = N2 + N2 := by
      rw [finrank_top, Module.finrank_prod, hN2]
    have dI0 : Module.finrank K (I0Den J) = h := by
      let L : Tm →ₗ[K] Tm × Tm :=
        LinearMap.prod LinearMap.id ((LinearMap.toSpanSingleton K _ (omegaMat J)).comp (ellMat J))
      have hinj : Function.Injective (L ∘ₗ (altSub : Submodule K Tm).subtype) := fun x y hxy => by
        have := congrArg Prod.fst hxy
        exact Subtype.ext this
      have := LinearMap.finrank_range_of_inj hinj
      rwa [LinearMap.range_comp, Submodule.range_subtype] at this
    have hωA := P6bC2Sq.omega_mem_alt hJ
    have hℓω : ellMat J (omegaMat J) = (m : K) := P6bC2Sq.ell_omega hJ
    have dH1 : Module.finrank K (sqNum .TmodOmega m : Submodule K (Tm × Tm)) = N2 := by
      rw [show (sqNum .TmodOmega m : Submodule K (Tm × Tm)) = Submodule.prod ⊤ ⊥ by simp [sqNum],
        dprod, dtop]
    have dH2 : Module.finrank K (sqDen .TmodOmega m J : Submodule K (Tm × Tm)) = 1 := by
      rw [show (sqDen .TmodOmega m J : Submodule K (Tm × Tm)) = Submodule.prod (K ∙ omegaMat J) ⊥
        from rfl, dprod, dω]
    have dW1 : Module.finrank K (sqNum .TmodA m : Submodule K (Tm × Tm)) = N2 := by
      rw [show (sqNum .TmodA m : Submodule K (Tm × Tm)) = Submodule.prod ⊤ ⊥ by simp [sqNum],
        dprod, dtop]
    have dW2 : Module.finrank K (sqDen .TmodA m J : Submodule K (Tm × Tm)) = h := by
      rw [show (sqDen .TmodA m J : Submodule K (Tm × Tm)) = Submodule.prod altSub ⊥ from rfl, dprod]
    by_cases he : Even m
    · have dI1 : Module.finrank K (sqNum .I0 m : Submodule K (Tm × Tm)) = N2 + N2 := by
        rw [show (sqNum .I0 m : Submodule K (Tm × Tm)) = ⊤ by simp [sqNum, he], dtop2]
      have dI2 : Module.finrank K (sqDen .I0 m J : Submodule K (Tm × Tm)) = h := by
        rw [show (sqDen .I0 m J : Submodule K (Tm × Tm)) = I0Den J by simp [sqDen, he], dI0]
      rcases hNP with rfl | rfl | rfl <;> rcases hNP' with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso
           dsimp only at hd
           simp only [dH1, dH2, dW1, dW2, dI1, dI2] at hd
           omega)
    · have hm1 : (m : K) = 1 := P6bC2Sq.natCast_odd (by simpa using Nat.not_even_iff_odd.1 he)
      have dElt : Module.finrank K (ellKer J) < h := by
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        have : omegaMat J ∈ ellKer J := heq ▸ hωA
        have h0 : ellMat J (omegaMat J) = 0 := this.2
        rw [hℓω, hm1] at h0
        exact one_ne_zero h0
      have dI1 : Module.finrank K (sqNum .I0 m : Submodule K (Tm × Tm)) = N2 := by
        rw [show (sqNum .I0 m : Submodule K (Tm × Tm)) = Submodule.prod ⊤ ⊥ by simp [sqNum, he],
          dprod, dtop]
      have dI2 : Module.finrank K (sqDen .I0 m J : Submodule K (Tm × Tm)) =
          Module.finrank K (ellKer J) := by
        rw [show (sqDen .I0 m J : Submodule K (Tm × Tm)) = Submodule.prod (ellKer J) ⊥ by
          simp [sqDen, he], dprod]
      rcases hNP with rfl | rfl | rfl <;> rcases hNP' with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso
           dsimp only at hd
           simp only [dH1, dH2, dW1, dW2, dI1, dI2] at hd
           omega)

/-- **`family:sp-injectives`, the injective types** (`family:sp-injectives`): for `m ≥ 5`, the
algebra `End_C(T)` (the enveloping algebra of `Sp(V)` on `T = V ⊗ V`, `family:sp-square`) has
exactly three indecomposable injective types: every finite-dimensional indecomposable injective
module over it is isomorphic to `I_H = T/Kω`, `I_W = T/A` or `I_0` (`spInjModels`), and these are
pairwise non-isomorphic. With `family_sp_injectives` (each model is injective and indecomposable)
this is the whole statement of the lemma. -/
theorem family_sp_injectives_types (hm : 5 ≤ m) (J : Tm) (hJ : (ClForm.symplectic J).Valid) :
    let ρ := sqRep (spG J)
    (∀ (U : Type) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K (spG J) U),
      (∀ c : spG J →₀ K, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
      IsAInjectiveK ρ σ ⊤ ⊥ → IsIndecK σ ⊤ ⊥ →
        ∃ NP ∈ spInjModels J, SubquotIso σ ⊤ ⊥ (sqRep2 (spG J)) NP.1 NP.2) ∧
    (∀ NP ∈ spInjModels J, ∀ NP' ∈ spInjModels J,
      SubquotIso (sqRep2 (spG J)) NP.1 NP.2 (sqRep2 (spG J)) NP'.1 NP'.2 → NP = NP') :=
  sp_injective_types hm J hJ (sqRep (spG J)) (sp_square_envAlg m hm J hJ)

end SpTypes

end GroupIso.Classical
