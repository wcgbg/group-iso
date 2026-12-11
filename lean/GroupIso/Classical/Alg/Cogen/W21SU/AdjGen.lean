import GroupIso.Classical.Alg.Cogen.W21SU.SemiInj

/-!
# Generic tools for the adjoint slot

A helper for `W21CogenSU.su_std_models` (`family:adjoint-modules`, `family:binary-adjoint`, and `family:combined-characteristic-two-action`), namespace `GroupIso.W21CogenSU`.

* `isAInjective_comp_of_surj`: injectivity for a group `D` gives injectivity for a group mapping
  onto `D` (a module satisfying the pulled-back relations factors through `D`).
* `rel_of_addEquiv`: the relations of the enveloping algebra are invariant under an equivariant
  additive isomorphism.
* `isSemisimpleModule_subOf`, `isSSRep_of_sup`: a module that is the sum of two invariant
  subgroups, each with invariant relative complements, is semisimple.

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical

variable {G D W WA : Type*} [Group G] [Group D] [AddCommGroup W] [AddCommGroup WA]

/-- **Injectivity for `D` gives injectivity for a group mapping onto `D`.** -/
theorem isAInjective_comp_of_surj (π : G →* D) (hπ : Function.Surjective π)
    (ρA : Representation ℤ D WA) (ρ : Representation ℤ D W) (N P : AddSubgroup W)
    (h : IsAInjective ρA ρ N P) : IsAInjective (ρA.comp π) (ρ.comp π) N P := by
  classical
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  -- a section of `π`
  let s : D → G := fun d => Classical.choose (hπ d)
  have hs : ∀ d, π (s d) = d := fun d => Classical.choose_spec (hπ d)
  -- elements with the same image act alike on `U`
  have hsame : ∀ g g' : G, π g = π g' → σ g = σ g' := by
    intro g g' hgg'
    have hc : ((Finsupp.single g (1 : ℤ) - Finsupp.single g' 1).sum fun h k => k • (ρA.comp π) h)
        = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [hgg']
    have := hrel _ hc
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at this
    simpa [sub_eq_zero] using this
  let σ' : Representation ℤ D U :=
    { toFun := fun d => σ (s d)
      map_one' := by rw [hsame (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun d d' => by
        rw [← map_mul, hsame (s (d * d')) (s d * s d') (by rw [map_mul, hs, hs, hs])] }
  have hσ' : ∀ g, σ' (π g) = σ g := fun g => hsame _ _ (hs (π g))
  have hrel' : ∀ c : D →₀ ℤ, (c.sum fun d k => k • ρA d) = 0 → (c.sum fun d k => k • σ' d) = 0 := by
    intro c hc
    have hc' : (Finsupp.mapDomain s c).sum (fun g k => k • (ρA.comp π) g) = 0 := by
      rw [sum_comp_eq, Finsupp.mapDomain_comp.symm]
      have : π ∘ s = id := funext hs
      rw [this, Finsupp.mapDomain_id]
      exact hc
    have := hrel _ hc'
    rw [Finsupp.sum_mapDomain_index (h := fun g k => k • σ g) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)] at this
    exact this
  obtain ⟨f', h1, h2, h3⟩ := h U σ' hrel' U₀ (fun d u hu => hU₀ (s d) u hu) f hfN
    (fun d u hu => by have := hfeq (s d) u hu; rwa [MonoidHom.comp_apply, hs] at this)
  refine ⟨f', h1, fun g u => ?_, h3⟩
  have := h2 (π g) u
  rwa [hσ'] at this

/-- **The relations are invariant under an equivariant additive isomorphism.** -/
theorem rel_of_addEquiv {W' : Type*} [AddCommGroup W'] (ρ : Representation ℤ G W)
    (ρ' : Representation ℤ G W') (e : W ≃+ W') (he : ∀ g w, e (ρ g w) = ρ' g (e w))
    (c : G →₀ ℤ) (hc : (c.sum fun g k => k • ρ g) = 0) : (c.sum fun g k => k • ρ' g) = 0 := by
  refine LinearMap.ext fun w' => ?_
  have h0 := LinearMap.congr_fun hc (e.symm w')
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h0 ⊢
  have := congrArg e h0
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, he, AddEquiv.apply_symm_apply]

variable (ρ : Representation ℤ G W)

/-- An invariant subgroup with invariant relative complements is a semisimple submodule. -/
theorem isSemisimpleModule_subOf (A : AddSubgroup W) (hA : IsInv ρ A)
    (h : ∀ X : AddSubgroup W, IsInv ρ X → X ≤ A →
      ∃ Y : AddSubgroup W, IsInv ρ Y ∧ Y ≤ A ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = A) :
    IsSemisimpleModule (MonoidAlgebra ℤ G) (subOf ρ A hA) := by
  refine (isSemisimpleModule_iff _ _).2 ⟨fun S' => ?_⟩
  set S := S'.map (subOf ρ A hA).subtype with hSdef
  have hSA : addOf ρ S ≤ A := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hx
    have := y.2
    rw [mem_subOf] at this
    rwa [← LinearEquiv.apply_symm_apply ρ.asModuleEquiv x, ← hy]
  obtain ⟨Y, hY, hYA, h1, h2⟩ := h (addOf ρ S) (isInv_addOf ρ S) hSA
  refine ⟨(subOf ρ Y hY).comap (subOf ρ A hA).subtype, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨hzS, hzY⟩
    have hmem : ρ.asModuleEquiv (z : ρ.asModule) ∈ addOf ρ S ⊓ Y := by
      refine ⟨(mem_addOf ρ).2 ?_, hzY⟩
      rw [LinearEquiv.symm_apply_apply]
      exact ⟨z, hzS, rfl⟩
    rw [h1, AddSubgroup.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
    rw [Submodule.mem_bot]
    exact Subtype.ext hmem
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hz : ρ.asModuleEquiv (z : ρ.asModule) ∈ addOf ρ S ⊔ Y := by
      rw [h2]; exact z.2
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hz
    have hbA : ρ.asModuleEquiv.symm b ∈ subOf ρ A hA := by
      rw [mem_subOf, LinearEquiv.apply_symm_apply]; exact hYA hb
    obtain ⟨a', ha'S, ha'⟩ := (mem_addOf ρ).1 ha
    have ha'' : (a' : ρ.asModule) = ρ.asModuleEquiv.symm a := ha'
    have e : z = a' + ⟨_, hbA⟩ := by
      apply Subtype.ext
      apply ρ.asModuleEquiv.injective
      rw [Submodule.coe_add, map_add, ha'', LinearEquiv.apply_symm_apply]
      change ρ.asModuleEquiv (z : ρ.asModule) = a + ρ.asModuleEquiv (ρ.asModuleEquiv.symm b)
      rw [LinearEquiv.apply_symm_apply, hab]
    rw [e]
    exact Submodule.add_mem_sup ha'S (by
      change ρ.asModuleEquiv (ρ.asModuleEquiv.symm b) ∈ Y
      rw [LinearEquiv.apply_symm_apply]; exact hb)

/-- **A sum of two relatively semisimple invariant subgroups is semisimple.** -/
theorem isSSRep_of_sup (A B : AddSubgroup W) (hA : IsInv ρ A) (hB : IsInv ρ B)
    (hAB : A ⊔ B = ⊤)
    (hsA : ∀ X : AddSubgroup W, IsInv ρ X → X ≤ A →
      ∃ Y : AddSubgroup W, IsInv ρ Y ∧ Y ≤ A ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = A)
    (hsB : ∀ X : AddSubgroup W, IsInv ρ X → X ≤ B →
      ∃ Y : AddSubgroup W, IsInv ρ Y ∧ Y ≤ B ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = B) :
    IsSSRep ρ := by
  have h1 := isSemisimpleModule_subOf ρ A hA hsA
  have h2 := isSemisimpleModule_subOf ρ B hB hsB
  have hsup := IsSemisimpleModule.sup h1 h2
  have htop : subOf ρ A hA ⊔ subOf ρ B hB = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : ρ.asModuleEquiv x ∈ A ⊔ B := by rw [hAB]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 this
    have e : x = ρ.asModuleEquiv.symm a + ρ.asModuleEquiv.symm b := by
      rw [← map_add, hab, LinearEquiv.symm_apply_apply]
    rw [e]
    exact Submodule.add_mem_sup (by rw [mem_subOf, LinearEquiv.apply_symm_apply]; exact ha)
      (by rw [mem_subOf, LinearEquiv.apply_symm_apply]; exact hb)
  have : IsSemisimpleModule (MonoidAlgebra ℤ G) ρ.asModule := by
    exact IsSemisimpleModule.congr (LinearEquiv.ofTop _ htop).symm
  exact ss_of_isSemisimpleModule ρ

end GroupIso.W21CogenSU
