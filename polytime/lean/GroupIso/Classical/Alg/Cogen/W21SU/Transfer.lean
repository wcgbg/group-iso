import GroupIso.Classical.Alg.Cogen.W21SU.Sub

/-!
# From a power of a model back to the module

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:binary-images`: repeated and
Frobenius-conjugate occurrences of one module add no new algebra factor), namespace
`GroupIso.W21CogenSU`.

Let a group `G'` map onto `D` (`Φ`), let `D` act on `M`, `G'` act on `W`, and let
`Θ : M ≃ W^m` (`m ≥ 1`) carry the action of `Φ(h)` to the diagonal action of `h`. If `W/W^{G'}` is
injective over the enveloping algebra of `W` and contains every simple subquotient of `W` with a
property `NT`, then `M/M^D` is injective over the enveloping algebra of `M` and contains every
simple subquotient of `M` with a property `NoT` that passes to `NT` along isomorphisms
(`injective_models_of_pow`). The enveloping algebras of `M` and `W` have the same relations
(`M ≅ W^m`), the denominators correspond, and a simple subquotient of `W^m` is isomorphic to one
of `W` (`exists_isoAdd_pi`).

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical P6bC2Img

variable {D G' M W : Type*} [Group D] [Group G'] [AddCommGroup M] [AddCommGroup W]

/-- **Injectivity and embeddings from a power of a model.** -/
theorem injective_models_of_pow (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] [Module (ZMod p) W]
    (Φ : G' →* D) (hΦ : Function.Surjective Φ) (ρM : Representation ℤ D M)
    (R : Representation ℤ G' W) (m : ℕ) (hm : 0 < m) (Θ : M ≃+ (Fin m → W))
    (hΘ : ∀ h v, Θ (ρM (Φ h) v) = piRep (Fin m) R h (Θ v))
    (hinj : IsAInjective R R ⊤ (fixedSub R))
    (NoT : AddSubgroup M → AddSubgroup M → Prop) (NT : AddSubgroup W → AddSubgroup W → Prop)
    (hNT : ∀ X₁ X₀ N' P', IsSimpleAdd ρM X₁ X₀ → NoT X₁ X₀ → IsSimpleAdd R N' P' →
      IsoAdd (ρM.comp Φ) X₁ X₀ R N' P' → NT N' P')
    (hemb : ∀ N' P', IsSimpleAdd R N' P' → NT N' P' → EmbedsAdd R N' P' R ⊤ (fixedSub R)) :
    IsAInjective ρM ρM ⊤ (fixedSub ρM) ∧
      ∀ X₁ X₀, IsSimpleAdd ρM X₁ X₀ → NoT X₁ X₀ → EmbedsAdd ρM X₁ X₀ ρM ⊤ (fixedSub ρM) := by
  classical
  set Rm := piRep (Fin m) R with hRm
  have hΘs : ∀ h w, Θ.symm (Rm h w) = (ρM.comp Φ) h (Θ.symm w) := by
    intro h w
    apply Θ.injective
    rw [AddEquiv.apply_symm_apply]
    change Rm h w = Θ (ρM (Φ h) (Θ.symm w))
    rw [hΘ, AddEquiv.apply_symm_apply]
  -- the denominators correspond
  have hfix : ∀ v, v ∈ fixedSub ρM ↔ Θ v ∈ AddSubgroup.pi Set.univ fun _ => fixedSub R := by
    intro v
    constructor
    · intro hv i _ h
      have := congrArg (fun w => w i) (hΘ h v)
      simp only [hv (Φ h)] at this
      exact this.symm
    · intro hv g
      obtain ⟨h, rfl⟩ := hΦ g
      apply Θ.injective
      rw [hΘ]
      funext i
      exact hv i trivial h
  refine ⟨?_, fun X₁ X₀ hs hnt => ?_⟩
  · -- injectivity
    refine isAInjective_of_comp_surj Φ hΦ ρM ρM ⊤ (fixedSub ρM) ?_
    have h1 := isAInjective_pi R R ⊤ (fixedSub R) (Fin m) hinj
    have h2 : IsAInjective R (ρM.comp Φ) ⊤ (fixedSub ρM) :=
      isAInjective_of_equiv R Rm (ρM.comp Φ) _ _ ⊤ (fixedSub ρM) Θ.symm hΘs
        (fun w => ⟨fun _ i _ => AddSubgroup.mem_top _, fun _ => AddSubgroup.mem_top _⟩)
        (fun w => by rw [hfix, AddEquiv.apply_symm_apply]) h1
    refine isAInjective_of_rel R (ρM.comp Φ) (ρM.comp Φ) ⊤ (fixedSub ρM) (fun c hc => ?_) h2
    refine LinearMap.ext fun v => ?_
    apply Θ.injective
    funext i
    have hc' := congrArg (fun F => F (Θ v i)) hc
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      map_zero] at hc' ⊢
    rw [map_sum]
    simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    rw [← hc']
    refine Finset.sum_congr rfl fun h _ => ?_
    change c h • (Θ (ρM (Φ h) v)) i = _
    rw [hΘ]
    rfl
  · -- embeddings
    have hs' := isSimpleAdd_comp_surj Φ hΦ ρM hs
    have hiso₁ := isoAdd_of_addEquiv (ρ := ρM.comp Φ) (ρ' := Rm) Θ hΘ X₁ X₀
    have hsN := isSimpleAdd_of_isoAdd hs' hiso₁
      (by
        rintro h _ ⟨x, hx, rfl⟩
        exact ⟨_, hs'.invN h x hx, (hΘ h x)⟩)
      (by
        rintro h _ ⟨x, hx, rfl⟩
        exact ⟨_, hs'.invP h x hx, (hΘ h x)⟩)
      (AddSubgroup.map_mono hs.lt.le)
    obtain ⟨N', P', hsN', hiso₂⟩ := exists_isoAdd_pi p R m hsN
    have hiso := isoAdd_trans hiso₁ hiso₂
    obtain ⟨f, hfN, hfinj, hfP, hfeq⟩ := embedsAdd_of_isoAdd hiso
      (hemb N' P' hsN' (hNT X₁ X₀ N' P' hs hnt hsN' hiso))
    -- the embedding of `W` into `M` through the first coordinate
    set j : W →+ M := Θ.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Fin m => W)
      ⟨0, hm⟩) with hj
    have hjeq : ∀ h y, j (R h y) = (ρM.comp Φ) h (j y) := by
      intro h y
      simp only [hj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [← hΘs]
      congr 1
      funext i
      by_cases hi : i = ⟨0, hm⟩
      · subst hi; simp [hRm]
      · simp [hRm, Pi.single_eq_of_ne hi]
    have hjfix : ∀ y, j y ∈ fixedSub ρM ↔ y ∈ fixedSub R := by
      intro y
      rw [hfix]
      simp only [hj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply]
      constructor
      · intro hy
        have := hy ⟨0, hm⟩ trivial
        simpa using this
      · intro hy i _
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; simpa using hy
        · simp only [AddMonoidHom.single_apply, Pi.single_eq_of_ne hi]
          exact AddSubgroup.zero_mem _
    refine ⟨j.comp f, fun _ _ => AddSubgroup.mem_top _, fun x hx h => hfinj x hx ((hjfix _).1 h),
      fun x hx => (hjfix _).2 (hfP x hx), fun g x hx => ?_⟩
    obtain ⟨h, rfl⟩ := hΦ g
    have e : j (f (ρM (Φ h) x)) - ρM (Φ h) (j (f x)) = j (f ((ρM.comp Φ) h x) - R h (f x)) := by
      rw [map_sub, hjeq]
      rfl
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact (hjfix _).2 (hfeq h x hx)

end GroupIso.W21CogenSU
