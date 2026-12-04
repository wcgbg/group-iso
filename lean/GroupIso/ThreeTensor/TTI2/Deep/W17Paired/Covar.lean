import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.Scalar

/-!
# Scalar quotients: covariance under semilinear similitudes

The covariance argument of `tensor:scalar-pairing-extraction` (proof of `tensor:scalar-pairing-extraction`), for one orientation:

> In the first orientation there is a specified `κ₂₃ ∈ 𝔽^×` with `b(g₂ y, g₃ z) = κ₂₃ τ(b(y, z))`.
> The mark `v = (x, E)` is carried to `(g₁ x, g₁ E)`, whose projector is `g₂ P_v g₂⁻¹`. The
> transformed compressed operator is `D_{j,ρ_h T,hv} = κ₂₃⁻¹ g₂ D_{j,T,v} g₂⁻¹`. This conjugacy,
> together with the common field automorphism, carries the algebra and its unique quotient to
> those of the transformed tensor. Consequently its scalar quotient value is
> `κ₂₃⁻¹ τ(ℓ_{1,j,T}(x))`.

* `scalarQuot_conj`, `scalarQuot_conj_unique`: conjugation by an `F_p`-linear automorphism `g`
  that is `τ`-semilinear on the scalars of `𝔽` carries a scalar quotient `φ` of `𝓑` to the scalar
  quotient `g b g⁻¹ ↦ τ(φ(b))` of `g 𝓑 g⁻¹`, with an annihilator of the same dimension;
* `contraction_conj`: if `b(g₂ y, g₃ z) = κ τ(b(y, z))`, `tr ∘ τ = tr`, and
  `T'(x', g₂ y, g₃ z) = T(x, y, z)`, then the contraction operators satisfy
  `M_{T'}(x') = κ⁻¹ g₂ M_T(x) g₂⁻¹`;
* `markAlg_conj`, `value_conj`: if the projection and compressed operators of the transformed
  mark are `g P_v g⁻¹` and `κ⁻¹ g D_{j,v} g⁻¹`, then the algebra of the transformed mark is the
  conjugate algebra, and the scalar quotient value of the transformed operator is `κ⁻¹ τ(ℓ)`
  where `ℓ` is the scalar quotient value of `D_{j,v}`.

Not a numbered environment by itself; part of the mathematical core of
`tensor:scalar-pairing-extraction`.
-/

namespace GroupIso.W17Paired

open Module GroupIso.ThreeTensor

variable {p : ℕ} [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

/-- Conjugation `b ↦ g b g⁻¹` by an `F_p`-linear automorphism `g` of `A`. -/
abbrev conjG (g : A ≃ₗ[ZMod p] A) : Module.End (ZMod p) A ≃ₐ[ZMod p] Module.End (ZMod p) A :=
  g.conjAlgEquiv (ZMod p)

theorem conjG_apply (g : A ≃ₗ[ZMod p] A) (f : Module.End (ZMod p) A) (w : A) :
    conjG g f w = g (f (g.symm w)) := rfl

/-- The conjugate subalgebra `g 𝓑 g⁻¹`. -/
abbrev conjAlg (g : A ≃ₗ[ZMod p] A) (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)) :
    Subalgebra (ZMod p) (Module.End (ZMod p) A) :=
  𝓑.map (conjG g).toAlgHom

theorem conj_mem_conjAlg (g : A ≃ₗ[ZMod p] A) {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)}
    {f : Module.End (ZMod p) A} (hf : f ∈ 𝓑) : conjG g f ∈ conjAlg g 𝓑 :=
  Subalgebra.mem_map.2 ⟨f, hf, rfl⟩

/-- **Conjugation carries scalar quotients to scalar quotients** (`tensor:scalar-pairing-extraction`): if `g`
is `τ`-semilinear on the scalars (`g t g⁻¹ = τ(t)`) for a field automorphism `τ`, then
`g b g⁻¹ ↦ τ(φ(b))` is a scalar quotient of `g 𝓑 g⁻¹`, whose annihilator contains `g` of the
annihilator of `φ`. -/
theorem scalarQuot_conj [Module.Finite (ZMod p) A] (g : A ≃ₗ[ZMod p] A) (τ : 𝔽 ≃+* 𝔽)
    (hg : ∀ t, conjG g (scalarOp p t) = scalarOp p (τ t))
    {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} {h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑} {N : ℕ}
    {φ : 𝓑 →+* 𝔽} (hφ : ScalarQuot p 𝓑 h𝔽 N φ)
    (h𝔽' : ∀ t : 𝔽, scalarOp p t ∈ conjAlg g 𝓑) :
    ∃ φ' : conjAlg g 𝓑 →+* 𝔽, ScalarQuot p _ h𝔽' N φ' ∧
      ∀ b : 𝓑, φ' ⟨conjG g b, conj_mem_conjAlg g b.2⟩ = τ (φ b) := by
  set e := Subalgebra.equivMapOfInjective 𝓑 (conjG g).toAlgHom (conjG g).injective
  have he : ∀ b : 𝓑, e b = ⟨conjG g b, conj_mem_conjAlg g b.2⟩ := fun b => rfl
  refine ⟨(τ : 𝔽 →+* 𝔽).comp (φ.comp e.symm.toRingHom), ⟨fun t => ?_, ?_⟩, fun b => ?_⟩
  · obtain ⟨s, rfl⟩ := τ.surjective t
    have : (⟨scalarOp p (τ s), h𝔽' (τ s)⟩ : conjAlg g 𝓑) = e ⟨scalarOp p s, h𝔽 s⟩ := by
      rw [he]; exact Subtype.ext (hg s).symm
    change τ (φ (e.symm _)) = τ s
    rw [this, AlgEquiv.symm_apply_apply, hφ.1]
  · refine hφ.2.trans (le_trans (LinearEquiv.finrank_map_eq g _).symm.le
      (Submodule.finrank_mono ?_))
    rintro _ ⟨w, hw, rfl⟩
    refine (mem_annOf p).2 fun b' hb' => ?_
    have hw' := (mem_annOf p).1 hw
    have hb : e.symm b' ∈ RingHom.ker φ := by
      have h0 : τ (φ (e.symm b')) = 0 := hb'
      exact RingHom.mem_ker.2 (τ.injective (by rw [map_zero]; exact h0))
    have h1 := hw' _ hb
    have h2 : b' = e (e.symm b') := (e.apply_symm_apply b').symm
    rw [h2, he]
    change g ((e.symm b' : Module.End (ZMod p) A) (g.symm (g w))) = 0
    rw [LinearEquiv.symm_apply_apply, h1, map_zero]
  · change τ (φ (e.symm _)) = τ (φ b)
    rw [← he, AlgEquiv.symm_apply_apply]

/-- **The unique scalar quotient of the conjugate algebra** (`tensor:scalar-pairing-extraction`): with
`2N > dim A`, every scalar quotient `ψ` of `g 𝓑 g⁻¹` satisfies `ψ(g b g⁻¹) = τ(φ(b))`. -/
theorem scalarQuot_conj_unique [Module.Finite (ZMod p) A] (g : A ≃ₗ[ZMod p] A) (τ : 𝔽 ≃+* 𝔽)
    (hg : ∀ t, conjG g (scalarOp p t) = scalarOp p (τ t))
    {𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)} {h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑} {N : ℕ}
    (hN : finrank (ZMod p) A < 2 * N) {φ : 𝓑 →+* 𝔽} (hφ : ScalarQuot p 𝓑 h𝔽 N φ)
    {h𝔽' : ∀ t : 𝔽, scalarOp p t ∈ conjAlg g 𝓑} {ψ : conjAlg g 𝓑 →+* 𝔽}
    (hψ : ScalarQuot p _ h𝔽' N ψ) (b : 𝓑) :
    ψ ⟨conjG g b, conj_mem_conjAlg g b.2⟩ = τ (φ b) := by
  obtain ⟨φ', hφ', h⟩ := scalarQuot_conj g τ hg hφ h𝔽'
  rw [scalarQuot_unique hN hψ hφ', h]

/-- **The transformed contraction operators** (`tensor:scalar-pairing-extraction`): if
`b(g₂ y, g₃ z) = κ τ(b(y, z))` with `κ ≠ 0`, the trace is `τ`-invariant, and the transformed
form satisfies `T'(x', g₂ y, g₃ z) = T(x, y, z)` (written for the contractions at `x` and `x'`),
then `M_{T'}(x') = κ⁻¹ g₂ M_T(x) g₂⁻¹`. -/
theorem contraction_conj (q₀ : A →ₗ[ZMod p] A →ₗ[ZMod p] ZMod p)
    (hq₀ : ∀ u, (∀ z, q₀ u z = 0) → u = 0) (tr : 𝔽 →ₗ[ZMod p] ZMod p) (b : A → A → 𝔽)
    (hqb : ∀ u w, q₀ u w = tr (b u w)) (hb : ∀ (t : 𝔽) u w, b (t • u) w = t * b u w)
    (τ : 𝔽 ≃+* 𝔽) (htr : ∀ s, tr (τ s) = tr s) (g₂ g₃ : A ≃ₗ[ZMod p] A) {κ : 𝔽} (hκ : κ ≠ 0)
    (hg : ∀ u w, b (g₂ u) (g₃ w) = κ * τ (b u w)) (T T' : A → A → ZMod p)
    (hT : ∀ y z, T' (g₂ y) (g₃ z) = T y z) (M M' : Module.End (ZMod p) A)
    (hM : ∀ y z, q₀ (M y) z = T y z) (hM' : ∀ y z, q₀ (M' y) z = T' y z) :
    M' = scalarOp p κ⁻¹ ∘ₗ conjG g₂ M := by
  refine LinearMap.ext fun y => ?_
  rw [← sub_eq_zero]
  apply hq₀
  intro z
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hM']
  have e1 : T' y z = T (g₂.symm y) (g₃.symm z) := by
    rw [← hT, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [e1, ← hM, hqb, hqb]
  simp only [LinearMap.comp_apply, scalarOp, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply,
    conjG_apply, hb]
  conv_rhs => rw [← LinearEquiv.apply_symm_apply g₃ z, hg, ← mul_assoc, inv_mul_cancel₀ hκ,
    one_mul, htr]

/-- **The algebra of the transformed mark is the conjugate algebra** (`tensor:scalar-pairing-extraction`): if
the projection and the compressed operators of the transformed mark are `g P_v g⁻¹` and
`κ⁻¹ g D_{j,v} g⁻¹`, and `g` is `τ`-semilinear on the scalars, then
`B_{T',{hv}} = g B_{T,{v}} g⁻¹`. -/
theorem markAlg_conj {ι ι' J : Type*} (g : A ≃ₗ[ZMod p] A) (τ : 𝔽 ≃+* 𝔽)
    (hg : ∀ t, conjG g (scalarOp p t) = scalarOp p (τ t)) {κ : 𝔽} (hκ : κ ≠ 0)
    (P : ι → Module.End (ZMod p) A) (D : J → ι → Module.End (ZMod p) A)
    (P' : ι' → Module.End (ZMod p) A) (D' : J → ι' → Module.End (ZMod p) A) (v : ι) (v' : ι')
    (hP : P' v' = conjG g (P v)) (hD : ∀ j, D' j v' = scalarOp p κ⁻¹ * conjG g (D j v)) :
    markAlg (𝔽 := 𝔽) p (markOps p P' D') {v'} =
      conjAlg g (markAlg (𝔽 := 𝔽) p (markOps p P D) {v}) := by
  unfold conjAlg markAlg
  rw [AlgHom.map_adjoin]
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  have hsc : ∀ t : 𝔽, scalarOp p t ∈
      Algebra.adjoin (ZMod p) ((conjG g).toAlgHom '' (Set.range (scalarOp (𝔽 := 𝔽) p) ∪
        markOps p P D v)) := fun t => by
    obtain ⟨s, rfl⟩ := τ.surjective t
    exact Algebra.subset_adjoin ⟨scalarOp p s, Or.inl ⟨s, rfl⟩, hg s⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro u (⟨t, rfl⟩ | hu)
    · exact hsc t
    · rcases hu with rfl | ⟨j, rfl⟩
      · rw [hP]
        exact Algebra.subset_adjoin ⟨P v, Or.inr (Set.mem_insert _ _), rfl⟩
      · show D' j v' ∈ _
        rw [hD]
        exact Subalgebra.mul_mem _ (hsc _)
          (Algebra.subset_adjoin ⟨D j v, Or.inr (Set.mem_insert_of_mem _ ⟨j, rfl⟩), rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with ⟨t, rfl⟩ | hu
    · change conjG g (scalarOp p t) ∈ _
      rw [hg]
      exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
    · rcases hu with rfl | ⟨j, rfl⟩
      · change conjG g (P v) ∈ _
        rw [← hP]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · change conjG g (D j v) ∈ _
        have : conjG g (D j v) = scalarOp p κ * D' j v' := by
          rw [hD, ← mul_assoc]
          have : scalarOp (𝔽 := 𝔽) (A := A) p κ * scalarOp p κ⁻¹ = 1 := by
            ext w; simp [scalarOp, smul_smul, inv_mul_cancel₀ hκ]
          rw [this, one_mul]
        rw [this]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
          (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))

/-- **The scalar quotient value of the transformed operator** (`tensor:scalar-pairing-extraction`: "its scalar
quotient value is `κ₂₃⁻¹ τ(ℓ_{1,j,T}(x))`"): under the hypotheses of `markAlg_conj`, with
`2N > dim A`, if `φ` is a scalar quotient of `B_{T,{v}}` and `ψ` one of `B_{T',{hv}}`, then
`ψ(D_{j,T',hv}) = κ⁻¹ τ(φ(D_{j,T,v}))`. -/
theorem value_conj [Module.Finite (ZMod p) A] {ι ι' J : Type*} (g : A ≃ₗ[ZMod p] A)
    (τ : 𝔽 ≃+* 𝔽) (hg : ∀ t, conjG g (scalarOp p t) = scalarOp p (τ t)) {κ : 𝔽} (hκ : κ ≠ 0)
    (P : ι → Module.End (ZMod p) A) (D : J → ι → Module.End (ZMod p) A)
    (P' : ι' → Module.End (ZMod p) A) (D' : J → ι' → Module.End (ZMod p) A) (v : ι) (v' : ι')
    (hP : P' v' = conjG g (P v)) (hD : ∀ j, D' j v' = scalarOp p κ⁻¹ * conjG g (D j v))
    {N : ℕ} (hN : finrank (ZMod p) A < 2 * N)
    {φ : markAlg (𝔽 := 𝔽) p (markOps p P D) {v} →+* 𝔽}
    (hφ : ScalarQuot p _ (scalarOp_mem' {v}) N φ)
    {ψ : markAlg (𝔽 := 𝔽) p (markOps p P' D') {v'} →+* 𝔽}
    (hψ : ScalarQuot p _ (scalarOp_mem' {v'}) N ψ) (j : J) :
    ψ ⟨D' j v', Algebra.subset_adjoin
        (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v')
          (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))⟩ =
      κ⁻¹ * τ (φ ⟨D j v, Algebra.subset_adjoin
        (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v)
          (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))⟩) := by
  have e := markAlg_conj g τ hg hκ P D P' D' v v' hP hD
  set 𝓑 := markAlg (𝔽 := 𝔽) p (markOps p P D) {v}
  have h𝔽' : ∀ t : 𝔽, scalarOp p t ∈ conjAlg g 𝓑 := fun t => e ▸ scalarOp_mem' {v'} t
  -- the scalar quotient `ψ`, restricted to the conjugate algebra
  have hψ' := scalarQuot_restrict (h𝔽 := h𝔽') e.symm.le hψ
  have hD' : D' j v' ∈ conjAlg g 𝓑 := by
    rw [hD]
    exact Subalgebra.mul_mem _ (h𝔽' _) (conj_mem_conjAlg g (Algebra.subset_adjoin
      (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v)
        (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))))
  have h1 : ψ ⟨D' j v', _⟩ = (ψ.comp (Subalgebra.inclusion e.symm.le).toRingHom) ⟨D' j v', hD'⟩ :=
    rfl
  rw [h1]
  have h2 : (⟨D' j v', hD'⟩ : conjAlg g 𝓑) = ⟨scalarOp p κ⁻¹, h𝔽' _⟩ *
      ⟨conjG g (D j v), conj_mem_conjAlg g (Algebra.subset_adjoin
        (Or.inr (Set.mem_biUnion (Finset.mem_singleton_self v)
          (Set.mem_insert_of_mem _ ⟨j, rfl⟩))))⟩ :=
    Subtype.ext (hD j)
  rw [h2, map_mul, hψ'.1]
  exact congrArg _ (scalarQuot_conj_unique g τ hg hN hφ hψ' ⟨D j v, _⟩)

end GroupIso.W17Paired
