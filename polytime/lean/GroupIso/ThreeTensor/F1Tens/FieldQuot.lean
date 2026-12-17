import GroupIso.ThreeTensor.Algebras

/-! # The defining-field embedding and degree bound for a field quotient (`tensor:field-quotient-alternative`). -/

namespace GroupIso.ThreeTensor

open Module

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

namespace F1Tens

/-- The scalar operators of `𝔽` as a ring homomorphism `𝔽 → 𝓑`. -/
def scalarHom (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)) (h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑) :
    𝔽 →+* 𝓑 where
  toFun t := ⟨scalarOp p t, h𝔽 t⟩
  map_one' := Subtype.ext (LinearMap.ext fun v => by simp [scalarOp])
  map_mul' s t := Subtype.ext (LinearMap.ext fun v => by
    change (s * t) • v = s • t • v
    exact mul_smul s t v)
  map_zero' := Subtype.ext (LinearMap.ext fun v => by simp [scalarOp])
  map_add' s t := Subtype.ext (LinearMap.ext fun v => by simp [scalarOp])

omit [Fintype 𝔽] in
@[simp] theorem scalarHom_apply (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A))
    (h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑) (t : 𝔽) :
    ((scalarHom p 𝓑 h𝔽 t : 𝓑) : Module.End (ZMod p) A) = scalarOp p t := rfl

/-- The degree `[F : 𝔽]` of a field `F` over `𝔽` along an embedding `ι : 𝔽 → F`. -/
noncomputable def degOver {F : Type*} [Field F] (ι : 𝔽 →+* F) : ℕ :=
  letI := ι.toAlgebra
  Module.finrank 𝔽 F

/-- **`[F : 𝕂] ≤ n`** (`tensor:field-quotient-alternative`, proof of `tensor:field-quotient-alternative`). A field quotient
`φ : 𝓑 → F` killing a nonzero vector `v` of `A = 𝕂^n` has `[F : 𝕂] ≤ n` along the embedding
`𝕂 → F` of the scalars: `x ↦ b_x v` (for `φ b_x = x`) is injective, so `|F| ≤ |A| = |𝕂|^n`. -/
theorem finrank_le_of_fieldQuot [Module.Finite 𝔽 A]
    (𝓑 : Subalgebra (ZMod p) (Module.End (ZMod p) A)) (h𝔽 : ∀ t : 𝔽, scalarOp p t ∈ 𝓑)
    {F : Type*} [Field F] (φ : 𝓑 →+* F) (hφ : Function.Surjective φ) {v : A} (hv0 : v ≠ 0)
    (hv : ∀ b ∈ RingHom.ker φ, (b : Module.End (ZMod p) A) v = 0) :
    degOver (φ.comp (scalarHom p 𝓑 h𝔽)) ≤ Module.finrank 𝔽 A := by
  classical
  have : Finite A := Module.finite_of_finite 𝔽
  have : Finite (Module.End (ZMod p) A) :=
    Finite.of_injective (fun g : Module.End (ZMod p) A => (g : A → A)) DFunLike.coe_injective
  have : Finite F := Finite.of_surjective _ hφ
  let s := Function.surjInv hφ
  have hs : ∀ x, φ (s x) = x := Function.rightInverse_surjInv hφ
  have hinj : Function.Injective fun x : F => (s x : Module.End (ZMod p) A) v := by
    intro x y hxy
    by_contra hne
    have hsub : φ (s x - s y) ≠ 0 := by rw [map_sub, hs, hs]; exact sub_ne_zero.2 hne
    obtain ⟨c, hc⟩ := hφ (φ (s x - s y))⁻¹
    have hk : c * (s x - s y) - 1 ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, hc, inv_mul_cancel₀ hsub, map_one, sub_self]
    have h1 := hv _ hk
    have hxy' : (s x : Module.End (ZMod p) A) v = (s y : Module.End (ZMod p) A) v := hxy
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, LinearMap.sub_apply,
      mul_apply_eq_comp, one_apply_eq_self, hxy', sub_self, map_zero, zero_sub,
      neg_eq_zero] at h1
    exact hv0 h1
  let _ := (φ.comp (scalarHom p 𝓑 h𝔽)).toAlgebra
  have : Module.Finite 𝔽 F := Module.Finite.of_finite
  have hcard : Nat.card F ≤ Nat.card A := Nat.card_le_card_of_injective _ hinj
  rw [Module.natCard_eq_pow_finrank (K := 𝔽) (V := F),
    Module.natCard_eq_pow_finrank (K := 𝔽) (V := A)] at hcard
  have h1 : 1 < Nat.card 𝔽 := Finite.one_lt_card
  exact (Nat.pow_le_pow_iff_right h1).1 hcard

end F1Tens

end GroupIso.ThreeTensor
