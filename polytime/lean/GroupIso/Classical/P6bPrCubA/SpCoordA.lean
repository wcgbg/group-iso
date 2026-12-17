import GroupIso.Classical.P6bPrCubA.Coord

/-!
# The symplectic coordinate argument: coordinates

Namespace `GroupIso.Classical.P6bPrCubA`.

* `sep_coord3`, `sep_coord2`: a tensor all of whose coordinates in a product basis vanish is
  zero (`tb_repr`: the coordinates are `ev3` of the coordinate functionals).
* `slotBasis J r d bs`: for a hyperbolic basis `bs` of a nondegenerate alternating `J`, the
  basis of `K^n` whose coordinate functionals are the slot functionals `slotL J r d (bs a)`
  (`slotBasis_coord`); `slotL J r d y` is the `φ_r`-semilinear combination of them
  (`slotL_expand`).
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## Coordinates in product bases -/

section Sep

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] {ι₁ ι₂ ι₃ : Type}

/-- Evaluation of a tensor of two factors on two functionals. -/
noncomputable def ev2 (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) : V₂ ⊗[K] V₃ →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f₂ f₃

theorem ev2_tmul (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (y : V₂) (z : V₃) :
    ev2 f₂ f₃ (y ⊗ₜ z) = f₂ y * f₃ z := by
  simp [ev2]

theorem ev2_map (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (B : V₂ →ₗ[K] V₂) (C : V₃ →ₗ[K] V₃)
    (s : V₂ ⊗[K] V₃) : ev2 f₂ f₃ (TensorProduct.map B C s) = ev2 (f₂ ∘ₗ B) (f₃ ∘ₗ C) s := by
  induction s using TensorProduct.inductionOn with
  | tmul y z => simp [ev2_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem tb2_repr (β₂ : Module.Basis ι₂ K V₂) (β₃ : Module.Basis ι₃ K V₃) (s : V₂ ⊗[K] V₃)
    (b : ι₂) (c : ι₃) :
    (β₂.tensorProduct β₃).repr s (b, c) = ev2 (β₂.coord b) (β₃.coord c) s := by
  induction s using TensorProduct.inductionOn with
  | tmul y z => simp [ev2_tmul, mul_comm]
  | add a a' ha ha' => simp only [map_add, Finsupp.add_apply, ha, ha']

theorem tb_repr (β₁ : Module.Basis ι₁ K V₁) (β₂ : Module.Basis ι₂ K V₂)
    (β₃ : Module.Basis ι₃ K V₃) (t : V₁ ⊗[K] (V₂ ⊗[K] V₃)) (a : ι₁) (b : ι₂) (c : ι₃) :
    (β₁.tensorProduct (β₂.tensorProduct β₃)).repr t (a, (b, c)) =
      ev3 (β₁.coord a) (β₂.coord b) (β₃.coord c) t := by
  have key : ∀ (x : V₁) (s : V₂ ⊗[K] V₃),
      (β₁.tensorProduct (β₂.tensorProduct β₃)).repr (x ⊗ₜ s) (a, (b, c)) =
        ev3 (β₁.coord a) (β₂.coord b) (β₃.coord c) (x ⊗ₜ s) := by
    intro x s
    rw [Module.Basis.tensorProduct_repr_tmul_apply, tb2_repr, smul_eq_mul]
    induction s using TensorProduct.inductionOn with
    | tmul y z => simp [ev2_tmul, ev3_tmul, mul_comm]
    | add s s' hs hs' => rw [map_add, add_mul, hs, hs', TensorProduct.tmul_add, map_add]
  induction t using TensorProduct.inductionOn with
  | tmul x s => exact key x s
  | add a' a'' ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

/-- **Separation** in three positions. -/
theorem sep_coord3 (β₁ : Module.Basis ι₁ K V₁) (β₂ : Module.Basis ι₂ K V₂)
    (β₃ : Module.Basis ι₃ K V₃) {t : V₁ ⊗[K] (V₂ ⊗[K] V₃)}
    (h : ∀ a b c, ev3 (β₁.coord a) (β₂.coord b) (β₃.coord c) t = 0) : t = 0 := by
  apply (β₁.tensorProduct (β₂.tensorProduct β₃)).repr.injective
  ext ⟨a, b, c⟩
  rw [tb_repr, h, map_zero, Finsupp.zero_apply]

/-- **Separation** in two positions. -/
theorem sep_coord2 (β₂ : Module.Basis ι₂ K V₂) (β₃ : Module.Basis ι₃ K V₃) {s : V₂ ⊗[K] V₃}
    (h : ∀ b c, ev2 (β₂.coord b) (β₃.coord c) s = 0) : s = 0 := by
  apply (β₂.tensorProduct β₃).repr.injective
  ext ⟨b, c⟩
  rw [tb2_repr, h, map_zero, Finsupp.zero_apply]

end Sep

/-! ## Slot bases -/

section SlotBasis

variable {K : Type} [Field K] [CharP K 2] {n m : ℕ}

theorem frobV_single (r : ℕ) (i : Fin n) : frobV r (Pi.single i (1 : K)) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [frobV]
  · simp [frobV, h]

/-- `slotVec` as an additive map. -/
noncomputable def slotVecAdd (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) :
    (Fin n → K) →+ (Fin n → K) :=
  AddMonoidHom.mk' (slotVec J r d) (slotVec_add J r d)

theorem slotVec_expand (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (y : Fin n → K) :
    slotVec J r d y = ∑ a, iterateFrobenius K 2 r (bs.repr y a) • slotVec J r d (bs a) := by
  conv_lhs => rw [← bs.sum_repr y]
  have := map_sum (slotVecAdd J r d) (fun a => bs.repr y a • bs a) Finset.univ
  simp only [slotVecAdd, AddMonoidHom.mk'_apply] at this
  rw [this]
  exact Finset.sum_congr rfl fun a _ => slotVec_smul J r d _ _

/-- The slot functional of `y` is the `φ_r`-semilinear combination of those of the basis. -/
theorem slotL_expand (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (y : Fin n → K) :
    slotL J r d y = ∑ a, iterateFrobenius K 2 r (bs.repr y a) • slotL J r d (bs a) := by
  refine LinearMap.ext fun x => ?_
  rw [slotL_apply, slotVec_expand J r d bs y, dotProduct_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_smul, LinearMap.smul_apply, slotL_apply]

/-- The linear map of the slot coordinates. -/
noncomputable def slotLam (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin m × Bool → K) :=
  LinearMap.pi fun a => slotL J r d (bs a)

theorem slotLam_injective (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (r : ℕ) (d : Bool)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Function.Injective (slotLam J r d bs) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : ∀ a, v ⬝ᵥ slotVec J r d (bs a) = 0 := fun a => by
    have := congrFun hv a
    simpa [slotLam, slotL_apply] using this
  have hall : ∀ y, v ⬝ᵥ slotVec J r d y = 0 := by
    intro y
    rw [slotVec_expand J r d bs y, dotProduct_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, h0, smul_zero]
  funext i
  have hy : ∃ y, slotVec J r d y = Pi.single i 1 := by
    cases d with
    | true => exact ⟨Pi.single i 1, by simp [slotVec, frobV_single]⟩
    | false =>
      refine ⟨J⁻¹ *ᵥ Pi.single i 1, ?_⟩
      simp only [slotVec, Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJu, Matrix.one_mulVec, frobV_single]
  obtain ⟨y, hy⟩ := hy
  have := hall y
  rw [hy, dotProduct_single, mul_one] at this
  exact this

theorem slotLam_bijective (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Function.Bijective (slotLam J r d bs) := by
  refine ⟨slotLam_injective J hJu r d bs, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact slotLam_injective J hJu r d bs
  · rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    omega

/-- The basis whose coordinate functionals are the slot functionals of `bs`. -/
noncomputable def slotBasis (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) :
    Module.Basis (Fin m × Bool) K (Fin n → K) :=
  (Pi.basisFun K (Fin m × Bool)).map
    (LinearEquiv.ofBijective _ (slotLam_bijective J hJu hmn r d bs)).symm

theorem slotBasis_coord (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det) (hmn : 2 * m = n)
    (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (a : Fin m × Bool) :
    (slotBasis J hJu hmn r d bs).coord a = slotL J r d (bs a) := by
  refine LinearMap.ext fun v => ?_
  simp [slotBasis, Module.Basis.coord_apply, Module.Basis.map_repr, slotLam]

end SlotBasis

end GroupIso.Classical.P6bPrCubA
