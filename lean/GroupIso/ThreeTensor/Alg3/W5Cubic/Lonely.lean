import GroupIso.Classical.Pairing.Assembly

/-!
# A position on its own factor splits off, over any field

The argument of `tensor:cubic-cohomology` (proof of `tensor:cubic-cohomology`), written for an
arbitrary field `k` and an arbitrary product `∏ H_i` of perfect groups acting on three modules
each of which depends on one coordinate only (`DepOn`): if the factor of one position occurs in no
other position, then `J(T)` is the insertion of the invariants of the other two positions, and
`family:product-cocycles` (`GroupIso.Classical.two_block_cohomology`, along `piSelect`) gives
`H^1(∏ H_i, T/J(T)) = 0`. These are `GroupIso.Classical.tensor_cubic_lonely₁`, `₂`, `₃` without
the common defining field, as needed after prime-field descent (`app:classical-cohomology-proof`: "In the last
two arrangements `family:product-cocycles` applies to the independent factors. Field descent then
returns the original prime-field module").
-/

namespace GroupIso.W5Cubic

open GroupIso.Classical
open scoped TensorProduct

variable {k : Type} [Field k] {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)]

/-- A representation of `∏ H_i` that depends only on the coordinate `j`. -/
def DepOn {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k (∀ i, H i) V) (j : ι) :
    Prop :=
  ∀ x x' : ∀ i, H i, x j = x' j → ρ x = ρ x'

theorem DepOn.single_ne {V : Type} [AddCommGroup V] [Module k V]
    {ρ : Representation k (∀ i, H i) V} {j j' : ι} (h : DepOn ρ j) (hne : j ≠ j') (a : H j') :
    ρ (MonoidHom.mulSingle H j' a) = 1 := by
  rw [h _ 1 (by simp [Pi.mulSingle_eq_of_ne hne]), map_one]

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₁] [FiniteDimensional k V₂]
  [FiniteDimensional k V₃] {ρ₁ : Representation k (∀ i, H i) V₁}
  {ρ₂ : Representation k (∀ i, H i) V₂} {ρ₃ : Representation k (∀ i, H i) V₃}

omit [DecidableEq ι] [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃] in
theorem pB_invariant {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (σ : Representation k (∀ i, H i) X) (τ : Representation k (∀ i, H i) Y) (g : ∀ i, H i) :
    (σ.tprod τ).invariants ≤ ((σ.tprod τ).invariants).comap ((σ.tprod τ) g) :=
  fun x hx h => by
    show (σ.tprod τ) h ((σ.tprod τ) g x) = (σ.tprod τ) g x
    rw [hx g, hx h]

/-- **The first position on its own factor** (`tensor:cubic-cohomology`). -/
theorem lonely₁ (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₂ : j₁ ≠ j₂)
    (h₃ : j₁ ≠ j₃) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₁ : H0Zero (ρ₁.comp (MonoidHom.mulSingle H j₁))) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₁) f₁ (d₃.single_ne h₃.symm)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₁) f₁ (d₂.single_ne h₂.symm)
  set e := TensorProduct.comm k (V₂ ⊗[k] V₃) V₁
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₁ ρ₂ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.range_zero, sup_bot_eq]
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
      LinearEquiv.range_comp]
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₁ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₁ (x, y)) = ρ₁ y := d₁ _ _ (piSelect_apply_self _ x y)
    have e₂ : ρ₂ (piSelect j₁ (x, y)) = ρ₂ x := d₂ _ _ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect j₁ (x, y)) = ρ₃ x := d₃ _ _ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₁ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₁) (piSelect_surjective _) (ρ₂.tprod ρ₃) ρ₁
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₁ ρ₂ ρ₃) (pB_invariant ρ₂ ρ₃)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₁)
  rw [hJ]
  exact h2b.2

/-- **The second position on its own factor** (`tensor:cubic-cohomology`). -/
theorem lonely₂ (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₁ : j₂ ≠ j₁)
    (h₃ : j₂ ≠ j₃) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₂ : H0Zero (ρ₂.comp (MonoidHom.mulSingle H j₂))) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (MonoidHom.mulSingle H j₂) f₂ (d₃.single_ne h₃.symm)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₂) (d₁.single_ne h₁.symm) f₂
  set e := (TensorProduct.assoc k V₁ V₃ V₂).trans
    (LinearEquiv.lTensor V₁ (TensorProduct.comm k V₃ V₂))
  have hκ : (kappa₂ : _ →ₗ[k] V₁ ⊗[k] (V₂ ⊗[k] V₃)) = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => by simp [kappa₂, e]
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₂ ρ₁ ρ₃).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, sup_bot_eq, bot_sup_eq]
    rw [LinearMap.range_comp, hκ]
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₂ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₂ (x, y)) = ρ₁ x := d₁ _ _ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect j₂ (x, y)) = ρ₂ y := d₂ _ _ (piSelect_apply_self _ x y)
    have e₃ : ρ₃ (piSelect j₂ (x, y)) = ρ₃ x := d₃ _ _ (piSelect_apply_ne (Ne.symm h₃) x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₂ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₂) (piSelect_surjective _) (ρ₁.tprod ρ₃) ρ₂
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₂ ρ₁ ρ₃) (pB_invariant ρ₁ ρ₃)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₂)
  rw [hJ]
  exact h2b.2

/-- **The third position on its own factor** (`tensor:cubic-cohomology`). -/
theorem lonely₃ (hperf : commutator (∀ i, H i) = ⊤) {j₁ j₂ j₃ : ι} (h₁ : j₃ ≠ j₁)
    (h₂ : j₃ ≠ j₂) (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂) (d₃ : DepOn ρ₃ j₃)
    (f₃ : H0Zero (ρ₃.comp (MonoidHom.mulSingle H j₃))) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₃) (d₂.single_ne h₂.symm) f₃
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (MonoidHom.mulSingle H j₃) (d₁.single_ne h₁.symm) f₃
  set e := TensorProduct.assoc k V₁ V₂ V₃
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor _ (pB₃ ρ₁ ρ₂).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₂, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ (x y : ∀ i, H i) u,
      e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) u) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₃ (x, y)) (e u) := by
    intro x y u
    have e₁ : ρ₁ (piSelect j₃ (x, y)) = ρ₁ x := d₁ _ _ (piSelect_apply_ne (Ne.symm h₁) x y)
    have e₂ : ρ₂ (piSelect j₃ (x, y)) = ρ₂ x := d₂ _ _ (piSelect_apply_ne (Ne.symm h₂) x y)
    have e₃ : ρ₃ (piSelect j₃ (x, y)) = ρ₃ y := d₃ _ _ (piSelect_apply_self _ x y)
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ y) =
        cubeRep ρ₁ ρ₂ ρ₃ (piSelect j₃ (x, y)) ∘ₗ e.toLinearMap from LinearMap.congr_fun h u
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply, e₁, e₂, e₃]
  have h2b := two_block_cohomology (piSelect (H := H) j₃) (piSelect_surjective _) (ρ₁.tprod ρ₂) ρ₃
    (cubeRep ρ₁ ρ₂ ρ₃) e he (pB₃ ρ₁ ρ₂) (pB_invariant ρ₁ ρ₂)
    (h0QuotZero_invariants_of_perfect _ hperf) (h0QuotZero_of_comp_surj _ _ f₃)
  rw [hJ]
  exact h2b.2

end GroupIso.W5Cubic
