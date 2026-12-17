import GroupIso.Classical.Pairing.Base

/-!
# Coordinates of cubic tensors and the three insertion maps

Helpers for `GroupIso.Classical.odd_same_factor_hom_range` (`tensor:insertion-support`), namespace
`GroupIso.W5HomRange`.

* `cf i j l`: the coordinate of `T = K^n ⊗ (K^n ⊗ K^n)` at `e_i ⊗ e_j ⊗ e_l`; `cf_ext`, and the
  action of `A ⊗ B ⊗ C` on coordinates (`cf_map`).
* `coef_eq`: for a map `φ : K^n → T` intertwining `M₀` with `M₁ ⊗ M₂ ⊗ M₃`, the coordinates
  `F a i j l = cf i j l (φ e_a)` satisfy
  `Σ_{a'} M₀ a' a F a' i j l = Σ M₁ i i' M₂ j j' M₃ l l' F a i' j' l'`.
* `pairT = Σ_b e_b ⊗ e_b`, invariant under `A ⊗ B` when `B Aᵀ = 1` (`map_pairT`), and the three
  insertion maps `insA x = x ⊗ P`, `insB x = κ₂(P ⊗ x)`, `insC x = κ₃(P ⊗ x)`, with their
  coordinates and their ranges in `J(T)` when `P` is an invariant pairing tensor.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

variable {K : Type} [Field K] {n : ℕ}

/-- The standard basis vector `e_a`. -/
abbrev ev (a : Fin n) : Fin n → K := Pi.single a 1

/-- The coordinate of a cubic tensor at `e_i ⊗ e_j ⊗ e_l`. -/
noncomputable def cf (i j l : Fin n) :
    (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj i)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj j) (LinearMap.proj l))

@[simp] theorem cf_tmul (i j l : Fin n) (x y z : Fin n → K) :
    cf i j l (x ⊗ₜ (y ⊗ₜ z)) = x i * (y j * z l) := by
  simp [cf]

/-- The coordinates are the coordinates in the tensor product of the standard bases. -/
theorem cf_eq_repr (y : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) (i j l : Fin n) :
    cf i j l y = ((Pi.basisFun K (Fin n)).tensorProduct
      ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n)))).repr y (i, (j, l)) := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, hy, hy', Finsupp.add_apply]
  | tmul x w =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      simp only [TensorProduct.tmul_add, map_add, hw, hw', Finsupp.add_apply]
    | tmul y z =>
      simp [Module.Basis.tensorProduct_repr_tmul_apply]
      ring

/-- Cubic tensors with equal coordinates are equal. -/
theorem cf_ext {y y' : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))}
    (h : ∀ i j l, cf i j l y = cf i j l y') : y = y' := by
  refine ((Pi.basisFun K (Fin n)).tensorProduct
    ((Pi.basisFun K (Fin n)).tensorProduct (Pi.basisFun K (Fin n)))).ext_elem fun ⟨i, j, l⟩ => ?_
  rw [← cf_eq_repr, ← cf_eq_repr, h]

/-- The action of `A ⊗ B ⊗ C` on coordinates. -/
theorem cf_map (A B C : Matrix (Fin n) (Fin n) K)
    (y : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) (i j l : Fin n) :
    cf i j l (TensorProduct.map (Matrix.toLin' A)
      (TensorProduct.map (Matrix.toLin' B) (Matrix.toLin' C)) y) =
      ∑ i', A i i' * ∑ j', B j j' * ∑ l', C l l' * cf i' j' l' y := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' =>
    simp only [map_add, hy, hy', mul_add, Finset.sum_add_distrib]
  | tmul x w =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      simp only [TensorProduct.tmul_add, map_add, hw, hw', mul_add, Finset.sum_add_distrib]
    | tmul y z =>
      simp only [TensorProduct.map_tmul, cf_tmul, Matrix.toLin'_apply]
      have h3 : ∀ i' j', ∑ l', C l l' * (x i' * (y j' * z l')) = x i' * (y j' * (C *ᵥ z) l) :=
        fun i' j' => by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∀ i', ∑ j', B j j' * (x i' * (y j' * (C *ᵥ z) l)) =
          x i' * ((B *ᵥ y) j * (C *ᵥ z) l) := fun i' => by
        rw [show (B *ᵥ y) j = ∑ j', B j j' * y j' from rfl, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h3, h2]
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The coordinate equations of an intertwiner.** -/
theorem coef_eq (M₀ M₁ M₂ M₃ : Matrix (Fin n) (Fin n) K)
    (φ : (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (hφ : ∀ x, φ (M₀ *ᵥ x) = TensorProduct.map (Matrix.toLin' M₁)
      (TensorProduct.map (Matrix.toLin' M₂) (Matrix.toLin' M₃)) (φ x)) (a i j l : Fin n) :
    ∑ a', M₀ a' a * cf i j l (φ (ev a')) =
      ∑ i', M₁ i i' * ∑ j', M₂ j j' * ∑ l', M₃ l l' * cf i' j' l' (φ (ev a)) := by
  rw [← cf_map, ← hφ]
  have : M₀ *ᵥ ev a = ∑ a', M₀ a' a • ev (K := K) a' := by
    funext m
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum, map_sum]
  simp

/-! ## The pairing tensor and the insertion maps -/

/-- The pairing tensor `P = Σ_b e_b ⊗ e_b`. -/
noncomputable def pairT (K : Type) [Field K] (n : ℕ) : (Fin n → K) ⊗[K] (Fin n → K) :=
  ∑ b, ev (K := K) b ⊗ₜ ev b

/-- `(A ⊗ B) P = Σ_i e_i ⊗ (B Aᵀ) e_i`. -/
theorem map_pairT_eq (A B : Matrix (Fin n) (Fin n) K) :
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) (pairT K n) =
      ∑ i, ev (K := K) i ⊗ₜ ((B * Aᵀ) *ᵥ ev i) := by
  have hA : ∀ b, A *ᵥ ev (K := K) b = ∑ i, A i b • ev (K := K) i := fun b => by
    funext m; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  have hBA : ∀ i, (B * Aᵀ) *ᵥ ev (K := K) i = ∑ b, A i b • (B *ᵥ ev (K := K) b) := fun i => by
    rw [← Matrix.mulVec_mulVec]
    have : Aᵀ *ᵥ ev (K := K) i = ∑ b, A i b • ev (K := K) b := by
      funext m; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [this, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  simp only [pairT, map_sum, TensorProduct.map_tmul, Matrix.toLin'_apply, hA, hBA,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  rw [Finset.sum_comm]

/-- `P` is invariant under `A ⊗ B` when `B Aᵀ = 1`. -/
theorem map_pairT (A B : Matrix (Fin n) (Fin n) K) (h : B * Aᵀ = 1) :
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' B) (pairT K n) = pairT K n := by
  rw [map_pairT_eq, h]
  simp only [Matrix.one_mulVec]
  rfl

theorem cf_tmul_pairT (a i j l : Fin n) :
    cf (K := K) i j l (ev a ⊗ₜ pairT K n) = if i = a ∧ j = l then 1 else 0 := by
  simp only [pairT, TensorProduct.tmul_sum, map_sum, cf_tmul, ← Finset.mul_sum, Pi.single_apply]
  by_cases h : i = a <;> by_cases h' : j = l <;> simp [h, h']

theorem cf_kappa₂_pairT (a i j l : Fin n) :
    cf (K := K) i j l (kappa₂ (pairT K n ⊗ₜ ev (K := K) a)) =
      if j = a ∧ i = l then 1 else 0 := by
  simp only [pairT, TensorProduct.sum_tmul, map_sum, kappa₂, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    TensorProduct.comm_tmul, cf_tmul]
  simp only [Pi.single_apply]
  by_cases h : j = a <;> by_cases h' : i = l <;> simp [h, h']

theorem cf_kappa₃_pairT (a i j l : Fin n) :
    cf (K := K) i j l (kappa₃ (pairT K n ⊗ₜ ev (K := K) a)) =
      if l = a ∧ i = j then 1 else 0 := by
  simp only [pairT, TensorProduct.sum_tmul, map_sum, kappa₃, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, cf_tmul]
  simp only [Pi.single_apply]
  by_cases h : l = a <;> by_cases h' : i = j <;> simp [h, h']

/-- `x ↦ x ⊗ P`. -/
noncomputable def insA (K : Type) [Field K] (n : ℕ) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  (TensorProduct.mk K _ _).flip (pairT K n)

/-- `x ↦ κ₂(P ⊗ x)`. -/
noncomputable def insB (K : Type) [Field K] (n : ℕ) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  kappa₂ ∘ₗ TensorProduct.mk K _ _ (pairT K n)

/-- `x ↦ κ₃(P ⊗ x)`. -/
noncomputable def insC (K : Type) [Field K] (n : ℕ) :
    (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
  kappa₃ ∘ₗ TensorProduct.mk K _ _ (pairT K n)

theorem insA_apply (x : Fin n → K) : insA K n x = x ⊗ₜ pairT K n := rfl
theorem insB_apply (x : Fin n → K) : insB K n x = kappa₂ (pairT K n ⊗ₜ x) := rfl
theorem insC_apply (x : Fin n → K) : insC K n x = kappa₃ (pairT K n ⊗ₜ x) := rfl

section Range

variable {D : Type} [Group D] (ρ₁ ρ₂ ρ₃ : Representation K D (Fin n → K))

theorem range_insA_le (h : pairT K n ∈ pB₁ ρ₂ ρ₃) :
    LinearMap.range (insA K n) ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(x ⊗ₜ ⟨pairT K n, h⟩, 0, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero, LinearMap.lTensor_tmul,
    Submodule.subtype_apply, insA_apply]

theorem range_insB_le (h : pairT K n ∈ pB₂ ρ₁ ρ₃) :
    LinearMap.range (insB K n) ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(0, ⟨pairT K n, h⟩ ⊗ₜ x, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero, zero_add,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply, insB_apply]

theorem range_insC_le (h : pairT K n ∈ pB₃ ρ₁ ρ₂) :
    LinearMap.range (insC K n) ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(0, 0, ⟨pairT K n, h⟩ ⊗ₜ x), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply, insC_apply]

end Range

end GroupIso.W5HomRange
