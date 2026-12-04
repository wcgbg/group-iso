import GroupIso.Classical.W5HomRange.Frame

/-!
# Coordinates in module-dependent frames

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

The four modules `S, T₁, T₂, T₃` get their own frames `P₀, …, P₃`. If an element acts on module
`m` by `A_m` and `A_m P_m = P_m N_m`, then in the frames it acts by `N_m`.

* `CoefAt`: the coordinate equation at one index tuple; `conjF_coefAt`: the coordinates of
  `conjMapF` (the map written in the frames) satisfy it; `conjF_equiv`: conversely, a map of the
  frames that intertwines the `N_m` gives an intertwiner of the `A_m`.
* `coefAt_mul_restrict`: if `N_m = A_m B_m` with `B_m` the identity outside a set `S'` and `A_m` the
  identity outside a set disjoint from `S'`, the equation of `N` at a tuple avoiding `S'` is that
  of `A` (a correcting factor on fresh coordinates is invisible).
* `conj_tmul_mem`, `conj_kappa₂_mem`, `conj_kappa₃_mem`: insertions of a frame tensor whose image
  is an invariant lie in `J(T)`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section CoefAt

variable {K : Type} [Field K] {n : ℕ}

/-- The coordinate equation at the tuple `(a; i, j, l)`. -/
def CoefAt (N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K) (F : Fin n → Fin n → Fin n → Fin n → K)
    (a i j l : Fin n) : Prop :=
  ∑ a', N₀ a' a * F a' i j l =
    ∑ i', N₁ i i' * ∑ j', N₂ j j' * ∑ l', N₃ l l' * F a i' j' l'

/-- The identity outside the block `S × S`. -/
def Supp (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, (i ∉ S ∨ j ∉ S) → A i j = (1 : Matrix (Fin n) (Fin n) K) i j

theorem mul_apply_col {S' : Finset (Fin n)} {A B : Matrix (Fin n) (Fin n) K} (hB : Supp S' B)
    {a : Fin n} (ha : a ∉ S') (a' : Fin n) : (A * B) a' a = A a' a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [hB a a (Or.inl ha), Matrix.one_apply_eq, mul_one]
  · intro k _ hk
    rw [hB k a (Or.inr ha), Matrix.one_apply_ne hk, mul_zero]
  · simp

theorem mul_apply_row {S S' : Finset (Fin n)} {A B : Matrix (Fin n) (Fin n) K} (hA : Supp S A)
    (hB : Supp S' B) (hd : Disjoint S S') {i : Fin n} (hi : i ∉ S') (i' : Fin n) :
    (A * B) i i' = A i i' := by
  rw [Matrix.mul_apply]
  have key : ∀ k, A i k * B k i' = A i k * (1 : Matrix (Fin n) (Fin n) K) k i' := by
    intro k
    by_cases hk : k ∈ S'
    · have hkS : k ∉ S := Finset.disjoint_right.1 hd hk
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      rw [hA i k (Or.inr hkS), Matrix.one_apply_ne hik, zero_mul, zero_mul]
    · rw [hB k i' (Or.inl hk)]
  rw [Finset.sum_congr rfl fun k _ => key k, ← Matrix.mul_apply, Matrix.mul_one]

/-- A correcting factor on fresh coordinates does not change the equation. -/
theorem coefAt_mul_restrict {S S' : Finset (Fin n)} (hd : Disjoint S S')
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) K}
    (hA₁ : Supp S A₁) (hA₂ : Supp S A₂) (hA₃ : Supp S A₃)
    (hB₀ : Supp S' B₀) (hB₁ : Supp S' B₁) (hB₂ : Supp S' B₂) (hB₃ : Supp S' B₃)
    {F : Fin n → Fin n → Fin n → Fin n → K} {a i j l : Fin n} (ha : a ∉ S') (hi : i ∉ S')
    (hj : j ∉ S') (hl : l ∉ S')
    (h : CoefAt (A₀ * B₀) (A₁ * B₁) (A₂ * B₂) (A₃ * B₃) F a i j l) :
    CoefAt A₀ A₁ A₂ A₃ F a i j l := by
  unfold CoefAt at h ⊢
  simp only [mul_apply_col hB₀ ha, mul_apply_row hA₁ hB₁ hd hi, mul_apply_row hA₂ hB₂ hd hj,
    mul_apply_row hA₃ hB₃ hd hl] at h
  exact h

end CoefAt

section ConjF

variable {K : Type} [Field K] {n : ℕ}

/-- The map `φ` written in the frames `P₀, …, P₃`. -/
noncomputable def conjMapF (P₀ P₁ P₂ P₃ : GL (Fin n) K)
    (φ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) :
    (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) :=
  map3 (Units.val P₁⁻¹) (Units.val P₂⁻¹) (Units.val P₃⁻¹) ∘ₗ φ ∘ₗ Matrix.toLin' (P₀ : Matrix _ _ K)

theorem map3_map3 (A B C A' B' C' : Matrix (Fin n) (Fin n) K) z :
    map3 A B C (map3 A' B' C' z) = map3 (A * A') (B * B') (C * C') z := by
  rw [map3_mul]; rfl

theorem gl_inv_mul_eq {P : GL (Fin n) K} {A N : Matrix (Fin n) (Fin n) K}
    (h : A * P = P * N) : Units.val P⁻¹ * A = N * Units.val P⁻¹ := by
  calc Units.val P⁻¹ * A = Units.val P⁻¹ * (A * P) * Units.val P⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]
    _ = N * Units.val P⁻¹ := by
        rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]

/-- **The coordinate equations in module-dependent frames.** -/
theorem conjF_coefAt (P₀ P₁ P₂ P₃ : GL (Fin n) K)
    {A₀ A₁ A₂ A₃ N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K}
    (φ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))))
    (hφ : φ ∘ₗ Matrix.toLin' A₀ = map3 A₁ A₂ A₃ ∘ₗ φ)
    (h₀ : A₀ * P₀ = P₀ * N₀) (h₁ : A₁ * P₁ = P₁ * N₁) (h₂ : A₂ * P₂ = P₂ * N₂)
    (h₃ : A₃ * P₃ = P₃ * N₃) (a i j l : Fin n) :
    CoefAt N₀ N₁ N₂ N₃ (fun a i j l => cf i j l (conjMapF P₀ P₁ P₂ P₃ φ (ev a))) a i j l := by
  have hx : ∀ x, φ (A₀ *ᵥ x) = map3 A₁ A₂ A₃ (φ x) := fun x => by
    simpa only [LinearMap.comp_apply, Matrix.toLin'_apply] using congrArg (fun f => f x) hφ
  refine coef_eq _ _ _ _ _ (fun x => ?_) a i j l
  simp only [conjMapF, LinearMap.comp_apply, Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, ← h₀, ← Matrix.mulVec_mulVec, hx, map3_map3, map3_map3,
    gl_inv_mul_eq h₁, gl_inv_mul_eq h₂, gl_inv_mul_eq h₃]

/-- `φ` is recovered from `conjMapF`. -/
theorem conjMapF_inv (P₀ P₁ P₂ P₃ : GL (Fin n) K)
    (φ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) (x : Fin n → K) :
    φ x = map3 P₁ P₂ P₃ (conjMapF P₀ P₁ P₂ P₃ φ (Units.val P₀⁻¹ *ᵥ x)) := by
  simp only [conjMapF, LinearMap.comp_apply, Matrix.toLin'_apply, map3_map3,
    Matrix.mulVec_mulVec]
  simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [map3_one]; rfl

/-- **Intertwiners from the frames.** A map of the frames that intertwines the `N_m` gives an
intertwiner of the `A_m`. -/
theorem conjF_equiv (P₀ P₁ P₂ P₃ : GL (Fin n) K)
    {A₀ A₁ A₂ A₃ N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K}
    (ψ : (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))))
    (hψ : ∀ x, ψ (N₀ *ᵥ x) = map3 N₁ N₂ N₃ (ψ x))
    (h₀ : A₀ * P₀ = P₀ * N₀) (h₁ : A₁ * P₁ = P₁ * N₁) (h₂ : A₂ * P₂ = P₂ * N₂)
    (h₃ : A₃ * P₃ = P₃ * N₃) (x : Fin n → K) :
    map3 P₁ P₂ P₃ (ψ (Units.val P₀⁻¹ *ᵥ (A₀ *ᵥ x))) =
      map3 A₁ A₂ A₃ (map3 P₁ P₂ P₃ (ψ (Units.val P₀⁻¹ *ᵥ x))) := by
  rw [Matrix.mulVec_mulVec, gl_inv_mul_eq h₀, ← Matrix.mulVec_mulVec, hψ, map3_map3, map3_map3,
    ← h₁, ← h₂, ← h₃]

end ConjF

section Insert

variable {K : Type} [Field K] {n : ℕ} {D : Type} [Group D]
  (ρ₁ ρ₂ ρ₃ : Representation K D (Fin n → K))

theorem conj_tmul_mem (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K))
    (h : TensorProduct.map (Matrix.toLin' P₂) (Matrix.toLin' P₃) η ∈ pB₁ ρ₂ ρ₃) :
    map3 P₁ P₂ P₃ (x ⊗ₜ η) ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  rw [map3_tmul]
  refine ⟨((P₁ *ᵥ x) ⊗ₜ ⟨_, h⟩, 0, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero,
    LinearMap.lTensor_tmul, Submodule.subtype_apply]

theorem conj_kappa₂_mem (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K))
    (h : TensorProduct.map (Matrix.toLin' P₁) (Matrix.toLin' P₃) η ∈ pB₂ ρ₁ ρ₃) :
    map3 P₁ P₂ P₃ (kappa₂ (η ⊗ₜ x)) ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  rw [map3_kappa₂]
  refine ⟨(0, ⟨_, h⟩ ⊗ₜ (P₂ *ᵥ x), 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, add_zero, zero_add,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]

theorem conj_kappa₃_mem (P₁ P₂ P₃ : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (η : (Fin n → K) ⊗[K] (Fin n → K))
    (h : TensorProduct.map (Matrix.toLin' P₁) (Matrix.toLin' P₂) η ∈ pB₃ ρ₁ ρ₂) :
    map3 P₁ P₂ P₃ (kappa₃ (η ⊗ₜ x)) ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  rw [map3_kappa₃]
  refine ⟨(0, 0, ⟨_, h⟩ ⊗ₜ (P₃ *ᵥ x)), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.map_zero, zero_add,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, Submodule.subtype_apply]

/-- A frame tensor fixed by the frame actions maps to a fixed tensor. -/
theorem frame_map_fixed {A A' P P' N N' : Matrix (Fin n) (Fin n) K}
    (η : (Fin n → K) ⊗[K] (Fin n → K)) (hP : A * P = P * N) (hP' : A' * P' = P' * N')
    (hη : TensorProduct.map (Matrix.toLin' N) (Matrix.toLin' N') η = η) :
    TensorProduct.map (Matrix.toLin' A) (Matrix.toLin' A')
        (TensorProduct.map (Matrix.toLin' P) (Matrix.toLin' P') η) =
      TensorProduct.map (Matrix.toLin' P) (Matrix.toLin' P') η := by
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hP, hP', Matrix.toLin'_mul, Matrix.toLin'_mul,
    TensorProduct.map_comp, LinearMap.comp_apply, hη]

end Insert

end GroupIso.W5HomRange
