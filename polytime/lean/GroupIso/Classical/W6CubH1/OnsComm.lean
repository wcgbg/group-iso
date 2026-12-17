import GroupIso.Classical.W6CubH1.OnsWt4

/-!
# The commutation identity and the coboundary of `b` on the nonsplit orthogonal quotient radical
(wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`:

* `Φ₁₂Z`, `Φ₁₃Z`: the coordinates of the products of blocks `A ⊗ A ⊗ Z` and `A ⊗ Z ⊗ A`
  (weight five), which see only weight five;
* `bs_eq`: the commutator identity `(Y_iX_j + X_iY_j)(b_i + b_j) = 0` in weight five forces
  `b_1 = b_2 = b_3` ("Choose `X, Y` with images on different coordinate axes of `A`. One output
  coordinate isolates `Y_iX_j`. Varying the two maps `Z → K` separates both positions occupied by
  `Z` factors and forces `b_i = b_j`", `tensor:omega-cubic-cohomology`);
* `tbZ_levi`: the Levi acts on `b` in the product of the three `Z` blocks through `S`;
* `piW3_act_tbZ_lt`, `piW3_act_tbZ_four`: the weights of `u(X) b - b`: nothing below weight four,
  and `X_1(b) + X_2(b) + X_3(b)` in weight four ("Subtract its coboundary. It is Levi- and
  `C`-fixed, has weight three, and removes exactly `F`", `tensor:omega-cubic-cohomology`).

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section Coord

variable {K : Type} [Field K] {m : ℕ} {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))

/-- The coordinate `(k, l; t)` of the product of blocks `A ⊗ A ⊗ Z`. -/
noncomputable def Φ₁₂Z (k l : Fin m) (t : Fin 2) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upZ e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj l ∘ₗ upZ e₂)
      (LinearMap.proj t ∘ₗ miZ e₃))

/-- The coordinate `(k, l; t)` of the product of blocks `A ⊗ Z ⊗ A`. -/
noncomputable def Φ₁₃Z (k l : Fin m) (t : Fin 2) : V₁ ⊗[K] (V₂ ⊗[K] V₃) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj k ∘ₗ upZ e₁)
    ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj t ∘ₗ miZ e₂)
      (LinearMap.proj l ∘ₗ upZ e₃))

theorem Φ₁₂Z_tmul (k l : Fin m) (t : Fin 2) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    Φ₁₂Z e₁ e₂ e₃ k l t (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = upZ e₁ v₁ k * (upZ e₂ v₂ l * miZ e₃ v₃ t) := by
  simp [Φ₁₂Z]

theorem Φ₁₃Z_tmul (k l : Fin m) (t : Fin 2) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    Φ₁₃Z e₁ e₂ e₃ k l t (v₁ ⊗ₜ (v₂ ⊗ₜ v₃)) = upZ e₁ v₁ k * (miZ e₂ v₂ t * upZ e₃ v₃ l) := by
  simp [Φ₁₃Z]

theorem Φ₁₂Z_Qb3 (k l : Fin m) (t : Fin 2) (β : Fin 3 × Fin 3 × Fin 3)
    (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₂Z e₁ e₂ e₃ k l t (Qb3 e₁ e₂ e₃ β w) = if β = (2, 2, 1) then Φ₁₂Z e₁ e₂ e₃ k l t w else 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      obtain ⟨c₁, c₂, c₃⟩ := β
      simp only [Qb3, TensorProduct.map_tmul, Φ₁₂Z_tmul, upZ_bq3, miZ_bq3, Prod.mk.injEq]
      by_cases h1 : c₁ = 2 <;> by_cases h2 : c₂ = 2 <;> by_cases h3 : c₃ = 1 <;> simp [h1, h2, h3]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
      split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp

theorem Φ₁₃Z_Qb3 (k l : Fin m) (t : Fin 2) (β : Fin 3 × Fin 3 × Fin 3)
    (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₃Z e₁ e₂ e₃ k l t (Qb3 e₁ e₂ e₃ β w) = if β = (2, 1, 2) then Φ₁₃Z e₁ e₂ e₃ k l t w else 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul v x =>
    induction x using TensorProduct.inductionOn with
    | tmul v₂ v₃ =>
      obtain ⟨c₁, c₂, c₃⟩ := β
      simp only [Qb3, TensorProduct.map_tmul, Φ₁₃Z_tmul, upZ_bq3, miZ_bq3, Prod.mk.injEq]
      by_cases h1 : c₁ = 2 <;> by_cases h2 : c₂ = 1 <;> by_cases h3 : c₃ = 2 <;> simp [h1, h2, h3]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
      split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> simp

/-- `Φ₁₂Z` sees only weight five. -/
theorem Φ₁₂Z_piW3 (k l : Fin m) (t : Fin 2) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₂Z e₁ e₂ e₃ k l t (piW3 e₁ e₂ e₃ 5 w) = Φ₁₂Z e₁ e₂ e₃ k l t w := by
  rw [piW3_apply, map_sum]
  rw [Finset.sum_eq_single (2, 2, 1)]
  · simp [wt3_mk, Φ₁₂Z_Qb3]
  · intro β _ hβ
    split_ifs <;> simp [Φ₁₂Z_Qb3, hβ]
  · simp

/-- `Φ₁₃Z` sees only weight five. -/
theorem Φ₁₃Z_piW3 (k l : Fin m) (t : Fin 2) (w : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    Φ₁₃Z e₁ e₂ e₃ k l t (piW3 e₁ e₂ e₃ 5 w) = Φ₁₃Z e₁ e₂ e₃ k l t w := by
  rw [piW3_apply, map_sum]
  rw [Finset.sum_eq_single (2, 1, 2)]
  · simp [wt3_mk, Φ₁₃Z_Qb3]
  · intro β _ hβ
    split_ifs <;> simp [Φ₁₃Z_Qb3, hβ]
  · simp

variable {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂} {f₃ : V₃ →ₗ[K] V₃}
  {M₁ M₂ M₃ : Matrix (Fin m) (Fin 2) K}
  (h₁ : IsRQZ e₁ f₁ M₁) (h₂ : IsRQZ e₂ f₂ M₂) (h₃ : IsRQZ e₃ f₃ M₃)
include h₁ h₂ h₃

theorem Φ₁₂Z_act (k l : Fin m) (t : Fin 2) (Y₁ Y₂ Y₃ : Matrix (Fin m) (Fin 2) K) (c₁ c₂ c₃ : Cf K) :
    Φ₁₂Z e₁ e₂ e₃ k l t (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (ιZ₁ e₁ e₂ e₃ Y₁ c₁ + ιZ₂ e₁ e₂ e₃ Y₂ c₂ + ιZ₃ e₁ e₂ e₃ Y₃ c₃)) =
      ∑ p₁, ∑ p₂, c₁ p₁ p₂ t * (Y₁ k p₁ * M₂ l p₂) +
        ∑ p₁, ∑ p₂, c₂ p₁ p₂ t * (M₁ k p₁ * Y₂ l p₂) := by
  simp only [ιZ₁, ιZ₂, ιZ₃, map_add, map_sum, map_smul, TensorProduct.map_tmul, rqZ_z h₁,
    rqZ_z h₂, rqZ_z h₃, rqZ_u h₁, rqZ_u h₂, rqZ_u h₃, Φ₁₂Z_tmul, upZ_uZ, upZ_zZ, miZ_uZ,
    miZ_zZ, Pi.add_apply, Pi.zero_apply, mulVec_ev_apply, smul_eq_mul, zero_add, add_zero,
    mul_zero, Finset.sum_const_zero]
  congr 1
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_eq_single t (fun p _ hp => by simp [ev, hp]) (by simp)]
    simp [ev]
  · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_eq_single t (fun p _ hp => by simp [ev, hp]) (by simp)]
    simp [ev]

theorem Φ₁₃Z_act (k l : Fin m) (t : Fin 2) (Y₁ Y₂ Y₃ : Matrix (Fin m) (Fin 2) K) (c₁ c₂ c₃ : Cf K) :
    Φ₁₃Z e₁ e₂ e₃ k l t (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (ιZ₁ e₁ e₂ e₃ Y₁ c₁ + ιZ₂ e₁ e₂ e₃ Y₂ c₂ + ιZ₃ e₁ e₂ e₃ Y₃ c₃)) =
      ∑ p₁, ∑ p₃, c₁ p₁ t p₃ * (Y₁ k p₁ * M₃ l p₃) +
        ∑ p₁, ∑ p₃, c₃ p₁ t p₃ * (M₁ k p₁ * Y₃ l p₃) := by
  simp only [ιZ₁, ιZ₂, ιZ₃, map_add, map_sum, map_smul, TensorProduct.map_tmul, rqZ_z h₁,
    rqZ_z h₂, rqZ_z h₃, rqZ_u h₁, rqZ_u h₂, rqZ_u h₃, Φ₁₃Z_tmul, upZ_uZ, upZ_zZ, miZ_uZ,
    miZ_zZ, Pi.add_apply, Pi.zero_apply, mulVec_ev_apply, smul_eq_mul, zero_add, add_zero,
    mul_zero, zero_mul, Finset.sum_const_zero]
  congr 1
  · refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single t (fun p _ hp => by simp [ev, hp]) (by simp)]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    simp [ev]
  · refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single t (fun p _ hp => by simp [ev, hp]) (by simp)]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    simp [ev]


theorem act_zzz (z₁ z₂ z₃ : Fin 2 → K) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃)) -
      zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃) =
    (uZ e₁ (M₁ *ᵥ z₁) ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃) + zZ e₁ z₁ ⊗ₜ (uZ e₂ (M₂ *ᵥ z₂) ⊗ₜ zZ e₃ z₃) +
      zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ uZ e₃ (M₃ *ᵥ z₃))) +
    (uZ e₁ (M₁ *ᵥ z₁) ⊗ₜ (uZ e₂ (M₂ *ᵥ z₂) ⊗ₜ zZ e₃ z₃) +
      uZ e₁ (M₁ *ᵥ z₁) ⊗ₜ (zZ e₂ z₂ ⊗ₜ uZ e₃ (M₃ *ᵥ z₃)) +
      zZ e₁ z₁ ⊗ₜ (uZ e₂ (M₂ *ᵥ z₂) ⊗ₜ uZ e₃ (M₃ *ᵥ z₃))) +
    uZ e₁ (M₁ *ᵥ z₁) ⊗ₜ (uZ e₂ (M₂ *ᵥ z₂) ⊗ₜ uZ e₃ (M₃ *ᵥ z₃)) := by
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, rqZ_z h₁, rqZ_z h₂, rqZ_z h₃]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

theorem piW3_act_zzz_lt (z₁ z₂ z₃ : Fin 2 → K) (d : ℕ) (hd : d < 4) :
    piW3 e₁ e₂ e₃ d (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃)) - zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃)) = 0 := by
  rw [act_zzz e₁ e₂ e₃ h₁ h₂ h₃]
  simp only [map_add]
  rw [piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_zZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_uZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_zZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_uZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_zZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_uZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_uZ e₂ _) (bq3_uZ e₃ _)]
  simp only [Fin.isValue, Fin.val_two, Fin.val_one]
  simp [show 2 + 1 + 1 ≠ d by omega, show 2 + 2 + 1 ≠ d by omega,
    show 2 + 2 + 2 ≠ d by omega]

theorem piW3_act_zzz_four (z₁ z₂ z₃ : Fin 2 → K) :
    piW3 e₁ e₂ e₃ 4 (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
      (zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃)) - zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃)) =
    uZ e₁ (M₁ *ᵥ z₁) ⊗ₜ (zZ e₂ z₂ ⊗ₜ zZ e₃ z₃) + zZ e₁ z₁ ⊗ₜ (uZ e₂ (M₂ *ᵥ z₂) ⊗ₜ zZ e₃ z₃) +
      zZ e₁ z₁ ⊗ₜ (zZ e₂ z₂ ⊗ₜ uZ e₃ (M₃ *ᵥ z₃)) := by
  rw [act_zzz e₁ e₂ e₃ h₁ h₂ h₃]
  simp only [map_add]
  rw [piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_zZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_uZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_zZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_uZ e₂ _) (bq3_zZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_zZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_zZ e₁ _) (bq3_uZ e₂ _) (bq3_uZ e₃ _),
    piW3_blk e₁ e₂ e₃ (bq3_uZ e₁ _) (bq3_uZ e₂ _) (bq3_uZ e₃ _)]
  simp only [Fin.isValue, Fin.val_two, Fin.val_one]
  simp

omit h₁ h₂ h₃ in
theorem act_tbZ_eq (c : Cf K) :
    TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (tbZ e₁ e₂ e₃ c) - tbZ e₁ e₂ e₃ c =
      ∑ p₁, ∑ p₂, ∑ p₃, c p₁ p₂ p₃ • (TensorProduct.map f₁ (TensorProduct.map f₂ f₃)
        (zZ e₁ (ev p₁) ⊗ₜ (zZ e₂ (ev p₂) ⊗ₜ zZ e₃ (ev p₃))) -
          zZ e₁ (ev p₁) ⊗ₜ (zZ e₂ (ev p₂) ⊗ₜ zZ e₃ (ev p₃))) := by
  simp only [tbZ, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]

/-- **The weights of `u(X) b - b`** (`tensor:omega-cubic-cohomology`): nothing below weight four. -/
theorem piW3_act_tbZ_lt (c : Cf K) (d : ℕ) (hd : d < 4) :
    piW3 e₁ e₂ e₃ d (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (tbZ e₁ e₂ e₃ c) -
      tbZ e₁ e₂ e₃ c) = 0 := by
  rw [act_tbZ_eq]
  simp only [map_sum, map_smul, piW3_act_zzz_lt e₁ e₂ e₃ h₁ h₂ h₃ _ _ _ d hd, smul_zero,
    Finset.sum_const_zero]

/-- **The weight-four part of `u(X) b - b`** (`tensor:omega-cubic-cohomology`): `X_1(b) + X_2(b) + X_3(b)`. -/
theorem piW3_act_tbZ_four (c : Cf K) :
    piW3 e₁ e₂ e₃ 4 (TensorProduct.map f₁ (TensorProduct.map f₂ f₃) (tbZ e₁ e₂ e₃ c) -
      tbZ e₁ e₂ e₃ c) = ιZ₁ e₁ e₂ e₃ M₁ c + ιZ₂ e₁ e₂ e₃ M₂ c + ιZ₃ e₁ e₂ e₃ M₃ c := by
  rw [act_tbZ_eq]
  simp only [map_sum, map_smul, piW3_act_zzz_four e₁ e₂ e₃ h₁ h₂ h₃, ιZ₁, ιZ₂, ιZ₃, smul_add,
    Finset.sum_add_distrib]

end Coord

section Comm

variable {K : Type} [Field K] [CharP K 2] {m : ℕ} {V₁ V₂ V₃ : Type} [AddCommGroup V₁]
  [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
  (e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))
  (e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K)))

theorem mtw_single (a : ℕ) (p : Fin m) (q : Fin 2) :
    mtw a (Matrix.single p q (1 : K) : Matrix (Fin m) (Fin 2) K) = Matrix.single p q 1 := by
  ext i j
  simp only [mtw, Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **The commutation identity forces one common tensor** (`tensor:omega-cubic-cohomology`). -/
theorem bs_eq (hm : 2 ≤ m) (a₁ a₂ a₃ : ℕ) (f₁ : Matrix (Fin m) (Fin 2) K → V₁ →ₗ[K] V₁)
    (f₂ : Matrix (Fin m) (Fin 2) K → V₂ →ₗ[K] V₂) (f₃ : Matrix (Fin m) (Fin 2) K → V₃ →ₗ[K] V₃)
    (hf₁ : ∀ X, IsRQZ e₁ (f₁ X) (mtw a₁ X)) (hf₂ : ∀ X, IsRQZ e₂ (f₂ X) (mtw a₂ X))
    (hf₃ : ∀ X, IsRQZ e₃ (f₃ X) (mtw a₃ X)) (c₁ c₂ c₃ : Cf K)
    (h12 : ∀ X Y k l t, Φ₁₂Z e₁ e₂ e₃ k l t (TensorProduct.map (f₁ X)
        (TensorProduct.map (f₂ X) (f₃ X)) (ιZ₁ e₁ e₂ e₃ (mtw a₁ Y) c₁ +
          ιZ₂ e₁ e₂ e₃ (mtw a₂ Y) c₂ + ιZ₃ e₁ e₂ e₃ (mtw a₃ Y) c₃)) =
      Φ₁₂Z e₁ e₂ e₃ k l t (TensorProduct.map (f₁ Y) (TensorProduct.map (f₂ Y) (f₃ Y))
        (ιZ₁ e₁ e₂ e₃ (mtw a₁ X) c₁ + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) c₂ + ιZ₃ e₁ e₂ e₃ (mtw a₃ X) c₃)))
    (h13 : ∀ X Y k l t, Φ₁₃Z e₁ e₂ e₃ k l t (TensorProduct.map (f₁ X)
        (TensorProduct.map (f₂ X) (f₃ X)) (ιZ₁ e₁ e₂ e₃ (mtw a₁ Y) c₁ +
          ιZ₂ e₁ e₂ e₃ (mtw a₂ Y) c₂ + ιZ₃ e₁ e₂ e₃ (mtw a₃ Y) c₃)) =
      Φ₁₃Z e₁ e₂ e₃ k l t (TensorProduct.map (f₁ Y) (TensorProduct.map (f₂ Y) (f₃ Y))
        (ιZ₁ e₁ e₂ e₃ (mtw a₁ X) c₁ + ιZ₂ e₁ e₂ e₃ (mtw a₂ X) c₂ + ιZ₃ e₁ e₂ e₃ (mtw a₃ X) c₃))) :
    c₂ = c₁ ∧ c₃ = c₁ := by
  classical
  set i : Fin m := ⟨0, by omega⟩
  set j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hji : j ≠ i := Ne.symm hij
  refine ⟨funext fun q' => funext fun q => funext fun t => ?_,
    funext fun q' => funext fun t => funext fun q => ?_⟩
  · have e := h12 (Matrix.single i q 1) (Matrix.single j q' 1) j i t
    rw [Φ₁₂Z_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _), Φ₁₂Z_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _)] at e
    simp only [mtw_single, Matrix.single_apply] at e
    simp [hij, hji] at e
    exact e.symm
  · have e := h13 (Matrix.single i q 1) (Matrix.single j q' 1) j i t
    rw [Φ₁₃Z_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _), Φ₁₃Z_act e₁ e₂ e₃ (hf₁ _) (hf₂ _) (hf₃ _)] at e
    simp only [mtw_single, Matrix.single_apply] at e
    simp [hij, hji] at e
    exact e.symm

end Comm

section Levi

variable {K : Type} [Field K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}
  {S : Type} [CommGroup S] {ν : S →* GL (Fin 2) K} {V V₁ V₂ V₃ : Type} [AddCommGroup V]
  [Module K V] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃]
  [Module K V₃]

theorem zZ_blk {ρ : Representation K (L₀ × S) V} {e} {a b : ℕ} (h : IsBlockZ L₀ ν ρ e a b)
    (g : L₀ × S) (z : Fin 2 → K) : ρ g (zZ e z) = zZ e (tw a (ν g.2) *ᵥ z) := by
  apply e.injective
  rw [h g (zZ e z)]
  simp [zZ, Representation.prod]
  rfl

omit [CharP K 2] in
theorem sum6_swap {M : Type} [AddCommMonoid M]
    (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → M) :
    ∑ p₁, ∑ p₂, ∑ p₃, ∑ q₁, ∑ q₂, ∑ q₃, F p₁ p₂ p₃ q₁ q₂ q₃ =
      ∑ q₁, ∑ q₂, ∑ q₃, ∑ p₁, ∑ p₂, ∑ p₃, F p₁ p₂ p₃ q₁ q₂ q₃ := by
  simp only [Fin.sum_univ_two]
  abel

omit [CharP K 2] in
theorem tmul3_mulVec (f₁ : (Fin 2 → K) →ₗ[K] V₁) (f₂ : (Fin 2 → K) →ₗ[K] V₂)
    (f₃ : (Fin 2 → K) →ₗ[K] V₃) (T₁ T₂ T₃ : Matrix (Fin 2) (Fin 2) K) (p₁ p₂ p₃ : Fin 2) :
    f₁ (T₁ *ᵥ ev p₁) ⊗ₜ[K] (f₂ (T₂ *ᵥ ev p₂) ⊗ₜ[K] f₃ (T₃ *ᵥ ev p₃)) =
      ∑ q₁, ∑ q₂, ∑ q₃, (T₁ q₁ p₁ * (T₂ q₂ p₂ * T₃ q₃ p₃)) •
        (f₁ (ev q₁) ⊗ₜ[K] (f₂ (ev q₂) ⊗ₜ[K] f₃ (ev q₃))) := by
  rw [tmul3_expand]
  simp only [mulVec_ev_apply]

variable {ρ₁ : Representation K (L₀ × S) V₁} {ρ₂ : Representation K (L₀ × S) V₂}
  {ρ₃ : Representation K (L₀ × S) V₃} {e₁ : V₁ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₂ : V₂ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {e₃ : V₃ ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}

/-- **The Levi on `b` in the product of the three `Z` blocks** acts through `S`. -/
theorem tbZ_levi (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (g : L₀ × S) (c : Cf K) :
    tp ρ₁ (tp ρ₂ ρ₃) g (tbZ e₁ e₂ e₃ c) =
      tbZ e₁ e₂ e₃ (sactC (tw a₁ (ν g.2)) (tw a₂ (ν g.2)) (tw a₃ (ν g.2)) c) := by
  simp only [tbZ, map_sum, map_smul, tp_apply, TensorProduct.map_tmul, zZ_blk h₁, zZ_blk h₂,
    zZ_blk h₃]
  simp only [tmul3_mulVec, Finset.smul_sum, smul_smul, sactC, Finset.sum_smul]
  rw [sum6_swap]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
    Finset.sum_congr rfl fun q₃ _ => Finset.sum_congr rfl fun p₁ _ =>
      Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
  congr 1
  ring

end Levi

end GroupIso.W6CubH1
