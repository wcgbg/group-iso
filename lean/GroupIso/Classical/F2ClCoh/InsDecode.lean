import GroupIso.Classical.F2ClCoh.InsAlg

/-!
# Decoding the insertion columns and the maps `κ_{i,η} ∘ f`

Part of the algorithmic clause of `tensor:insertion-support` (iii) (`tensor:insertion-support`): the
columns `col1`, `col2`, `col3` (`InsAlg.lean`) are the Kronecker coordinates of the insertions
`κ_{i,η}(e_x)` (`decVec_col1`, `decVec_col2`, `decVec_col3`), and `kap1`, `kap2`, `kap3` are the
matrices of `κ_{i,η} ∘ f` (`kap1_decode`, `kap2_decode`, `kap3_decode`), in the forms used by
`tensor_insertion_support` (iii).

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open GroupIso.FqLA GroupIso.MTC.Alg Matrix GroupIso.Classical
open scoped TensorProduct

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {n₁ n₂ n₃ : ℕ}

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem decVec_fpf {a b : ℕ} (η : FVec) (i : Fin a) (j : Fin b) :
    decVec F.dec (a * b) η (finProdFinEquiv (i, j)) = F.dec (η.getD (j + b * i) []) := by
  rw [decVec, fpf_val]

theorem getD_range_fpf {α : Type*} {a b : ℕ} (g : ℕ → α) (d : α) (i : Fin a) (j : Fin b) :
    ((List.range (a * b)).map g).getD (finProdFinEquiv (i, j) : Fin (a * b)) d =
      g (j + b * i) := by
  rw [getD_map_range _ _ _ (finProdFinEquiv (i, j)).2, fpf_val]

theorem div_fpf {a b : ℕ} (i : Fin a) (j : Fin b) : ((j : ℕ) + b * i) / b = i := by
  rw [← fpf_val, fpf_div]

theorem mod_fpf {a b : ℕ} (i : Fin a) (j : Fin b) : ((j : ℕ) + b * i) % b = j := by
  rw [← fpf_val, fpf_mod]

/-- The column `col1 η x` is `e_x ⊗ η`. -/
theorem decVec_col1 (η : FVec) (x : Fin n₁) :
    decVec F.dec (n₁ * (n₂ * n₃)) (col1 n₁ n₂ n₃ η x) =
      (kronE3 n₁ n₂ n₃).symm (Pi.single x 1 ⊗ₜ kronE n₂ n₃ (decVec F.dec (n₂ * n₃) η)) := by
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  rw [kronE3_symm_tmul, LinearEquiv.symm_apply_apply, decVec, col1, getD_range_fpf,
    div_fpf, mod_fpf, dec_ite]
  by_cases h : a = x
  · subst h; simp [decVec]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (Fin.ext h'))), Pi.single_eq_of_ne h, zero_mul]

/-- The column `col2 η y` is `κ₂(η ⊗ e_y)`. -/
theorem decVec_col2 (η : FVec) (y : Fin n₂) :
    decVec F.dec (n₁ * (n₂ * n₃)) (col2 n₁ n₂ n₃ η y) =
      (kronE3 n₁ n₂ n₃).symm (kappa₂ (kronE n₁ n₃ (decVec F.dec (n₁ * n₃) η) ⊗ₜ Pi.single y 1)) := by
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  obtain ⟨b, c, rfl⟩ := eq_finProd bc
  rw [kronE3_symm_kappa₂, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [decVec, col2, getD_range_fpf, mod_fpf, div_fpf, fpf_div, fpf_mod]
  rw [decVec_fpf, dec_ite]
  by_cases h : b = y
  · subst h; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (Fin.ext h'))), Pi.single_eq_of_ne h, mul_zero]

/-- The column `col3 η z` is `κ₃(η ⊗ e_z)`. -/
theorem decVec_col3 (η : FVec) (z : Fin n₃) :
    decVec F.dec (n₁ * (n₂ * n₃)) (col3 n₁ n₂ n₃ η z) =
      (kronE3 n₁ n₂ n₃).symm (kappa₃ (kronE n₁ n₂ (decVec F.dec (n₁ * n₂) η) ⊗ₜ Pi.single z 1)) := by
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  obtain ⟨b, c, rfl⟩ := eq_finProd bc
  rw [kronE3_symm_kappa₃, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [decVec, col3, getD_range_fpf, mod_fpf, div_fpf, fpf_div, fpf_mod]
  rw [decVec_fpf, dec_ite]
  by_cases h : c = z
  · subst h; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (Fin.ext h'))), Pi.single_eq_of_ne h, mul_zero]

theorem homE_apply_fpf {c d : ℕ} (f : Fin (c * d) → F.K) (z : Fin d → F.K) (i : Fin c) :
    homE c d f z i = ∑ u, f (finProdFinEquiv (i, u)) * z u := by
  rw [homE_apply, Matrix.toLin'_apply]
  rfl

theorem decMat_mulVec_fpf {w : ℕ} (M : FMat) (z : Fin w → F.K)
    (s : Fin (n₁ * (n₂ * n₃))) :
    (decMat F.dec (n₁ * (n₂ * n₃)) w M *ᵥ z) s = ∑ u : Fin w, F.dec ((M.getD s.1 []).getD u.1 []) * z u :=
  rfl

theorem comp_eq_of_symm {w : ℕ} {M : FMat}
    {ψ : (Fin w → F.K) →ₗ[F.K] (Fin n₁ → F.K) ⊗[F.K] ((Fin n₂ → F.K) ⊗[F.K] (Fin n₃ → F.K))}
    (h : ∀ z, decMat F.dec (n₁ * (n₂ * n₃)) w M *ᵥ z = (kronE3 n₁ n₂ n₃).symm (ψ z)) :
    (kronE3 n₁ n₂ n₃).toLinearMap ∘ₗ Matrix.toLin' (decMat F.dec (n₁ * (n₂ * n₃)) w M) = ψ := by
  refine LinearMap.ext fun z => ?_
  show (kronE3 n₁ n₂ n₃) (Matrix.toLin' (decMat F.dec (n₁ * (n₂ * n₃)) w M) z) = ψ z
  rw [Matrix.toLin'_apply, h, LinearEquiv.apply_symm_apply]

/-- **`kap1 η f` is `κ_{1,η} ∘ f`.** -/
theorem kap1_decode (hF : F.Valid) {w : ℕ} (η f : FVec) :
    (kronE3 n₁ n₂ n₃).toLinearMap ∘ₗ
        Matrix.toLin' (decMat F.dec (n₁ * (n₂ * n₃)) w (kap1 F n₁ n₂ n₃ w η f)) =
      (TensorProduct.mk F.K _ _).flip (kronE n₂ n₃ (decVec F.dec (n₂ * n₃) η)) ∘ₗ
        homE n₁ w (decVec F.dec (n₁ * w) f) := by
  refine comp_eq_of_symm fun z => ?_
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [kronE3_symm_tmul, LinearEquiv.symm_apply_apply, homE_apply_fpf, decMat_mulVec_fpf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [kap1, getD_range_fpf, getD_map_range _ _ _ u.2, dec_mulE hF, div_fpf, mod_fpf,
    decVec_fpf, decVec]
  ring

/-- **`kap2 η f` is `κ_{2,η} ∘ f`.** -/
theorem kap2_decode (hF : F.Valid) {w : ℕ} (η f : FVec) :
    (kronE3 n₁ n₂ n₃).toLinearMap ∘ₗ
        Matrix.toLin' (decMat F.dec (n₁ * (n₂ * n₃)) w (kap2 F n₁ n₂ n₃ w η f)) =
      kappa₂ ∘ₗ (TensorProduct.mk F.K _ _ (kronE n₁ n₃ (decVec F.dec (n₁ * n₃) η))) ∘ₗ
        homE n₂ w (decVec F.dec (n₂ * w) f) := by
  refine comp_eq_of_symm fun z => ?_
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  obtain ⟨b, c, rfl⟩ := eq_finProd bc
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
  rw [kronE3_symm_kappa₂, LinearEquiv.symm_apply_apply, homE_apply_fpf, decMat_mulVec_fpf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [kap2, getD_range_fpf, getD_map_range _ _ _ u.2, dec_mulE hF, mod_fpf, div_fpf,
    fpf_div, fpf_mod, decVec_fpf, decVec_fpf]
  ring

/-- **`kap3 η f` is `κ_{3,η} ∘ f`.** -/
theorem kap3_decode (hF : F.Valid) {w : ℕ} (η f : FVec) :
    (kronE3 n₁ n₂ n₃).toLinearMap ∘ₗ
        Matrix.toLin' (decMat F.dec (n₁ * (n₂ * n₃)) w (kap3 F n₁ n₂ n₃ w η f)) =
      kappa₃ ∘ₗ (TensorProduct.mk F.K _ _ (kronE n₁ n₂ (decVec F.dec (n₁ * n₂) η))) ∘ₗ
        homE n₃ w (decVec F.dec (n₃ * w) f) := by
  refine comp_eq_of_symm fun z => ?_
  funext s
  obtain ⟨a, bc, rfl⟩ := eq_finProd s
  obtain ⟨b, c, rfl⟩ := eq_finProd bc
  simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
  rw [kronE3_symm_kappa₃, LinearEquiv.symm_apply_apply, homE_apply_fpf, decMat_mulVec_fpf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [kap3, getD_range_fpf, getD_map_range _ _ _ u.2, dec_mulE hF, mod_fpf, div_fpf,
    fpf_div, fpf_mod, decVec_fpf, decVec_fpf]
  ring

end GroupIso.F2ClCoh
