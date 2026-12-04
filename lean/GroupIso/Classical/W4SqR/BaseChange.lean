import GroupIso.Classical.W4SqR.LeviBlocks

/-!
# Scalar extension of operators on `Mat(n, K)`

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.sp_square_commutant_le_of_cited` (`family:sp-square`: "Centralizers commute with scalar extension"). For a field extension `F ⊇ K`:

* `bcE T`: the `F`-linear operator on `Mat(n, F)` agreeing with `T` on the matrix units
  (a copy of `GroupIso.Classical.bcEnd`, which lives downstream); it is additive, `K`-semilinear,
  multiplicative (`bcE_mul`), sends `X ↦ P X Rᵀ` to the same with `P`, `R` mapped, and the transpose
  to the transpose.
* `mem_of_bcE_mem_span` (descent): an operator over `K` whose scalar extension lies in the `F`-span
  of the scalar extensions of a `K`-subspace lies in that subspace.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section BC

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Scalar extension of an operator on `Mat(n, K)`. -/
noncomputable def bcE (T : Module.End K (Matrix (Fin n) (Fin n) K)) :
    Module.End F (Matrix (Fin n) (Fin n) F) where
  toFun X := ∑ i, ∑ j, X i j • (T (Matrix.single i j 1)).map (algebraMap K F)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

theorem endF_ext' {φ ψ : Module.End F (Matrix (Fin n) (Fin n) F)}
    (h : ∀ i j, φ (Matrix.single i j 1) = ψ (Matrix.single i j 1)) : φ = ψ := by
  refine LinearMap.ext fun X => ?_
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : F) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, h]

theorem bcE_single (T : Module.End K (Matrix (Fin n) (Fin n) K)) (i j : Fin n) :
    bcE (F := F) T (Matrix.single i j 1) = (T (Matrix.single i j 1)).map (algebraMap K F) := by
  simp only [bcE, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => by
      rw [Matrix.single_apply_of_row_ne (Ne.symm hk), zero_smul]) (by simp),
    Finset.sum_eq_single j (fun l _ hl => by rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hl),
      zero_smul]) (by simp), Matrix.single_apply_same, one_smul]

/-- `bcE T (Y_F) = (T Y)_F`. -/
theorem bcE_map (T : Module.End K (Matrix (Fin n) (Fin n) K)) (Y : Matrix (Fin n) (Fin n) K) :
    bcE (F := F) T (Y.map (algebraMap K F)) = (T Y).map (algebraMap K F) := by
  have hY : Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    simp [Matrix.smul_single]
  conv_rhs => rw [hY]
  simp only [map_sum, map_smul]
  ext k l
  simp [bcE, Matrix.sum_apply, Matrix.smul_apply]
  simp only [Algebra.smul_def]

theorem bcE_add (T T' : Module.End K (Matrix (Fin n) (Fin n) K)) :
    bcE (F := F) (T + T') = bcE T + bcE T' :=
  endF_ext' fun i j => by
    rw [LinearMap.add_apply, bcE_single, bcE_single, bcE_single, LinearMap.add_apply,
      Matrix.map_add _ (map_add _)]

theorem bcE_one : bcE (F := F) (1 : Module.End K (Matrix (Fin n) (Fin n) K)) = 1 :=
  endF_ext' fun i j => by simp [bcE_single]

theorem bcE_mul (T T' : Module.End K (Matrix (Fin n) (Fin n) K)) :
    bcE (F := F) (T * T') = bcE T * bcE T' :=
  endF_ext' fun i j => by
    rw [mul_apply_eq_comp, bcE_single, bcE_single, bcE_map, mul_apply_eq_comp]

theorem bcE_biMap (P R : Matrix (Fin n) (Fin n) K) :
    bcE (F := F) (biMap P R) = biMap (P.map (algebraMap K F)) (R.map (algebraMap K F)) :=
  endF_ext' fun i j => by
    rw [bcE_single, biMap_apply, biMap_apply, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map, Matrix.map_single, map_one]

theorem bcE_transpose :
    bcE (F := F) (Cited.transposeEnd : Module.End K (Matrix (Fin n) (Fin n) K)) =
      Cited.transposeEnd :=
  endF_ext' fun i j => by
    rw [bcE_single]
    show (Matrix.single i j (1 : K))ᵀ.map (algebraMap K F) = (Matrix.single i j (1 : F))ᵀ
    rw [Matrix.transpose_map, Matrix.map_single, map_one]

/-- The entry `X ↦ X_ij`. -/
def entryL (i j : Fin n) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates of an operator: `T = Σ T(E_ij)_kl · (X ↦ X_ij E_kl)`. -/
theorem end_eq_sum (T : Module.End K (Matrix (Fin n) (Fin n) K)) :
    T = ∑ i, ∑ j, ∑ k, ∑ l, T (Matrix.single i j 1) k l •
      ((LinearMap.toSpanSingleton K _ (Matrix.single k l 1)).comp (entryL i j)) := by
  refine LinearMap.ext fun X => ?_
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : K) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Matrix.matrix_eq_sum_single (T (Matrix.single i j 1))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Matrix.single k l (T (Matrix.single i j 1) k l) =
    T (Matrix.single i j 1) k l • Matrix.single k l (1 : K) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], smul_smul, smul_smul, mul_comm]
  rfl

/-- **Descent.** If the scalar extension of `a` lies in the `F`-span of the scalar extensions of
the elements of a `K`-subspace `Wk`, then `a ∈ Wk`. -/
theorem mem_of_bcE_mem_span (Wk : Submodule K (Module.End K (Matrix (Fin n) (Fin n) K)))
    (a : Module.End K (Matrix (Fin n) (Fin n) K))
    (ha : bcE (F := F) a ∈ Submodule.span F
      (bcE (F := F) '' (Wk : Set (Module.End K (Matrix (Fin n) (Fin n) K))))) : a ∈ Wk := by
  by_contra haW
  obtain ⟨φ, hφa, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem haW inferInstance
  have hφW' : ∀ T ∈ Wk, φ T = 0 := by
    intro T hT
    have : φ T ∈ Wk.map φ := ⟨T, hT, rfl⟩
    rw [hφW] at this
    exact (Submodule.mem_bot K).1 this
  -- the coefficients of `φ`
  set c : Fin n → Fin n → Fin n → Fin n → K := fun i j k l =>
    φ ((LinearMap.toSpanSingleton K _ (Matrix.single k l 1)).comp (entryL i j))
  have hφ : ∀ T, φ T = ∑ i, ∑ j, ∑ k, ∑ l, T (Matrix.single i j 1) k l * c i j k l := by
    intro T
    conv_lhs => rw [end_eq_sum T]
    simp only [map_sum, map_smul, smul_eq_mul, c]
  -- the extended functional
  set ψ : Module.End F (Matrix (Fin n) (Fin n) F) →ₗ[F] F :=
    { toFun := fun T' => ∑ i, ∑ j, ∑ k, ∑ l, T' (Matrix.single i j 1) k l *
        algebraMap K F (c i j k l)
      map_add' := fun S T => by
        simp only [LinearMap.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s T => by
        simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc] }
  have hψ : ∀ T, ψ (bcE T) = algebraMap K F (φ T) := by
    intro T
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, bcE_single, Matrix.map_apply, hφ, map_sum,
      map_mul]
  have hψ0 : ∀ y ∈ Submodule.span F
      (bcE (F := F) '' (Wk : Set (Module.End K (Matrix (Fin n) (Fin n) K)))), ψ y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T, hT, rfl⟩ := hx
      rw [hψ, hφW' T hT, map_zero]
    | zero => exact map_zero ψ
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul s x _ hx => rw [map_smul, hx, smul_zero]
  have := hψ0 _ ha
  rw [hψ, map_eq_zero_iff _ (algebraMap K F).injective] at this
  exact hφa this

end BC

end GroupIso.W4SqR
