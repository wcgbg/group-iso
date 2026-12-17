import GroupIso.Classical.Comparison
import GroupIso.Classical.P6bDerTr.TensorDual
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Maps between short tensor products

Appendix C.2, the Hom calculations (`family:general-linear-cohomology-intertwining-maps`):

* **`family:finite-tensor-maps`**: `family_finite_tensor_maps`, proved. Tensor products are
  `PiTensorProduct`s of twisted natural modules (`twistTensorAct`); the matching permutations act
  by `PiTensorProduct.reindex`. The coordinate proof of `family:finite-tensor-maps` is followed:
  - the value on `e_1 ⊗ ⋯ ⊗ e_r` (`baseTensor`) determines an `SL_n(K)`-map
    (`eq_zero_of_baseTensor`): signed permutation matrices reach every word with distinct indices,
    and transvections reach the words with repeated indices;
  - transvections with coefficient `1` (which every twist fixes) show that each word of the value
    uses every input index exactly once (`coeff_lt`, `coeff_key`, `coeff_perm`);
  - diagonal matrices scaling `e_i` by `λ` and a spare vector by `λ⁻¹` match the twists
    (`coeff_twist`, `mod_eq_of_frob_eq`);
  - the matching permutations are linearly independent (`reindex_linearIndependent`) and
    equivariant (`reindex_twistTensorAct`, `span_reindex_equivariant`).
* **`family:finite-gl`**, the Hom assertions (ii) and (iii): `family_finite_gl_hom`, the case
  `F = K` of `family_finite_tensor_maps`. The cohomology assertions are `family_finite_gl`
  (`Comparison.lean`).
* **`family:parabolic-hom`**: `family_parabolic_hom`, proved. The matrix models
  `E ⊗ E ≅ Mat_m(F)` (`matTensor`) and `E ≅ ⨂_{k<1} E` (`vecTensor`) transport
  `family:finite-tensor-maps` to `mat_hom_classify`, `mat_vec_hom_zero`, `vec_mat_hom_zero`; moving
  dual target factors to the source by tensor duality gives `dual_left_hom_zero`,
  `dual_right_hom_zero`, `dual_both_hom_zero`. With them the tensor targets (1)
  (`parabolic_alt_iff`, `parabolic_gamma_iff`), the dual targets (2) (`parabolic_hom_dual_targets`),
  the vector targets (3) (`parabolic_alt_vec`, `parabolic_gamma_vec`) and the dual `Sym²` target (5)
  (`parabolic_hom_dual_sym`) are proved, and so is the characteristic-2 `Sym²` target (4)
  (`parabolic_hom_sym_target`, the divided-square calculation).
* Moving dual positions across Hom for the invariants of a mixed tensor module in Kronecker
  coordinates (`glTensor_H0Zero_of_hom_zero`, used by `tensor:gl-cohomology` (i)), proved
  (`P6bDerTr/TensorDual.lean`).
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

/-! ## `family:finite-tensor-maps` -/

section TensorMaps

variable (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K p]

/-- The action of `g ∈ GL(n, K)` on `⨂_{i < r} E^{[a_i]}`, `E = F ⊗_K K^n`, where the twist
`E^{[a]}` applies the field automorphism `x ↦ x^{p^a}` of `K` to the matrix entries
(`family:finite-tensor-maps`). -/
noncomputable def twistTensorAct (n r : ℕ) (a : Fin r → ℕ) (g : GL (Fin n) K) :
    (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin r, Fin n → F) :=
  PiTensorProduct.map fun i => Matrix.toLin' (glTwistF (K := K) (F := F) p n (a i) g)

end TensorMaps

/-- Frobenius twists that agree modulo `[K : F_p]` are the same field automorphism of `K`, so they
give the same twisted matrices (`family:finite-tensor-maps`). -/
theorem glTwistF_eq_of_mod {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ}
    [Fact p.Prime] [CharP K p] (n a b : ℕ)
    (h : a % Nat.log p (Fintype.card K) = b % Nat.log p (Fintype.card K)) (g : GL (Fin n) K) :
    glTwistF (K := K) (F := F) p n a g = glTwistF p n b g := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K p
  have hf : Nat.log p (Fintype.card K) = m := by rw [hcard, Nat.log_pow hp.one_lt]
  rw [hf] at h
  -- `x ^ p ^ (m * q) = x` on `K`
  have hper : ∀ (x : K) (q : ℕ), x ^ p ^ ((m : ℕ) * q) = x := by
    intro x q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard, FiniteField.pow_card]
  have hred : ∀ (x : K) (c : ℕ), x ^ p ^ c = x ^ p ^ (c % (m : ℕ)) := by
    intro x c
    conv_lhs => rw [← Nat.mod_add_div c m, pow_add, mul_comm, pow_mul, hper]
  have hfrob : iterateFrobenius K p a = iterateFrobenius K p b := by
    ext x
    rw [iterateFrobenius_def, iterateFrobenius_def, hred x a, hred x b, h]
  simp only [glTwistF, twistHom, hfrob]

/-- The permutations of positions matching the twists are equivariant for all of `GL(n, K)`
(`family:finite-tensor-maps`). -/
theorem reindex_twistTensorAct {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ}
    [Fact p.Prime] [CharP K p] {n r t : ℕ} (a : Fin r → ℕ) (b : Fin t → ℕ) (π : Fin r ≃ Fin t)
    (hπ : ∀ i, a i % Nat.log p (Fintype.card K) = b (π i) % Nat.log p (Fintype.card K))
    (g : GL (Fin n) K) :
    (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π).toLinearMap ∘ₗ
        twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ
        (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π).toLinearMap := by
  unfold twistTensorAct
  rw [← PiTensorProduct.map_comp_reindex_eq]
  have hfun : (fun j => Matrix.toLin' (glTwistF (K := K) (F := F) p n (a (π.symm j)) g)) =
      (fun j => Matrix.toLin' (glTwistF (K := K) (F := F) p n (b j) g)) := by
    funext j
    rw [glTwistF_eq_of_mod n (a (π.symm j)) (b j) (by rw [hπ, Equiv.apply_symm_apply])]
  rw [hfun]

/-- The permutations of positions are linearly independent maps when `r ≤ n`: they take distinct
values on the tensor of the distinct coordinate vectors `e_1, …, e_r` (`family:finite-tensor-maps`). -/
theorem reindex_linearIndependent {F : Type} [Field F] {n r t : ℕ} (hrn : r ≤ n)
    (P : (Fin r ≃ Fin t) → Prop) :
    LinearIndependent F (fun π : {π : Fin r ≃ Fin t // P π} =>
      (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π.1).toLinearMap) := by
  classical
  let emb : Fin r ↪ Fin n := Fin.castLEEmb hrn
  let x0 : ⨂[F] _ : Fin r, Fin n → F := PiTensorProduct.tprod F (fun i => Pi.single (emb i) 1)
  let B := Basis.piTensorProduct (fun _ : Fin t => Pi.basisFun F (Fin n))
  let idx : {π : Fin r ≃ Fin t // P π} → (Fin t → Fin n) := fun π j => emb (π.1.symm j)
  have hidx : Function.Injective idx := by
    intro π₁ π₂ h
    apply Subtype.ext
    have h' : π₁.1.symm = π₂.1.symm := by
      ext j
      exact congrArg Fin.val (emb.injective (congrFun h j))
    simpa using congrArg Equiv.symm h'
  apply LinearIndependent.of_comp (LinearMap.applyₗ x0)
  convert B.linearIndependent.comp idx hidx using 1
  funext π
  simp [x0, B, idx, Basis.piTensorProduct_apply, PiTensorProduct.reindex_tprod]


section Helpers

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem glTwistF_apply (n a : ℕ) (g : GL (Fin n) K) (i j : Fin n) :
    glTwistF (K := K) (F := F) p n a g i j =
      algebraMap K F (iterateFrobenius K p a ((g : Matrix (Fin n) (Fin n) K) i j)) := rfl

/-- An element of `SL_n(K)` given by a matrix of determinant one. -/
noncomputable def slOf {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : A.det = 1) : GL (Fin n) K :=
  Matrix.SpecialLinearGroup.toGL ⟨A, h⟩

theorem slOf_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : A.det = 1) : slOf A h ∈ slG K n :=
  MonoidHom.mem_ker.2 (Matrix.SpecialLinearGroup.coeToGL_det _)

@[simp] theorem slOf_coe {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : A.det = 1) :
    ((slOf A h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = A := rfl

theorem det_intMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det = 1) :
    (M.map (Int.castRingHom K)).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

/-- An integer matrix of determinant one, as an element of `SL_n(K)`. -/
noncomputable def slInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det = 1) : GL (Fin n) K :=
  slOf (M.map (Int.castRingHom K)) (det_intMat M h)

theorem slInt_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det = 1) :
    slInt (K := K) M h ∈ slG K n := slOf_mem _ _

/-- Twisting fixes integer matrices. -/
theorem glTwistF_slInt {n : ℕ} (a : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (h : M.det = 1) :
    glTwistF (K := K) (F := F) p n a (slInt M h) = M.map (Int.castRingHom F) := by
  ext i j
  rw [glTwistF_apply]
  simp [slInt]

end Helpers

section Words

variable (F : Type) [Field F]

/-- The word basis `e_{w_1} ⊗ ⋯ ⊗ e_{w_t}` of `⨂_{k<t} F^n`. -/
noncomputable abbrev wordBasis (n t : ℕ) : Module.Basis (Fin t → Fin n) F (⨂[F] _ : Fin t, Fin n → F) :=
  Basis.piTensorProduct fun _ => Pi.basisFun F (Fin n)

variable {F}

theorem wordBasis_apply (n t : ℕ) (w : Fin t → Fin n) :
    wordBasis F n t w = PiTensorProduct.tprod F fun k => Pi.single (w k) (1 : F) := by
  simp [wordBasis]

/-- Coefficients of `(⊗_k A_k) z` in the word basis. -/
theorem wordBasis_repr_map {n t : ℕ} (A : Fin t → Matrix (Fin n) (Fin n) F)
    (z : ⨂[F] _ : Fin t, Fin n → F) (w : Fin t → Fin n) :
    (wordBasis F n t).repr (PiTensorProduct.map (fun k => Matrix.toLin' (A k)) z) w =
      ∑ u, (∏ k, A k (w k) (u k)) * (wordBasis F n t).repr z u := by
  classical
  have key : ((wordBasis F n t).coord w).comp (PiTensorProduct.map fun k => Matrix.toLin' (A k)) =
      ∑ u, (∏ k, A k (w k) (u k)) • (wordBasis F n t).coord u := by
    refine (wordBasis F n t).ext fun u' => ?_
    rw [LinearMap.comp_apply, wordBasis_apply, PiTensorProduct.map_tprod, Module.Basis.coord_apply,
      Basis.piTensorProduct_repr_tprod_apply]
    simp [Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
  simpa using congrArg (fun L => L z) key

/-- Coefficient sums for matrices whose relevant rows are monomial. -/
theorem sum_prod_monomial {n t : ℕ} (A : Fin t → Matrix (Fin n) (Fin n) F) (w v0 : Fin t → Fin n)
    (s : Fin t → F) (hA : ∀ k x, A k (w k) x = if x = v0 k then s k else 0)
    (c : (Fin t → Fin n) → F) :
    ∑ u, (∏ k, A k (w k) (u k)) * c u = (∏ k, s k) * c v0 := by
  classical
  rw [Finset.sum_eq_single v0]
  · simp [hA]
  · intro u _ hu
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hA, ite_eq_right hk]), zero_mul]
  · simp

/-- Coefficient sums when all relevant rows but one are unit rows. -/
theorem sum_prod_single_pos {n t : ℕ} (A : Fin t → Matrix (Fin n) (Fin n) F) (w : Fin t → Fin n)
    (k0 : Fin t) (hA : ∀ k, k ≠ k0 → ∀ x, A k (w k) x = if x = w k then 1 else 0)
    (c : (Fin t → Fin n) → F) :
    ∑ u, (∏ k, A k (w k) (u k)) * c u = ∑ x, A k0 (w k0) x * c (Function.update w k0 x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun u => u k0) (fun u => (∏ k, A k (w k) (u k)) * c u)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (Function.update w k0 x)]
  · rw [Finset.prod_eq_single k0]
    · simp
    · intro k _ hk
      rw [Function.update_of_ne hk, hA k hk, ite_eq_left rfl]
    · simp
  · intro u hu hne
    rw [Finset.mem_filter] at hu
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hk0 : k ≠ k0 := by
      rintro rfl
      exact hk (by rw [Function.update_self, hu.2])
    rw [Function.update_of_ne hk0] at hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hA k hk0, ite_eq_right hk]), zero_mul]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩) h

end Words

section SpecialMatrices

variable {R : Type*} [CommRing R] {n : ℕ}

theorem transvection_mulVec_single (l m y : Fin n) (c : R) :
    transvection l m c *ᵥ Pi.single y 1 = Pi.single y 1 + if y = m then c • Pi.single l 1 else 0 := by
  rw [transvection, add_mulVec, one_mulVec, single_mulVec_eq]
  by_cases h : y = m
  · subst h; simp
  · simp [h, Ne.symm h]

theorem transvection_map_int (l m : Fin n) (c : ℤ) :
    (transvection l m c).map (Int.castRingHom R) = transvection l m (c : R) := by
  ext x y
  simp only [transvection, map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- The rotation `e_i ↦ e_j`, `e_j ↦ -e_i`, a product of three transvections. -/
def rotMat (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  transvection j i 1 * transvection i j (-1) * transvection j i 1

theorem rotMat_det {i j : Fin n} (hij : i ≠ j) : (rotMat i j : Matrix (Fin n) (Fin n) R).det = 1 := by
  simp [rotMat, det_mul, det_transvection_of_ne _ _ hij, det_transvection_of_ne _ _ hij.symm]

theorem rotMat_map_int (i j : Fin n) :
    (rotMat i j : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom R) = rotMat i j := by
  simp only [rotMat, Matrix.map_mul, transvection_map_int]
  simp

theorem rotMat_mulVec_single {i j : Fin n} (hij : i ≠ j) (y : Fin n) :
    rotMat i j *ᵥ Pi.single y (1 : R) =
      if y = i then Pi.single j 1 else if y = j then -Pi.single i 1 else Pi.single y 1 := by
  rw [rotMat, ← mulVec_mulVec, ← mulVec_mulVec]
  by_cases hyi : y = i
  · subst hyi
    simp only [transvection_mulVec_single, mulVec_add, mulVec_smul, hij, hij.symm, ↓reduceIte,
      add_zero, one_smul]
    module
  · by_cases hyj : y = j
    · subst hyj
      simp only [transvection_mulVec_single, mulVec_add, mulVec_smul, hij.symm, ↓reduceIte,
        add_zero, one_smul]
      module
    · simp only [transvection_mulVec_single, hyi, hyj, ↓reduceIte, add_zero]

theorem transvection_apply_row_ne {l m x : Fin n} (hx : x ≠ l) (c : R) (y : Fin n) :
    transvection l m c x y = if y = x then 1 else 0 := by
  simp [transvection, Matrix.one_apply, Ne.symm hx, eq_comm]

theorem transvection_apply_row (l m y : Fin n) (c : R) :
    transvection l m c l y = (if y = l then 1 else 0) + if y = m then c else 0 := by
  simp [transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]

theorem rotMat_apply {i j : Fin n} (hij : i ≠ j) (x y : Fin n) :
    (rotMat i j : Matrix (Fin n) (Fin n) R) x y =
      if y = i then (if x = j then 1 else 0) else if y = j then -(if x = i then 1 else 0)
      else (if x = y then 1 else 0) := by
  have := congrFun (rotMat_mulVec_single (R := R) hij y) x
  rw [mulVec_single_one] at this
  rw [← Matrix.col_apply (rotMat i j) y x, this]
  split_ifs <;> simp_all

/-- The rows of the rotation are monomial: row `x` is `±e_{swap x}`. -/
theorem rotMat_apply_row {i j : Fin n} (hij : i ≠ j) (x y : Fin n) :
    (rotMat i j : Matrix (Fin n) (Fin n) R) x y =
      if y = Equiv.swap i j x then (if x = i then -1 else 1) else 0 := by
  rw [rotMat_apply hij]
  by_cases hxi : x = i
  · subst hxi
    rw [Equiv.swap_apply_left]
    by_cases hy1 : y = x
    · simp [hy1, hij]
    · by_cases hy2 : y = j
      · simp [hy2, Ne.symm hij]
      · simp [hy1, hy2, Ne.symm hy1]
  · by_cases hxj : x = j
    · subst hxj
      rw [Equiv.swap_apply_right]
      by_cases hy1 : y = i
      · simp [hy1, hxi]
      · by_cases hy2 : y = x
        · simp [hy2, hxi]
        · simp [hy1, hy2, Ne.symm hy2]
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      by_cases hy1 : y = i
      · simp [hy1, hxj, Ne.symm hxi]
      · by_cases hy2 : y = j
        · simp [hy2, hxi, hxj, Ne.symm hxj]
        · simp [hy1, hy2, hxi, eq_comm]

theorem permMatrix_inv_mulVec_single (σ : Equiv.Perm (Fin n)) (y : Fin n) :
    (σ⁻¹).permMatrix R *ᵥ Pi.single y 1 = Pi.single (σ y) 1 := by
  rw [permMatrix_mulVec]
  ext x
  rcases eq_or_ne x (σ y) with rfl | h
  · simp
  · simp [h, Equiv.eq_symm_apply, Ne.symm h]

theorem permMatrix_map_int (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℤ).map (Int.castRingHom R) = σ.permMatrix R := by
  ext x y
  simp only [map_apply, PEquiv.toMatrix_apply]
  split_ifs <;> simp

end SpecialMatrices

section Orbit

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `e_1 ⊗ ⋯ ⊗ e_r` (`family:finite-tensor-maps`). -/
noncomputable def baseTensor (F : Type) [Field F] (n r : ℕ) (hrn : r ≤ n) :
    ⨂[F] _ : Fin r, Fin n → F :=
  PiTensorProduct.tprod F fun k => Pi.single (Fin.castLE hrn k) (1 : F)

theorem twistTensorAct_tprod (n r : ℕ) (a : Fin r → ℕ) (g : GL (Fin n) K)
    (v : Fin r → Fin n → F) :
    twistTensorAct (K := K) p n r a g (PiTensorProduct.tprod F v) =
      PiTensorProduct.tprod F fun k => glTwistF p n (a k) g *ᵥ v k := by
  simp [twistTensorAct, Matrix.toLin'_apply]

theorem exists_perm_extend {n r : ℕ} (hrn : r ≤ n) (u : Fin r → Fin n)
    (hu : Function.Injective u) : ∃ σ : Equiv.Perm (Fin n), ∀ k, σ (Fin.castLE hrn k) = u k := by
  classical
  let e1 : {x : Fin n // x.val < r} ≃ Fin r :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun k => ⟨Fin.castLE hrn k, k.2⟩
      left_inv := fun x => rfl
      right_inv := fun k => rfl }
  let e := e1.trans (Equiv.ofInjective u hu)
  refine ⟨e.extendSubtype, fun k => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ k.2]
  rfl

theorem exists_even_perm_extend {n r : ℕ} (hrn : r + 2 ≤ n) (u : Fin r → Fin n)
    (hu : Function.Injective u) :
    ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧
      ∀ k, σ (Fin.castLE (by omega) k) = u k := by
  obtain ⟨σ, hσ⟩ := exists_perm_extend (by omega : r ≤ n) u hu
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · exact ⟨σ, h, hσ⟩
  · let s1 : Fin n := ⟨r, by omega⟩
    let s2 : Fin n := ⟨r + 1, by omega⟩
    have hs : s1 ≠ s2 := by simp [s1, s2, Fin.ext_iff]
    refine ⟨σ * Equiv.swap s1 s2, ?_, fun k => ?_⟩
    · rw [Equiv.Perm.sign_mul, h, Equiv.Perm.sign_swap hs]
      rfl
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hσ]
      · simp [s1, Fin.ext_iff, Fin.castLE]
        omega
      · simp [s2, Fin.ext_iff, Fin.castLE]
        omega

/-- A linear map equivariant under `SL_n(K)` that kills `e_1 ⊗ ⋯ ⊗ e_r` is zero (`family:finite-tensor-maps`). The orbit of `e_1 ⊗ ⋯ ⊗ e_r` contains every word tensor with distinct indices, and a
word with a repeated index is the difference `τ x - x` of a word `x` with one more distinct index
and its image under a transvection `τ`. -/
theorem eq_zero_of_baseTensor {n r t : ℕ} (hrn : r + 2 ≤ n) (a : Fin r → ℕ) (b : Fin t → ℕ)
    (N : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hN : ∀ g ∈ slG K n, N ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ N)
    (h0 : N (baseTensor F n r (by omega)) = 0) : N = 0 := by
  classical
  have hzero : ∀ g ∈ slG K n, ∀ z, N z = 0 → N (twistTensorAct (K := K) p n r a g z) = 0 := by
    intro g hg z hz
    have := LinearMap.congr_fun (hN g hg) z
    simp only [LinearMap.comp_apply] at this
    rw [this, hz, map_zero]
  have hword : ∀ k : ℕ, ∀ u : Fin r → Fin n, r - (Finset.univ.image u).card ≤ k →
      N (PiTensorProduct.tprod F fun i => Pi.single (u i) (1 : F)) = 0 := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hinj : Function.Injective u := by
        have hc : (Finset.univ.image u).card = (Finset.univ : Finset (Fin r)).card := by
          apply le_antisymm Finset.card_image_le
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        have := Finset.card_image_iff.1 hc
        intro x y hxy
        exact this (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) hxy
      obtain ⟨σ, hσ1, hσ⟩ := exists_even_perm_extend hrn u hinj
      have hdet : ((σ⁻¹).permMatrix ℤ).det = 1 := by
        rw [det_permutation, Equiv.Perm.sign_inv, hσ1]
        rfl
      have hx : twistTensorAct (K := K) p n r a (slInt _ hdet) (baseTensor F n r (by omega)) =
          PiTensorProduct.tprod F fun i => Pi.single (u i) (1 : F) := by
        rw [baseTensor, twistTensorAct_tprod]
        congr 1
        funext k
        rw [glTwistF_slInt, permMatrix_map_int, permMatrix_inv_mulVec_single, hσ]
      rw [← hx]
      exact hzero _ (slInt_mem _ hdet) _ h0
    | succ k ih =>
      intro u hu
      by_cases hk : r - (Finset.univ.image u).card ≤ k
      · exact ih u hk
      have hlt : (Finset.univ.image u).card < r := by omega
      have hni : ¬ Function.Injective u := fun h => by
        rw [Finset.card_image_of_injective _ h] at hlt
        simp at hlt
      obtain ⟨k0, k1, heq, hne⟩ := Function.not_injective_iff.1 hni
      have hcn : (Finset.univ.image u).card < (Finset.univ : Finset (Fin n)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcn
      have hmu : ∀ x, u x ≠ m := fun x hx => hm (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩)
      set u' := Function.update u k0 m with hu'
      have himg : Finset.univ.image u' = insert m (Finset.univ.image u) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl⟩
          by_cases hx : x = k0
          · left; rw [hx, hu', Function.update_self]
          · right; exact ⟨x, by rw [hu', Function.update_of_ne hx]⟩
        · rintro (rfl | ⟨x, rfl⟩)
          · exact ⟨k0, by rw [hu', Function.update_self]⟩
          · by_cases hx : x = k0
            · refine ⟨k1, ?_⟩
              rw [hu', Function.update_of_ne hne.symm, hx, heq]
            · exact ⟨x, by rw [hu', Function.update_of_ne hx]⟩
      have hcard : (Finset.univ.image u').card = (Finset.univ.image u).card + 1 := by
        rw [himg, Finset.card_insert_of_notMem hm]
      have h' := ih u' (by omega)
      have hne' : u k0 ≠ m := hmu k0
      have hdet : (transvection (u k0) m (1 : ℤ)).det = 1 := det_transvection_of_ne _ _ hne' 1
      have hact : twistTensorAct (K := K) p n r a (slInt _ hdet)
            (PiTensorProduct.tprod F fun i => Pi.single (u' i) (1 : F)) =
          (PiTensorProduct.tprod F fun i => Pi.single (u' i) (1 : F)) +
            PiTensorProduct.tprod F fun i => Pi.single (u i) (1 : F) := by
        rw [twistTensorAct_tprod]
        have hv : (fun i => glTwistF (K := K) (F := F) p n (a i) (slInt _ hdet) *ᵥ
              Pi.single (u' i) (1 : F)) =
            Function.update (fun i => Pi.single (u' i) (1 : F)) k0
              (Pi.single m 1 + Pi.single (u k0) 1) := by
          funext i
          rw [glTwistF_slInt, transvection_map_int, transvection_mulVec_single]
          by_cases hi : i = k0
          · subst hi
            simp [hu']
          · rw [Function.update_of_ne hi, hu', Function.update_of_ne hi, ite_eq_right (hmu i)]
            simp
        rw [hv, MultilinearMap.map_update_add]
        congr 1
        · congr 1
          funext i
          by_cases hi : i = k0
          · subst hi; simp [hu']
          · rw [Function.update_of_ne hi]
        · congr 1
          funext i
          by_cases hi : i = k0
          · subst hi; simp
          · rw [Function.update_of_ne hi, hu', Function.update_of_ne hi]
      have := hzero _ (slInt_mem _ hdet) _ h'
      rw [hact, map_add, h', zero_add] at this
      exact this
  refine (wordBasis F n r).ext fun u => ?_
  rw [wordBasis_apply, LinearMap.zero_apply]
  exact hword r u (by omega)

end Orbit

/-- Frobenius powers that agree on `K` have exponents congruent modulo `[K : F_p]`
(`family:finite-tensor-maps`). -/
theorem mod_eq_of_frob_eq {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (a b : ℕ) (h : ∀ x : K, x ^ p ^ a = x ^ p ^ b) :
    a % Nat.log p (Fintype.card K) = b % Nat.log p (Fintype.card K) := by
  classical
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K p
  have hf : Nat.log p (Fintype.card K) = m := by rw [hcard, Nat.log_pow hp.one_lt]
  rw [hf]
  have hper : ∀ (x : K) (q : ℕ), x ^ p ^ ((m : ℕ) * q) = x := by
    intro x q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, ← hcard, FiniteField.pow_card]
  have hred : ∀ (x : K) (c : ℕ), x ^ p ^ c = x ^ p ^ (c % (m : ℕ)) := by
    intro x c
    conv_lhs => rw [← Nat.mod_add_div c m, pow_add, mul_comm, pow_mul, hper]
  have h' : ∀ x : K, x ^ p ^ (a % (m : ℕ)) = x ^ p ^ (b % (m : ℕ)) := fun x => by
    rw [← hred, ← hred, h]
  have ham : a % (m : ℕ) < m := Nat.mod_lt _ m.pos
  have hbm : b % (m : ℕ) < m := Nat.mod_lt _ m.pos
  have key : ∀ a' b' : ℕ, a' < b' → b' < m → (∀ x : K, x ^ p ^ a' = x ^ p ^ b') → False := by
    intro a' b' hab hb hx
    have hlt : p ^ a' < p ^ b' := Nat.pow_lt_pow_right hp.one_lt hab
    set P : Polynomial K := Polynomial.X ^ p ^ b' - Polynomial.X ^ p ^ a' with hP
    have hdeg : P.natDegree = p ^ b' := by
      rw [hP, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [hlt]
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact (pow_pos hp.pos b').ne' hdeg.symm
    have hsub : (Finset.univ : Finset K).val ⊆ P.roots := by
      intro x _
      rw [Polynomial.mem_roots hP0]
      simp [hP, hx x]
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_univ, hcard, hdeg] at this
    exact absurd this (not_le.2 (Nat.pow_lt_pow_right hp.one_lt hb))
  rcases lt_trichotomy (a % (m : ℕ)) (b % (m : ℕ)) with hlt | heq | hgt
  · exact (key _ _ hlt hbm h').elim
  · exact heq
  · exact (key _ _ hgt ham fun x => (h' x).symm).elim

section Coeff

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem act_apply_of_hom {n r t : ℕ} {a : Fin r → ℕ} {b : Fin t → ℕ}
    {φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F)}
    (hφ : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ) {g : GL (Fin n) K} (hg : g ∈ slG K n)
    (z : ⨂[F] _ : Fin r, Fin n → F) :
    twistTensorAct (K := K) p n t b g (φ z) = φ (twistTensorAct (K := K) p n r a g z) :=
  (LinearMap.congr_fun (hφ g hg) z).symm

theorem repr_act_slInt {n t : ℕ} (b : Fin t → ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det = 1)
    (z : ⨂[F] _ : Fin t, Fin n → F) (w : Fin t → Fin n) :
    (wordBasis F n t).repr (twistTensorAct (K := K) p n t b (slInt M hM) z) w =
      ∑ v, (∏ _k : Fin t, (M.map (Int.castRingHom F)) (w _k) (v _k)) *
        (wordBasis F n t).repr z v := by
  rw [twistTensorAct, wordBasis_repr_map]
  simp only [glTwistF_slInt]

/-- Step 1 of the coordinate proof (`family:finite-tensor-maps`): a word in the value `y` of an
`SL_n(K)`-map on `e_1 ⊗ ⋯ ⊗ e_r` uses only the indices `1, …, r`. -/
theorem coeff_lt {n r t : ℕ} (hn : r + t + 2 ≤ n) (a : Fin r → ℕ) (b : Fin t → ℕ)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ)
    (u : Fin t → Fin n) (hu : (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) u ≠ 0)
    (k : Fin t) : (u k).val < r := by
  classical
  by_contra hk
  set i := u k with hi
  let emb : Fin (n - r) → Fin n := fun x => ⟨r + x.val, by omega⟩
  have hemb : Function.Injective emb := fun x x' h => by
    simp only [emb, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  have hc : (Finset.univ.image u).card < (Finset.univ.image emb).card := by
    rw [Finset.card_image_of_injective _ hemb]
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hju⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hj
  have hju' : ∀ k', u k' ≠ emb x := fun k' h => hju (Finset.mem_image.2 ⟨k', Finset.mem_univ _, h⟩)
  have hij : emb x ≠ i := (hju' k).symm
  have hdet : (transvection (emb x) i (1 : ℤ)).det = 1 := det_transvection_of_ne _ _ hij 1
  have hfix : twistTensorAct (K := K) p n r a (slInt _ hdet) (baseTensor F n r (by omega)) =
      baseTensor F n r (by omega) := by
    rw [baseTensor, twistTensorAct_tprod]
    congr 1
    funext k'
    rw [glTwistF_slInt, transvection_map_int, transvection_mulVec_single, ite_eq_right]
    · simp
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE] at this
      omega
  have heq := act_apply_of_hom hφ (slInt_mem _ hdet) (baseTensor F n r (by omega))
  rw [hfix] at heq
  set u' := Function.update u k (emb x) with hu'
  have hcoef := congrArg (fun z => (wordBasis F n t).repr z u') heq
  simp only at hcoef
  rw [repr_act_slInt, transvection_map_int, sum_prod_single_pos _ u' k] at hcoef
  · rw [hu', Function.update_self] at hcoef
    simp only [Int.cast_one, transvection_apply_row, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.update_idem] at hcoef
    rw [Function.update_eq_self] at hcoef
    exact hu (by linear_combination hcoef)
  · intro k' hk' z
    rw [hu', Function.update_of_ne hk']
    exact transvection_apply_row_ne (hju' k') _ _

/-- The relation behind step 2 of the coordinate proof (`family:finite-tensor-maps`): for an input index
`i`, the transvection `e_i ↦ e_i + e_j` (fresh `j`) sends `e_1 ⊗ ⋯ ⊗ e_r` to itself plus its copy
with `e_i` replaced by `e_j`, which is the image under the rotation `e_i ↦ e_j`, `e_j ↦ -e_i`. -/
theorem coeff_key {n r t : ℕ} (hn : r + t + 2 ≤ n) (a : Fin r → ℕ) (b : Fin t → ℕ)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ)
    (i : Fin r) (w : Fin t → Fin n) :
    ∑ v, (∏ _k : Fin t, transvection (⟨r, by omega⟩ : Fin n) (Fin.castLE (by omega) i) (1 : F)
          (w _k) (v _k)) * (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) v =
      (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) w +
        ∑ v, (∏ _k : Fin t, (rotMat (Fin.castLE (by omega) i) (⟨r, by omega⟩ : Fin n) :
          Matrix (Fin n) (Fin n) F) (w _k) (v _k)) *
          (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) v := by
  classical
  set i' : Fin n := Fin.castLE (by omega) i with hi'
  set j : Fin n := ⟨r, by omega⟩ with hj
  have hij : i' ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [hi', hj] at this
    have := i.isLt
    omega
  have hdT : (transvection j i' (1 : ℤ)).det = 1 := det_transvection_of_ne _ _ hij.symm 1
  have hdH : (rotMat i' j : Matrix (Fin n) (Fin n) ℤ).det = 1 := rotMat_det hij
  set f : Fin r → Fin n → F := fun k => Pi.single (Fin.castLE (by omega) k) 1 with hf
  have hcast : ∀ k, (Fin.castLE (by omega) k : Fin n) = i' ↔ k = i := fun k => by
    rw [hi', Fin.castLE_inj]
  have hcastj : ∀ k : Fin r, (Fin.castLE (by omega) k : Fin n) ≠ j := fun k h => by
    have := congrArg Fin.val h
    simp [hj] at this
    have := k.isLt
    omega
  have hT : twistTensorAct (K := K) p n r a (slInt _ hdT) (baseTensor F n r (by omega)) =
      baseTensor F n r (by omega) +
        twistTensorAct (K := K) p n r a (slInt _ hdH) (baseTensor F n r (by omega)) := by
    rw [baseTensor, twistTensorAct_tprod, twistTensorAct_tprod]
    have h1 : (fun k => glTwistF (K := K) (F := F) p n (a k) (slInt _ hdT) *ᵥ
          Pi.single (Fin.castLE (by omega) k : Fin n) (1 : F)) =
        Function.update f i (Pi.single i' 1 + Pi.single j 1) := by
      funext k
      rw [glTwistF_slInt, transvection_map_int, transvection_mulVec_single]
      by_cases hk : k = i
      · subst hk
        simp [hf, hi']
      · rw [Function.update_of_ne hk, ite_eq_right ((hcast k).not.2 hk)]
        simp [hf]
    have h2 : (fun k => glTwistF (K := K) (F := F) p n (a k) (slInt _ hdH) *ᵥ
          Pi.single (Fin.castLE (by omega) k : Fin n) (1 : F)) =
        Function.update f i (Pi.single j 1) := by
      funext k
      rw [glTwistF_slInt, rotMat_map_int, rotMat_mulVec_single hij]
      by_cases hk : k = i
      · subst hk
        simp [hf, hi']
      · rw [Function.update_of_ne hk, ite_eq_right ((hcast k).not.2 hk),
          ite_eq_right (hcastj k)]
    have h3 : (fun k => Pi.single (Fin.castLE (by omega) k : Fin n) (1 : F)) =
        Function.update f i (Pi.single i' 1) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hf, hi']
      · rw [Function.update_of_ne hk]
    rw [h1, h2, h3, MultilinearMap.map_update_add]
  have heq := congrArg φ hT
  rw [map_add, ← act_apply_of_hom hφ (slInt_mem _ hdT), ← act_apply_of_hom hφ (slInt_mem _ hdH)]
    at heq
  have hcoef := congrArg (fun z => (wordBasis F n t).repr z w) heq
  simp only [map_add, Finsupp.add_apply] at hcoef
  rw [repr_act_slInt, repr_act_slInt, transvection_map_int, rotMat_map_int] at hcoef
  simpa using hcoef

/-- Step 2 of the coordinate proof (`family:finite-tensor-maps`): in a word of `y`, every input index
`1, …, r` occurs exactly once. -/
theorem coeff_perm {n r t : ℕ} (hn : r + t + 2 ≤ n) (a : Fin r → ℕ) (b : Fin t → ℕ)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ)
    (u : Fin t → Fin n) (hu : (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) u ≠ 0) :
    (∀ i : Fin r, ∃ k, u k = Fin.castLE (by omega) i) ∧ Function.Injective u := by
  classical
  set c := fun v => (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) v with hc
  have hlt := coeff_lt hn a b φ hφ
  set j : Fin n := ⟨r, by omega⟩ with hj
  have hnotj : ∀ v : Fin t → Fin n, ∀ k, v k = j → c v = 0 := by
    intro v k hvk
    by_contra h
    have := hlt v h k
    rw [hvk] at this
    simp [hj] at this
  refine ⟨fun i => ?_, fun k0 k1 heq => ?_⟩
  · set i' : Fin n := Fin.castLE (by omega) i with hi'
    have hij : i' ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [hi', hj] at this
      have := i.isLt
      omega
    by_contra hno
    push Not at hno
    have hkey := coeff_key hn a b φ hφ i u
    have huj : ∀ k, u k ≠ j := fun k h => by
      have := hlt u hu k
      rw [h] at this
      simp [hj] at this
    rw [sum_prod_monomial _ u u (fun _ => 1), sum_prod_monomial _ u u (fun _ => 1)] at hkey
    · simp only [Finset.prod_const_one, one_mul] at hkey
      exact hu (by linear_combination -hkey)
    · intro k z
      rw [rotMat_apply_row hij, Equiv.swap_apply_of_ne_of_ne (hno k) (huj k), ite_eq_right (hno k)]
    · intro k z
      exact transvection_apply_row_ne (huj k) _ _
  · by_contra hne
    have hk0 := hlt u hu k0
    set i : Fin r := ⟨(u k0).val, hk0⟩ with hi
    have hi' : (Fin.castLE (by omega) i : Fin n) = u k0 := Fin.ext rfl
    have hij : u k0 ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [hj] at this
      omega
    have hkey := coeff_key hn a b φ hφ i (Function.update u k0 j)
    rw [hi', ← hj] at hkey
    have huj : ∀ k, u k ≠ j := fun k h => by
      have := hlt u hu k
      rw [h] at this
      simp [hj] at this
    rw [sum_prod_single_pos _ _ k0, sum_prod_monomial _ _
      (fun k => Equiv.swap (u k0) j (Function.update u k0 j k))
      (fun k => if Function.update u k0 j k = u k0 then -1 else 1)] at hkey
    · simp only [Function.update_self, transvection_apply_row, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Function.update_idem] at hkey
      have h1 : c (Function.update u k0 j) = 0 := hnotj _ k0 (by simp)
      have h2 : c (fun k => Equiv.swap (u k0) j (Function.update u k0 j k)) = 0 := by
        refine hnotj _ k1 ?_
        rw [Function.update_of_ne (Ne.symm hne), ← heq, Equiv.swap_apply_left]
      rw [Function.update_eq_self] at hkey
      simp only [hc] at h1 h2
      rw [h1, h2] at hkey
      exact hu (by linear_combination hkey)
    · intro k z
      rw [rotMat_apply_row hij]
    · intro k hk z
      rw [Function.update_of_ne hk]
      exact transvection_apply_row_ne (huj k) _ _

/-- Step 3 of the coordinate proof (`family:finite-tensor-maps`): a diagonal transformation scaling `e_i`
by `λ` and a spare vector by `λ⁻¹` shows that the matched positions of a word of `y` carry the same
field automorphism. -/
theorem coeff_twist {n r t : ℕ} (hn : r + t + 2 ≤ n) (a : Fin r → ℕ) (b : Fin t → ℕ)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ)
    (u : Fin t → Fin n) (hu : (wordBasis F n t).repr (φ (baseTensor F n r (by omega))) u ≠ 0)
    (i : Fin r) (k : Fin t) (hk : u k = Fin.castLE (by omega) i) (x : K) :
    x ^ p ^ a i = x ^ p ^ b k := by
  classical
  have hp := (Fact.out : p.Prime)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (pow_pos hp.pos _).ne', zero_pow (pow_pos hp.pos _).ne']
  set i' : Fin n := Fin.castLE (by omega) i with hi'
  set j : Fin n := ⟨r, by omega⟩ with hj
  have hij : i' ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [hi', hj] at this
    have := i.isLt
    omega
  set d : Fin n → K := Function.update (Function.update 1 i' x) j x⁻¹ with hd
  have hdi : d i' = x := by rw [hd, Function.update_of_ne hij, Function.update_self]
  have hdj : d j = x⁻¹ := by rw [hd, Function.update_self]
  have hdo : ∀ z, z ≠ i' → z ≠ j → d z = 1 := fun z h1 h2 => by
    rw [hd, Function.update_of_ne h2, Function.update_of_ne h1, Pi.one_apply]
  have hdet : (diagonal d).det = 1 := by
    rw [det_diagonal, Fintype.prod_eq_mul i' j hij (fun z hz => hdo z hz.1 hz.2), hdi, hdj,
      mul_inv_cancel₀ hx]
  have htw : ∀ e : ℕ, glTwistF (K := K) (F := F) p n e (slOf _ hdet) =
      diagonal fun z => algebraMap K F (d z ^ p ^ e) := by
    intro e
    ext z z'
    rw [glTwistF_apply, slOf_coe, diagonal_apply, diagonal_apply, iterateFrobenius_def]
    split_ifs <;> simp [zero_pow (pow_pos hp.pos _).ne']
  have hcastj : ∀ k' : Fin r, (Fin.castLE (by omega) k' : Fin n) ≠ j := fun k' h => by
    have := congrArg Fin.val h
    simp [hj] at this
    have := k'.isLt
    omega
  have hin : twistTensorAct (K := K) p n r a (slOf _ hdet) (baseTensor F n r (by omega)) =
      algebraMap K F (x ^ p ^ a i) • baseTensor F n r (by omega) := by
    rw [baseTensor, twistTensorAct_tprod]
    have hv : (fun k' => glTwistF (K := K) (F := F) p n (a k') (slOf _ hdet) *ᵥ
          Pi.single (Fin.castLE (by omega) k' : Fin n) (1 : F)) =
        fun k' => algebraMap K F (d (Fin.castLE (by omega) k') ^ p ^ a k') •
          Pi.single (Fin.castLE (by omega) k' : Fin n) (1 : F) := by
      funext k'
      rw [htw, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hv, MultilinearMap.map_smul_univ]
    congr 1
    rw [Finset.prod_eq_single i]
    · rw [← hi', hdi, RingHom.id_apply]
    · intro k' _ hk'
      rw [hdo _ (fun h => hk' (Fin.castLE_inj.1 (h.trans hi'))) (hcastj k'), one_pow, map_one,
        RingHom.id_apply]
    · simp
  have heq := act_apply_of_hom hφ (slOf_mem _ hdet) (baseTensor F n r (by omega))
  rw [hin, map_smul] at heq
  have hcoef := congrArg (fun z => (wordBasis F n t).repr z u) heq
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoef
  have hperm := coeff_perm hn a b φ hφ u hu
  have hlt := coeff_lt hn a b φ hφ u hu
  rw [twistTensorAct, wordBasis_repr_map,
    sum_prod_monomial _ u u (fun k' => algebraMap K F (d (u k') ^ p ^ b k'))] at hcoef
  · rw [Finset.prod_eq_single k] at hcoef
    · rw [hk, hdi] at hcoef
      have := mul_right_cancel₀ hu hcoef
      exact ((algebraMap K F).injective this).symm
    · intro k' _ hk'
      have h1 : u k' ≠ i' := fun h => hk' (hperm.2 (h.trans (hk.trans hi').symm))
      have h2 : u k' ≠ j := fun h => by
        have := hlt k'
        rw [h] at this
        simp [hj] at this
      rw [hdo _ h1 h2, one_pow, map_one]
    · simp
  · intro k' z
    rw [htw, diagonal_apply]
    by_cases h : z = u k'
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

end Coeff

section Span

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- The matching permutations, and hence their span, are `GL(n, K)`-equivariant. -/
theorem span_reindex_equivariant {n r t : ℕ} (a : Fin r → ℕ) (b : Fin t → ℕ)
    (ψ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hψ : ψ ∈ Submodule.span F (Set.range fun π : {π : Fin r ≃ Fin t //
        ∀ i, a i % Nat.log p (Fintype.card K) = b (π i) % Nat.log p (Fintype.card K)} =>
      (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π.1).toLinearMap))
    (g : GL (Fin n) K) :
    ψ ∘ₗ twistTensorAct (K := K) p n r a g = twistTensorAct (K := K) p n t b g ∘ₗ ψ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact reindex_twistTensorAct a b π.1 π.2 g
  | zero => rw [LinearMap.zero_comp, LinearMap.comp_zero]
  | add x y _ _ hx hy => rw [LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | smul c x _ hx => rw [LinearMap.smul_comp, LinearMap.comp_smul, hx]

/-- The spanning half of `family:finite-tensor-maps`: if `n ≥ r + t + 2`,
every linear map `P → Q` equivariant under an intermediate group `SL_n(K) ≤ G ≤ GL(n, K)` is a
linear combination of the permutations of positions matching the twists. Following the paper, the
value `y` of the map on `e_1 ⊗ ⋯ ⊗ e_r` determines it (`eq_zero_of_baseTensor`); transvections show
that each word of `y` uses every index `1, …, r` exactly once (`coeff_lt`, `coeff_perm`), and
diagonal transformations match the twists (`coeff_twist`). -/
theorem finite_tensor_maps_span (n r t : ℕ) (hn : r + t + 2 ≤ n)
    (a : Fin r → ℕ) (b : Fin t → ℕ) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ G, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ) :
    φ ∈ Submodule.span F (Set.range fun π : {π : Fin r ≃ Fin t //
        ∀ i, a i % Nat.log p (Fintype.card K) = b (π i) % Nat.log p (Fintype.card K)} =>
      (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π.1).toLinearMap) := by
  classical
  have hrn : r ≤ n := by omega
  have hsl : ∀ g ∈ slG K n, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ := fun g hg => hφ g (hG hg)
  set x0 := baseTensor F n r hrn with hx0
  set f := Nat.log p (Fintype.card K) with hf
  let permMap : {π : Fin r ≃ Fin t // ∀ i, a i % f = b (π i) % f} →
      (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F) :=
    fun π => (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π.1).toLinearMap
  have hy : φ x0 ∈ Submodule.span F (Set.range fun π => permMap π x0) := by
    rw [← (wordBasis F n t).sum_repr (φ x0)]
    refine Submodule.sum_mem _ fun u _ => ?_
    by_cases hu : (wordBasis F n t).repr (φ x0) u = 0
    · rw [hu, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨hsurj, hinj⟩ := coeff_perm hn a b φ hsl u hu
    have hlt := coeff_lt hn a b φ hsl u hu
    let σ : Fin t → Fin r := fun k => ⟨(u k).val, hlt k⟩
    have hσinj : Function.Injective σ := fun k k' h => hinj (Fin.ext (by
      simpa [σ, Fin.ext_iff] using h))
    have hσsurj : Function.Surjective σ := fun i => by
      obtain ⟨k, hk⟩ := hsurj i
      exact ⟨k, Fin.ext (by simp [σ, hk])⟩
    let e := Equiv.ofBijective σ ⟨hσinj, hσsurj⟩
    have hue : ∀ k, u k = Fin.castLE hrn (e k) := fun k => Fin.ext rfl
    refine ⟨⟨e.symm, fun i => ?_⟩, ?_⟩
    · have hk : u (e.symm i) = Fin.castLE hrn i := by rw [hue, Equiv.apply_symm_apply]
      exact mod_eq_of_frob_eq _ _ (coeff_twist hn a b φ hsl u hu i (e.symm i) hk)
    · simp only [permMap, LinearEquiv.coe_coe, hx0, baseTensor, PiTensorProduct.reindex_tprod,
        Equiv.symm_symm, wordBasis_apply]
      congr 1
  have hmap : Submodule.span F (Set.range fun π => permMap π x0) =
      (Submodule.span F (Set.range permMap)).map (LinearMap.applyₗ x0) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap] at hy
  obtain ⟨ψ, hψ, hψx⟩ := hy
  have hψeq := span_reindex_equivariant (K := K) (p := p) a b ψ hψ
  have hN := eq_zero_of_baseTensor (by omega : r + 2 ≤ n) a b (φ - ψ)
    (fun g hg => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hsl g hg, hψeq g])
    (by simp only [LinearMap.sub_apply]; rw [← hx0, ← hψx]; simp)
  have hφψ : φ = ψ := LinearMap.ext fun z => by
    have := LinearMap.congr_fun hN z
    rwa [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at this
  rw [hφψ]
  exact hψ

end Span

/-- **`family:finite-tensor-maps`**. Let `K` be a finite field, `F ⊇ K` a field,
`E = F ⊗_K K^n`, `P = ⨂_{i<r} E^{[a_i]}` and `Q = ⨂_{j<t} E^{[b_j]}`, the twists applying the field
automorphisms `x ↦ x^{p^{a_i}}`, `x ↦ x^{p^{b_j}}` of `K` to the matrix entries (equal exactly when
the exponents agree modulo `[K : F_p]`). If `n ≥ r + t + 2`, then for every intermediate group
`SL_n(K) ≤ G ≤ GL(n, K)` the permutations of positions matching the two lists of field
automorphisms (`π : r ≃ t` with `a_i ≡ b_{π i}`, acting by `PiTensorProduct.reindex`) form a basis
of `Hom_G(P, Q)`: they are linearly independent, and a linear map `P → Q` is `G`-equivariant
exactly when it lies in their span. The empty tensor is `F`, and for `r ≠ t` the Hom space is
zero.

Proved following the paper (`family:finite-tensor-maps`): the matching permutations are linearly
independent (`reindex_linearIndependent`) and equivariant (`reindex_twistTensorAct`), and they span
the equivariant maps (`finite_tensor_maps_span`). -/
theorem family_finite_tensor_maps {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] (n r t : ℕ) (hn : r + t + 2 ≤ n)
    (a : Fin r → ℕ) (b : Fin t → ℕ) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G) :
    let f := Nat.log p (Fintype.card K)
    let permMap : {π : Fin r ≃ Fin t // ∀ i, a i % f = b (π i) % f} →
        (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F) :=
      fun π => (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π.1).toLinearMap
    LinearIndependent F permMap ∧
      ∀ φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F),
        (∀ g ∈ G, φ ∘ₗ twistTensorAct (K := K) p n r a g = twistTensorAct (K := K) p n t b g ∘ₗ φ) ↔
          φ ∈ Submodule.span F (Set.range permMap) := by
  intro f permMap
  exact ⟨reindex_linearIndependent (F := F) (n := n) (by omega) _, fun φ =>
    ⟨fun hφ => finite_tensor_maps_span n r t hn a b G hG φ hφ,
      fun hφ g _ => span_reindex_equivariant a b φ hφ g⟩⟩

/-- **`family:finite-gl`**, Hom assertions (ii) and (iii): if `n ≥ 10`, for every
intermediate group `SL_n(K) ≤ G ≤ GL(n, K)`, the `G`-maps between tensor products of twisted
natural modules `V^{[a_i]}`, `V = K^n`, without dual factors and of total length at most four have
as a basis the permutation matchings of equal field twists; in particular tensor products of
different lengths have no nonzero maps. These are the finite evaluations of the ordinary-functor
Hom spaces (`family:finite-gl`). This is the case `F = K` of `family_finite_tensor_maps`. The Hom
analogues with dual factors that (iii) also asserts (`family:finite-gl`, "moving dual positions
across Hom") are `family_finite_gl_hom_dual` (`F1ClCoh/FiniteGlDual.lean`); for the vanishing of
invariants the tensor-duality step is also `glTensor_H0Zero_of_hom_zero`. -/
theorem family_finite_gl_hom {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 10 ≤ n) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G) (r t : ℕ)
    (hrt : r + t ≤ 4) (a : Fin r → ℕ) (b : Fin t → ℕ) :
    let f := Nat.log p (Fintype.card K)
    let permMap : {π : Fin r ≃ Fin t // ∀ i, a i % f = b (π i) % f} →
        (⨂[K] _ : Fin r, Fin n → K) →ₗ[K] (⨂[K] _ : Fin t, Fin n → K) :=
      fun π => (PiTensorProduct.reindex K (fun _ : Fin r => Fin n → K) π.1).toLinearMap
    LinearIndependent K permMap ∧
      ∀ φ : (⨂[K] _ : Fin r, Fin n → K) →ₗ[K] (⨂[K] _ : Fin t, Fin n → K),
        (∀ g ∈ G, φ ∘ₗ twistTensorAct (K := K) p n r a g = twistTensorAct (K := K) p n t b g ∘ₗ φ) ↔
          φ ∈ Submodule.span K (Set.range permMap) :=
  family_finite_tensor_maps (K := K) (F := K) n r t (by omega) a b G hG

/-! ## Moving dual positions across Hom -/

/-- Tensor duality for invariants (`family:finite-gl`, `tensor:gl-cohomology`): the invariants of a tensor
product `⨂_{covariant} V^{[b_j]} ⊗ ⨂_{dual} (V^{[a_i]})^*` are the `G`-maps
`⨂_{dual} V^{[a_i]} → ⨂_{covariant} V^{[b_j]}`. Here only the consequence used in the paper is
stated: if every such `G`-map vanishes, the tensor module `glTensorRep p n [c]` of the component `c`
(Kronecker coordinates) has no nonzero `G`-invariants.

Proved (`P6bDerTr.h0Zero_of_hom_zero`): the Kronecker coordinates are words on the positions of
`c` (`P6bDerTr.compMat_word`), split into words `u` on the dual and `v` on the covariant positions
(`P6bDerTr.exists_split`). An invariant `x` defines the map
`φ(⨂_i m_i) = Σ_{u,v} x(u, v) (∏_i m_i(u_i)) e_v`; with the transpose-inverse matrices on the dual
positions, the invariance of `x` is the equation `B(g) φ A(g)⁻¹ = φ`, so `φ` is a `G`-map, hence
zero, and its values on basis tensors are the coordinates of `x`. -/
theorem glTensor_H0Zero_of_hom_zero {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {n : ℕ} (G : Subgroup (GL (Fin n) K)) (c : Component)
    (h : ∀ φ : (⨂[K] _ : Fin (c.filter (·.dual)).length, Fin n → K) →ₗ[K]
        (⨂[K] _ : Fin (c.filter (fun x => !x.dual)).length, Fin n → K),
      (∀ g ∈ G, φ ∘ₗ twistTensorAct (K := K) p n _ (fun i => ((c.filter (·.dual)).get i).twist) g =
        twistTensorAct (K := K) p n _ (fun j => ((c.filter (fun x => !x.dual)).get j).twist) g ∘ₗ
          φ) → φ = 0) :
    H0Zero ((glTensorRep (K := K) (F := K) p n [c]).comp G.subtype) := by
  obtain ⟨e, hl, hr⟩ := P6bDerTr.exists_split c
  refine P6bDerTr.h0Zero_of_hom_zero G c e _ _ (fun i => ?_) (fun j => ?_) h
  · rw [hl i]
    exact ⟨(List.mem_filter.1 (List.get_mem _ i)).2, rfl⟩
  · rw [hr j]
    exact ⟨by simpa using (List.mem_filter.1 (List.get_mem _ j)).2, rfl⟩

/-! ## Matrix and vector models of short tensor products -/

section Bridges

variable {F : Type} [Field F]

/-- Coefficients of a word-basis reindexing: `(reindex π z)_w = z_{w ∘ π}`. -/
theorem wordBasis_repr_reindex {n r t : ℕ} (π : Fin r ≃ Fin t) (z : ⨂[F] _ : Fin r, Fin n → F)
    (w : Fin t → Fin n) :
    (wordBasis F n t).repr (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π z) w =
      (wordBasis F n r).repr z (w ∘ π) := by
  classical
  have key : ((wordBasis F n t).coord w).comp
      (PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π).toLinearMap =
      (wordBasis F n r).coord (w ∘ π) := by
    refine (wordBasis F n r).ext fun u => ?_
    have hre : PiTensorProduct.reindex F (fun _ : Fin r => Fin n → F) π (wordBasis F n r u) =
        wordBasis F n t (u ∘ π.symm) := by
      rw [wordBasis_apply, wordBasis_apply, PiTensorProduct.reindex_tprod]
      rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hre, Module.Basis.coord_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (Equiv.comp_symm_eq π w u) rfl rfl
  simpa using LinearMap.congr_fun key z

/-- Matrices as coefficient functions on words of length two. -/
def matWord (m : ℕ) : Matrix (Fin m) (Fin m) F ≃ₗ[F] ((Fin 2 → Fin m) → F) where
  toFun X w := X (w 0) (w 1)
  invFun z := Matrix.of fun i j => z ![i, j]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext i j; simp
  right_inv z := by
    funext w
    simp only [Matrix.of_apply]
    congr 1
    funext k
    fin_cases k <;> rfl

/-- `E ⊗ E ≅ Mat_m(F)`, `e_i ⊗ e_j ↦ E_{ij}`. -/
noncomputable def matTensor (m : ℕ) : Matrix (Fin m) (Fin m) F ≃ₗ[F] ⨂[F] _ : Fin 2, Fin m → F :=
  (matWord m).trans (wordBasis F m 2).equivFun.symm

theorem matTensor_repr (m : ℕ) (X : Matrix (Fin m) (Fin m) F) (w : Fin 2 → Fin m) :
    (wordBasis F m 2).repr (matTensor m X) w = X (w 0) (w 1) := by
  rw [← Module.Basis.equivFun_apply, matTensor, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- `X ↦ A X Bᵀ` is `A ⊗ B` on `E ⊗ E`. -/
theorem matTensor_mul (m : ℕ) (A : Fin 2 → Matrix (Fin m) (Fin m) F)
    (X : Matrix (Fin m) (Fin m) F) :
    matTensor m (A 0 * X * (A 1)ᵀ) =
      PiTensorProduct.map (fun k => Matrix.toLin' (A k)) (matTensor m X) := by
  apply (wordBasis F m 2).repr.injective
  ext w
  rw [wordBasis_repr_map, matTensor_repr]
  simp only [matTensor_repr, Fin.prod_univ_two]
  rw [← (piFinTwoEquiv fun _ => Fin m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.cons_zero, Fin.cons_one]
  ring

/-- Vectors as coefficient functions on words of length one. -/
def vecWord (m : ℕ) : (Fin m → F) ≃ₗ[F] ((Fin 1 → Fin m) → F) where
  toFun v w := v (w 0)
  invFun z i := z ![i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := rfl
  right_inv z := by
    funext w
    simp only
    congr 1
    funext k
    fin_cases k
    rfl

/-- `E ≅ ⨂_{k<1} E`. -/
noncomputable def vecTensor (m : ℕ) : (Fin m → F) ≃ₗ[F] ⨂[F] _ : Fin 1, Fin m → F :=
  (vecWord m).trans (wordBasis F m 1).equivFun.symm

theorem vecTensor_repr (m : ℕ) (v : Fin m → F) (w : Fin 1 → Fin m) :
    (wordBasis F m 1).repr (vecTensor m v) w = v (w 0) := by
  rw [← Module.Basis.equivFun_apply, vecTensor, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem vecTensor_mulVec (m : ℕ) (A : Fin 1 → Matrix (Fin m) (Fin m) F) (v : Fin m → F) :
    vecTensor m (A 0 *ᵥ v) = PiTensorProduct.map (fun k => Matrix.toLin' (A k)) (vecTensor m v) := by
  apply (wordBasis F m 1).repr.injective
  ext w
  rw [wordBasis_repr_map, vecTensor_repr]
  simp only [vecTensor_repr, Fin.prod_univ_one]
  rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
  simp [Matrix.mulVec, dotProduct]

/-- The two permutations of the positions of `E ⊗ E` are the identity and the transpose. -/
theorem matTensor_symm_reindex (m : ℕ) (π : Fin 2 ≃ Fin 2) (X : Matrix (Fin m) (Fin m) F) :
    (matTensor m).symm (PiTensorProduct.reindex F (fun _ : Fin 2 => Fin m → F) π (matTensor m X)) =
      if π 0 = 0 then X else Xᵀ := by
  apply (matTensor (F := F) m).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (wordBasis F m 2).repr.injective
  ext w
  rw [wordBasis_repr_reindex, matTensor_repr]
  have h01 : π 0 ≠ π 1 := fun h => by simpa using π.injective h
  split_ifs with h0
  · have h1 : π 1 = 1 := by
      rcases Fin.exists_fin_two.1 ⟨π 1, rfl⟩ with h | h
      · exact absurd (h0.trans h.symm) h01
      · exact h
    rw [matTensor_repr]
    simp [h0, h1]
  · have h0' : π 0 = 1 := by
      rcases Fin.exists_fin_two.1 ⟨π 0, rfl⟩ with h | h
      · exact absurd h h0
      · exact h
    have h1 : π 1 = 0 := by
      rcases Fin.exists_fin_two.1 ⟨π 1, rfl⟩ with h | h
      · exact h
      · exact absurd (h0'.trans h.symm) h01
    rw [matTensor_repr]
    simp [h0', h1]

end Bridges

section ShortHoms

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- `G`-maps `E^{[s]} ⊗ E^{[s]} → E^{[a]} ⊗ E^{[b]}` in the matrix model (`n ≥ 6`): they are
`X ↦ c₁ X + c₂ Xᵀ`, and zero unless `a ≡ b ≡ s` modulo `[K : F_p]` (the case `r = t = 2` of
`family:finite-tensor-maps`). -/
theorem mat_hom_classify {m : ℕ} (hm : 6 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a b : ℕ) (Φ : Matrix (Fin m) (Fin m) F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hΦ : ∀ g ∈ G, ∀ X, Φ (glTwistF p m s g * X * (glTwistF p m s g)ᵀ) =
      glTwistF p m a g * Φ X * (glTwistF p m b g)ᵀ) :
    (¬ (a % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K) ∧
        b % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K)) → Φ = 0) ∧
      ∃ c₁ c₂ : F, ∀ X, Φ X = c₁ • X + c₂ • Xᵀ := by
  classical
  set f := Nat.log p (Fintype.card K) with hf
  set Ψ := (matTensor (F := F) m).toLinearMap ∘ₗ Φ ∘ₗ (matTensor (F := F) m).symm.toLinearMap
    with hΨ
  have hact : ∀ (c d : ℕ) (g : GL (Fin m) K) (X : Matrix (Fin m) (Fin m) F),
      matTensor m (glTwistF p m c g * X * (glTwistF p m d g)ᵀ) =
        twistTensorAct (K := K) p m 2 ![c, d] g (matTensor m X) := by
    intro c d g X
    have := matTensor_mul m ![glTwistF (K := K) (F := F) p m c g, glTwistF p m d g] X
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, twistTensorAct]
    congr 2
    funext k
    fin_cases k <;> rfl
  have hΨeq : ∀ g ∈ G, Ψ ∘ₗ twistTensorAct (K := K) p m 2 ![s, s] g =
      twistTensorAct (K := K) p m 2 ![a, b] g ∘ₗ Ψ := by
    intro g hg
    refine LinearMap.ext fun z => ?_
    obtain ⟨X, rfl⟩ := (matTensor (F := F) m).surjective z
    simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ← hact, hΦ g hg]
  have hspan := (family_finite_tensor_maps (K := K) (F := F) m 2 2 (by omega) ![s, s] ![a, b] G
    hG).2 Ψ |>.1 hΨeq
  have hΦΨ : ∀ X, Φ X = (matTensor (F := F) m).symm (Ψ (matTensor m X)) := fun X => by
    simp [hΨ]
  refine ⟨fun hab => ?_, ?_⟩
  · have hempty : IsEmpty {π : Fin 2 ≃ Fin 2 // ∀ i, ![s, s] i % f = ![a, b] (π i) % f} := by
      refine ⟨fun ⟨π, hπ⟩ => hab ?_⟩
      have h01 : π 0 ≠ π 1 := fun h => by simpa using π.injective h
      have e0 := hπ 0
      have e1 := hπ 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      rcases Fin.exists_fin_two.1 ⟨π 0, rfl⟩ with h0 | h0 <;>
        rcases Fin.exists_fin_two.1 ⟨π 1, rfl⟩ with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · rw [h0] at e0; rw [h1] at e1; exact ⟨e0.symm, e1.symm⟩
      · rw [h0] at e0; rw [h1] at e1; exact ⟨e1.symm, e0.symm⟩
      · exact absurd (h0.trans h1.symm) h01
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hspan
    refine LinearMap.ext fun X => ?_
    rw [hΦΨ, hspan, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hspan
    refine ⟨∑ π, if (π.1 0 = 0) then c π else 0, ∑ π, if (π.1 0 = 0) then 0 else c π,
      fun X => ?_⟩
    rw [hΦΨ, ← hc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      map_sum, map_smul, matTensor_symm_reindex, Finset.sum_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs <;> simp

/-- `G`-maps between tensor products of different lengths vanish (`family:finite-tensor-maps`). -/
theorem tensor_hom_zero_of_ne {n r t : ℕ} (hrt : r ≠ t) (hn : r + t + 2 ≤ n)
    (a : Fin r → ℕ) (b : Fin t → ℕ) (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (⨂[F] _ : Fin t, Fin n → F))
    (hφ : ∀ g ∈ G, φ ∘ₗ twistTensorAct (K := K) p n r a g =
      twistTensorAct (K := K) p n t b g ∘ₗ φ) : φ = 0 := by
  have h := (family_finite_tensor_maps (K := K) (F := F) n r t hn a b G hG).2 φ |>.1 hφ
  have hempty : IsEmpty (Fin r ≃ Fin t) := ⟨fun e => hrt (Fin.equiv_iff_eq.1 ⟨e⟩)⟩
  rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h

omit [Fintype K] in
theorem matTensor_act {m : ℕ} (c d : ℕ) (g : GL (Fin m) K) (X : Matrix (Fin m) (Fin m) F) :
    matTensor m (glTwistF p m c g * X * (glTwistF p m d g)ᵀ) =
      twistTensorAct (K := K) p m 2 ![c, d] g (matTensor m X) := by
  have := matTensor_mul m ![glTwistF (K := K) (F := F) p m c g, glTwistF p m d g] X
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this, twistTensorAct]
  congr 2
  funext k
  fin_cases k <;> rfl

omit [Fintype K] in
theorem vecTensor_act {m : ℕ} (c : ℕ) (g : GL (Fin m) K) (v : Fin m → F) :
    vecTensor m (glTwistF p m c g *ᵥ v) = twistTensorAct (K := K) p m 1 ![c] g (vecTensor m v) := by
  have := vecTensor_mulVec m ![glTwistF (K := K) (F := F) p m c g] v
  simp only [Matrix.cons_val_zero] at this
  rw [this, twistTensorAct]
  congr 2
  funext k
  fin_cases k
  rfl

/-- `G`-maps `E^{[s]} ⊗ E^{[s]} → E^{[a]}` vanish (`m ≥ 5`). -/
theorem mat_vec_hom_zero {m : ℕ} (hm : 5 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a : ℕ) (Φ : Matrix (Fin m) (Fin m) F →ₗ[F] (Fin m → F))
    (hΦ : ∀ g ∈ G, ∀ X, Φ (glTwistF p m s g * X * (glTwistF p m s g)ᵀ) =
      glTwistF p m a g *ᵥ Φ X) : Φ = 0 := by
  set Ψ := (vecTensor (F := F) m).toLinearMap ∘ₗ Φ ∘ₗ (matTensor (F := F) m).symm.toLinearMap
    with hΨ
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega) ![s, s] ![a] G hG Ψ
    (fun g hg => LinearMap.ext fun z => by
      obtain ⟨X, rfl⟩ := (matTensor (F := F) m).surjective z
      simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        ← matTensor_act, hΦ g hg, vecTensor_act])
  refine LinearMap.ext fun X => ?_
  have := LinearMap.congr_fun hΨ0 (matTensor m X)
  simpa [hΨ] using this

/-- `G`-maps `E^{[s]} → E^{[a]} ⊗ E^{[b]}` vanish (`m ≥ 5`). -/
theorem vec_mat_hom_zero {m : ℕ} (hm : 5 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a b : ℕ) (Φ : (Fin m → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hΦ : ∀ g ∈ G, ∀ v, Φ (glTwistF p m s g *ᵥ v) =
      glTwistF p m a g * Φ v * (glTwistF p m b g)ᵀ) : Φ = 0 := by
  set Ψ := (matTensor (F := F) m).toLinearMap ∘ₗ Φ ∘ₗ (vecTensor (F := F) m).symm.toLinearMap
    with hΨ
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega) ![s] ![a, b] G hG Ψ
    (fun g hg => LinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := (vecTensor (F := F) m).surjective z
      simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        ← vecTensor_act, hΦ g hg, matTensor_act])
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun hΨ0 (vecTensor m v)
  simpa [hΨ] using this

end ShortHoms

section DualMoves

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

omit [Fintype K] in
theorem glTwistF_inv_mul (n a : ℕ) (g : GL (Fin n) K) :
    (glTwistF (K := K) (F := F) p n a g)⁻¹ * glTwistF p n a g = 1 := by
  have h : glTwistF (K := K) (F := F) p n a g * glTwistF p n a g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [Matrix.inv_eq_right_inv h, ← map_mul, inv_mul_cancel, map_one]

omit [Fintype K] in
theorem glTwistF_mul_inv (n a : ℕ) (g : GL (Fin n) K) :
    glTwistF (K := K) (F := F) p n a g * (glTwistF p n a g)⁻¹ = 1 := by
  have h : glTwistF (K := K) (F := F) p n a g * glTwistF p n a g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [Matrix.inv_eq_right_inv h, h]

omit [Fintype K] in
theorem twistTensorAct_tprod' {n r : ℕ} (s : Fin r → ℕ) (g : GL (Fin n) K)
    (v : Fin r → Fin n → F) :
    twistTensorAct (K := K) p n r s g (PiTensorProduct.tprod F v) =
      PiTensorProduct.tprod F fun k => glTwistF p n (s k) g *ᵥ v k := by
  simp [twistTensorAct, Matrix.toLin'_apply]

omit [Fintype K] in
/-- A linear map vanishing on all pure tensors vanishes. -/
theorem eq_zero_of_tprod {r : ℕ} {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N]
    [Module F N] (φ : (⨂[F] _ : Fin r, M) →ₗ[F] N)
    (h : ∀ v : Fin r → M, φ (PiTensorProduct.tprod F v) = 0) : φ = 0 :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by simpa using h v)

/-- Moving the dual factor of a target `E^{[a]*} ⊗ E^{[b]}` (matrices, `g` acting by
`X ↦ A^{-T} X Bᵀ`) to the source: a `G`-map from a tensor product of `r ≥ 1` twisted natural
modules to such a target is zero, since `X ↦ (v ↦ Xᵀ v)` turns it into a `G`-map from a tensor
product of length `r + 1` to one of length `1` (`family:parabolic-hom`). -/
theorem dual_left_hom_zero {n r : ℕ} (hr : 1 ≤ r) (hn : r + 4 ≤ n) (s : Fin r → ℕ) (a b : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
    (hφ : ∀ g ∈ G, ∀ z, φ (twistTensorAct (K := K) p n r s g z) =
      ((glTwistF p n a g)⁻¹)ᵀ * φ z * (glTwistF p n b g)ᵀ) : φ = 0 := by
  classical
  let L : Matrix (Fin n) (Fin n) F →ₗ[F] ((Fin n → F) →ₗ[F] (Fin n → F)) :=
    Matrix.toLin'.toLinearMap ∘ₗ (Matrix.transposeLinearEquiv (Fin n) (Fin n) F F).toLinearMap
  have hL : ∀ X v, L X v = Xᵀ *ᵥ v := fun X v => rfl
  let μ : (Fin (r + 1) → Fin n → F) →ₘₗ[F] (Fin n → F) :=
    ((L ∘ₗ φ).compMultilinearMap (PiTensorProduct.tprod F)).uncurryRight
  have hμ : ∀ v, μ v = (φ (PiTensorProduct.tprod F (Fin.init v)))ᵀ *ᵥ v (Fin.last r) := fun v => by
    simp [μ, MultilinearMap.uncurryRight_apply, hL]
  let Ψ := PiTensorProduct.lift ((vecTensor (F := F) n).toLinearMap.compMultilinearMap μ)
  have hΨ : ∀ v, Ψ (PiTensorProduct.tprod F v) = vecTensor n (μ v) := fun v => by
    simp [Ψ]
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega) (Fin.snoc s a) ![b] G hG Ψ
    fun g hg => PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, twistTensorAct_tprod',
        hΨ, hμ]
      rw [← vecTensor_act]
      congr 1
      have hinit : Fin.init (fun k => glTwistF (K := K) (F := F) p n (Fin.snoc (α := fun _ => ℕ) s a k) g *ᵥ v k) =
          fun i => glTwistF (K := K) (F := F) p n (s i) g *ᵥ Fin.init v i := by
        funext i
        simp [Fin.init]
      rw [hinit, ← twistTensorAct_tprod', hφ g hg, Fin.snoc_last]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, glTwistF_inv_mul, Matrix.mul_one])
  refine eq_zero_of_tprod φ fun w => ?_
  ext i j
  have h1 := LinearMap.congr_fun hΨ0 (PiTensorProduct.tprod F (Fin.snoc w (Pi.single i 1)))
  rw [hΨ, LinearMap.zero_apply, ← map_zero (vecTensor (F := F) n)] at h1
  have h2 := congrFun ((vecTensor (F := F) n).injective h1) j
  rw [hμ, Fin.init_snoc, Fin.snoc_last, Matrix.mulVec_single_one] at h2
  simpa using h2

/-- Moving the dual factor of a target `E^{[a]} ⊗ E^{[b]*}` (`X ↦ A X B^{-1}`) to the source: a
`G`-map from a tensor product of `r ≥ 1` twisted natural modules to it is zero
(`family:parabolic-hom`). -/
theorem dual_right_hom_zero {n r : ℕ} (hr : 1 ≤ r) (hn : r + 4 ≤ n) (s : Fin r → ℕ) (a b : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
    (hφ : ∀ g ∈ G, ∀ z, φ (twistTensorAct (K := K) p n r s g z) =
      glTwistF p n a g * φ z * (((glTwistF p n b g)⁻¹)ᵀ)ᵀ) : φ = 0 := by
  classical
  let L : Matrix (Fin n) (Fin n) F →ₗ[F] ((Fin n → F) →ₗ[F] (Fin n → F)) :=
    Matrix.toLin'.toLinearMap
  have hL : ∀ X v, L X v = X *ᵥ v := fun X v => rfl
  let μ : (Fin (r + 1) → Fin n → F) →ₘₗ[F] (Fin n → F) :=
    ((L ∘ₗ φ).compMultilinearMap (PiTensorProduct.tprod F)).uncurryRight
  have hμ : ∀ v, μ v = φ (PiTensorProduct.tprod F (Fin.init v)) *ᵥ v (Fin.last r) := fun v => by
    simp [μ, MultilinearMap.uncurryRight_apply, hL]
  let Ψ := PiTensorProduct.lift ((vecTensor (F := F) n).toLinearMap.compMultilinearMap μ)
  have hΨ : ∀ v, Ψ (PiTensorProduct.tprod F v) = vecTensor n (μ v) := fun v => by
    simp [Ψ]
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega) (Fin.snoc s b) ![a] G hG Ψ
    fun g hg => PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, twistTensorAct_tprod',
        hΨ, hμ]
      rw [← vecTensor_act]
      congr 1
      have hinit : Fin.init (fun k => glTwistF (K := K) (F := F) p n (Fin.snoc (α := fun _ => ℕ) s b k) g *ᵥ v k) =
          fun i => glTwistF (K := K) (F := F) p n (s i) g *ᵥ Fin.init v i := by
        funext i
        simp [Fin.init]
      rw [hinit, ← twistTensorAct_tprod', hφ g hg, Fin.snoc_last]
      simp only [Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        glTwistF_inv_mul, Matrix.mul_one])
  refine eq_zero_of_tprod φ fun w => ?_
  ext i j
  have h1 := LinearMap.congr_fun hΨ0 (PiTensorProduct.tprod F (Fin.snoc w (Pi.single j 1)))
  rw [hΨ, LinearMap.zero_apply, ← map_zero (vecTensor (F := F) n)] at h1
  have h2 := congrFun ((vecTensor (F := F) n).injective h1) i
  rw [hμ, Fin.init_snoc, Fin.snoc_last, Matrix.mulVec_single_one] at h2
  simpa using h2

omit [Fintype K] in
theorem twistTensorAct_zero (n : ℕ) (b : Fin 0 → ℕ) (g : GL (Fin n) K)
    (z : ⨂[F] _ : Fin 0, Fin n → F) : twistTensorAct (K := K) p n 0 b g z = z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, twistTensorAct_tprod']
    congr 2
    funext i
    exact i.elim0
  | add x y hx hy => rw [map_add, hx, hy]

theorem dotProduct_mulVec_left {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v w : Fin n → F) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Moving both dual factors of a target `E^{[a]*} ⊗ E^{[b]*}` (`X ↦ A^{-T} X B^{-1}`) to the
source: a `G`-map from a tensor product of `r` twisted natural modules to it is zero, since
`X ↦ (v, w) ↦ vᵀ X w` turns it into an invariant linear form on a tensor product of length
`r + 2` (`family:parabolic-hom`). -/
theorem dual_both_hom_zero {n r : ℕ} (hn : r + 4 ≤ n) (s : Fin r → ℕ) (a b : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
    (hφ : ∀ g ∈ G, ∀ z, φ (twistTensorAct (K := K) p n r s g z) =
      ((glTwistF p n a g)⁻¹)ᵀ * φ z * (((glTwistF p n b g)⁻¹)ᵀ)ᵀ) : φ = 0 := by
  classical
  let B : Matrix (Fin n) (Fin n) F →ₗ[F] ((Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) :=
    (Matrix.toLinearMap₂' F).toLinearMap
  have hB : ∀ X v w, B X v w = v ⬝ᵥ (X *ᵥ w) := fun X v w => Matrix.toLinearMap₂'_apply' X v w
  let μ : (Fin (r + 1 + 1) → Fin n → F) →ₘₗ[F] F :=
    (((B ∘ₗ φ).compMultilinearMap (PiTensorProduct.tprod F)).uncurryRight).uncurryRight
  have hμ : ∀ v, μ v = v (Fin.castSucc (Fin.last r)) ⬝ᵥ
      (φ (PiTensorProduct.tprod F (Fin.init (Fin.init v))) *ᵥ v (Fin.last (r + 1))) := fun v => by
    simp [μ, MultilinearMap.uncurryRight_apply, hB, Fin.init]
  let Ψ := PiTensorProduct.lift
    ((PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 => Fin n → F) (Fin 0)).symm.toLinearMap.compMultilinearMap μ)
  have hΨ : ∀ v, Ψ (PiTensorProduct.tprod F v) =
      (PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 => Fin n → F) (Fin 0)).symm (μ v) :=
    fun v => by simp [Ψ]
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega)
    (Fin.snoc (Fin.snoc (α := fun _ => ℕ) s a) b) Fin.elim0 G hG Ψ
    fun g hg => PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, twistTensorAct_tprod',
        hΨ, twistTensorAct_zero]
      congr 1
      rw [hμ, hμ]
      have hinit : Fin.init (Fin.init fun k => glTwistF (K := K) (F := F) p n
            (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) s a) b k) g *ᵥ v k) =
          fun i => glTwistF (K := K) (F := F) p n (s i) g *ᵥ Fin.init (Fin.init v) i := by
        funext i
        simp [Fin.init]
      rw [hinit, ← twistTensorAct_tprod', hφ g hg]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, glTwistF_inv_mul, Matrix.mul_one]
      rw [dotProduct_mulVec_left, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, glTwistF_inv_mul, Matrix.transpose_one, Matrix.one_mulVec])
  refine eq_zero_of_tprod φ fun w => ?_
  ext i j
  have h1 := LinearMap.congr_fun hΨ0
    (PiTensorProduct.tprod F (Fin.snoc (Fin.snoc w (Pi.single i 1)) (Pi.single j 1)))
  rw [hΨ, LinearMap.zero_apply, ← map_zero (PiTensorProduct.isEmptyEquiv (R := F)
    (s := fun _ : Fin 0 => Fin n → F) (Fin 0)).symm] at h1
  have h2 := (PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 => Fin n → F)
    (Fin 0)).symm.injective h1
  rw [hμ, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last,
    Matrix.mulVec_single_one] at h2
  simpa using h2

/-- The three dual-target cases at once. -/
theorem dual_any_hom_zero {n r : ℕ} (hr : 1 ≤ r) (hn : r + 4 ≤ n) (s : Fin r → ℕ) (a b : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
    (L R : GL (Fin n) K → Matrix (Fin n) (Fin n) F)
    (hLR : (L = (fun g => ((glTwistF p n a g)⁻¹)ᵀ) ∧ R = fun g => glTwistF p n b g) ∨
      (L = (fun g => glTwistF p n a g) ∧ R = fun g => ((glTwistF p n b g)⁻¹)ᵀ) ∨
      (L = (fun g => ((glTwistF p n a g)⁻¹)ᵀ) ∧ R = fun g => ((glTwistF p n b g)⁻¹)ᵀ))
    (hφ : ∀ g ∈ G, ∀ z, φ (twistTensorAct (K := K) p n r s g z) = L g * φ z * (R g)ᵀ) :
    φ = 0 := by
  rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dual_left_hom_zero hr hn s a b G hG φ hφ
  · exact dual_right_hom_zero hr hn s a b G hG φ hφ
  · exact dual_both_hom_zero hn s a b G hG φ hφ

end DualMoves

/-! ## `family:parabolic-hom` -/

section ParabolicHom

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Symmetric matrices `Γ²E = (E ⊗ E)^{swap}` (`family:parabolic-hom`). -/
def gammaSq (m : ℕ) : Submodule F (Matrix (Fin m) (Fin m) F) where
  carrier := {X | Xᵀ = X}
  add_mem' hX hY := by simp_all [Matrix.transpose_add]
  zero_mem' := by simp
  smul_mem' c X hX := by simp_all [Matrix.transpose_smul]

/-- The two-sided action `X ↦ A(g) X B(g)ᵀ` of `E^{[a]} ⊗ E^{[b]}` (or with duals). -/
def TwoSidedEquivariant {G : Type*} [Group G] {m : ℕ} (P : Submodule F (Matrix (Fin m) (Fin m) F))
    (S A B : G → Matrix (Fin m) (Fin m) F) (φ : P →ₗ[F] Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ g (X : P) (hX : S g * (X : Matrix (Fin m) (Fin m) F) * (S g)ᵀ ∈ P),
    φ ⟨S g * (X : Matrix (Fin m) (Fin m) F) * (S g)ᵀ, hX⟩ = A g * φ X * (B g)ᵀ

end ParabolicHom

section ParabolicProof

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- The quotient `T → Λ²`, `X ↦ X - Xᵀ`, onto the alternating matrices. -/
noncomputable def qAlt (m : ℕ) : Matrix (Fin m) (Fin m) F →ₗ[F] antiSub (F := F) m :=
  LinearMap.rangeRestrict _

@[simp] theorem qAlt_coe (m : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    ((qAlt m X : antiSub (F := F) m) : Matrix (Fin m) (Fin m) F) = X - Xᵀ := rfl

theorem qAlt_surjective (m : ℕ) : Function.Surjective (qAlt (F := F) m) :=
  LinearMap.surjective_rangeRestrict _

theorem mem_antiSub_sandwich {m : ℕ} (A Y : Matrix (Fin m) (Fin m) F) (hY : Y ∈ antiSub (F := F) m) :
    A * Y * Aᵀ ∈ antiSub (F := F) m := by
  obtain ⟨Z, rfl⟩ := hY
  refine ⟨A * Z * Aᵀ, ?_⟩
  simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem mem_gammaSq_sandwich {m : ℕ} (A Y : Matrix (Fin m) (Fin m) F)
    (hY : Y ∈ gammaSq (F := F) m) : A * Y * Aᵀ ∈ gammaSq (F := F) m := by
  change (A * Y * Aᵀ)ᵀ = A * Y * Aᵀ
  change Yᵀ = Y at hY
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY,
    Matrix.mul_assoc]

/-- The quotient `T → Γ²`, `X ↦ X + Xᵀ` (onto in odd characteristic). -/
noncomputable def qSym (m : ℕ) : Matrix (Fin m) (Fin m) F →ₗ[F] gammaSq (F := F) m :=
  LinearMap.codRestrict _ (LinearMap.id + (Matrix.transposeLinearEquiv (Fin m) (Fin m) F F).toLinearMap)
    fun X => by
      change (X + Xᵀ)ᵀ = X + Xᵀ
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

@[simp] theorem qSym_coe (m : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    ((qSym m X : gammaSq (F := F) m) : Matrix (Fin m) (Fin m) F) = X + Xᵀ := rfl

/-- The alternating case of (1) of `family:parabolic-hom` (`family:general-linear-cohomology-intertwining-maps`): precompose with
the quotient `T → Λ²`; `family:finite-tensor-maps` leaves `c₁ id + c₂ swap`, and killing `v ⊗ v`
forces `c₂ = -c₁`. -/
theorem parabolic_alt_iff {m : ℕ} (hm : 6 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a b : ℕ) (φ : antiSub (F := F) m →ₗ[F] Matrix (Fin m) (Fin m) F) :
    TwoSidedEquivariant (antiSub m) (fun g : G => glTwistF (F := F) p m s (g : GL (Fin m) K))
        (fun g : G => glTwistF p m a (g : GL (Fin m) K))
        (fun g : G => glTwistF p m b (g : GL (Fin m) K)) φ ↔
      (if a % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K) ∧
          b % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K) then
        ∃ c : F, φ = c • (antiSub m).subtype else φ = 0) := by
  classical
  have h0m : 0 < m := by omega
  constructor
  · intro hφ
    set Φ := φ ∘ₗ qAlt m with hΦdef
    have hΦq : ∀ X, Φ X = φ (qAlt m X) := fun X => rfl
    have hΦ : ∀ g ∈ G, ∀ X, Φ (glTwistF p m s g * X * (glTwistF p m s g)ᵀ) =
        glTwistF p m a g * Φ X * (glTwistF p m b g)ᵀ := by
      intro g hg X
      have h := hφ ⟨g, hg⟩ (qAlt m X)
        (mem_antiSub_sandwich _ _ (qAlt m X).2)
      rw [hΦq, hΦq, ← h]
      congr 1
      ext1
      simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    obtain ⟨h0, c₁, c₂, hc⟩ := mat_hom_classify (by omega) G hG s a b Φ hΦ
    split_ifs with hab
    · have hE : Φ (Matrix.single ⟨0, h0m⟩ ⟨0, h0m⟩ 1) = 0 := by
        rw [hΦq]
        convert map_zero φ
        ext1
        simp
      rw [hc] at hE
      have h00 := congrFun (congrFun hE ⟨0, h0m⟩) ⟨0, h0m⟩
      simp at h00
      refine ⟨c₁, LinearMap.ext fun y => ?_⟩
      obtain ⟨X, rfl⟩ := qAlt_surjective (F := F) m y
      rw [LinearMap.smul_apply, Submodule.subtype_apply, qAlt_coe, ← hΦq, hc,
        eq_neg_of_add_eq_zero_right h00]
      module
    · refine LinearMap.ext fun y => ?_
      obtain ⟨X, rfl⟩ := qAlt_surjective (F := F) m y
      rw [← hΦq, h0 hab]
      rfl
  · intro h g Y hY
    split_ifs at h with hab
    · obtain ⟨c, rfl⟩ := h
      dsimp only
      rw [glTwistF_eq_of_mod m a s hab.1, glTwistF_eq_of_mod m b s hab.2]
      simp
    · subst h
      simp

/-- In characteristic 2, a symmetric matrix with zero diagonal is alternating: `Y = U - Uᵀ` for its
strict upper triangle `U`. -/
theorem mem_antiSub_of_diag_zero [CharP F 2] {m : ℕ} (Y : Matrix (Fin m) (Fin m) F)
    (hY : Yᵀ = Y) (hd : ∀ i, Y i i = 0) : Y ∈ antiSub (F := F) m := by
  refine ⟨Matrix.of fun i j => if i < j then Y i j else 0, ?_⟩
  ext i j
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    Matrix.transposeLinearEquiv_apply, Matrix.sub_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp [hd]
  · have hji : Y j i = Y i j := by rw [← Matrix.transpose_apply Y i j, hY]
    simp [h, not_lt_of_gt h, hji, CharTwo.neg_eq]

theorem antiSub_le_gammaSq [CharP F 2] (m : ℕ) : antiSub (F := F) m ≤ gammaSq m := by
  rintro _ ⟨Z, rfl⟩
  change (Z - Zᵀ)ᵀ = Z - Zᵀ
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply]
  rw [← neg_sub, CharTwo.neg_eq]

/-- The divided-square case of (1) of `family:parabolic-hom` (`family:general-linear-cohomology-intertwining-maps`). In odd
characteristic, precompose with the quotient `T → Γ²`, `X ↦ X + Xᵀ`; in characteristic 2,
restriction to the exterior submodule determines the map, since the quotient `Γ²/Λ² ≅ E^{[s+1]}`
(the diagonal) has no nonzero maps to `E^{[a]} ⊗ E^{[b]}` by `family:finite-tensor-maps`. -/
theorem parabolic_gamma_iff [CharP F p] {m : ℕ} (hm : 6 ≤ m) (G : Subgroup (GL (Fin m) K))
    (hG : slG K m ≤ G) (s a b : ℕ) (φ : gammaSq (F := F) m →ₗ[F] Matrix (Fin m) (Fin m) F) :
    TwoSidedEquivariant (gammaSq m) (fun g : G => glTwistF (F := F) p m s (g : GL (Fin m) K))
        (fun g : G => glTwistF p m a (g : GL (Fin m) K))
        (fun g : G => glTwistF p m b (g : GL (Fin m) K)) φ ↔
      (if a % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K) ∧
          b % Nat.log p (Fintype.card K) = s % Nat.log p (Fintype.card K) then
        ∃ c : F, φ = c • (gammaSq m).subtype else φ = 0) := by
  classical
  have h0m : 0 < m := by omega
  have h1m : 1 < m := by omega
  constructor
  swap
  · intro h g Y hY
    split_ifs at h with hab
    · obtain ⟨c, rfl⟩ := h
      dsimp only
      rw [glTwistF_eq_of_mod m a s hab.1, glTwistF_eq_of_mod m b s hab.2]
      simp
    · subst h
      simp
  intro hφ
  by_cases hp2 : p = 2
  · subst hp2
    have hle := antiSub_le_gammaSq (F := F) m
    set φ' := φ ∘ₗ Submodule.inclusion hle with hφ'
    have hφ'eq : TwoSidedEquivariant (antiSub m)
        (fun g : G => glTwistF (F := F) 2 m s (g : GL (Fin m) K))
        (fun g : G => glTwistF 2 m a (g : GL (Fin m) K))
        (fun g : G => glTwistF 2 m b (g : GL (Fin m) K)) φ' := by
      intro g Y hY
      rw [hφ', LinearMap.comp_apply, LinearMap.comp_apply, ← hφ g (Submodule.inclusion hle Y)
        (hle hY)]
      rfl
    have h' := (parabolic_alt_iff hm G hG s a b φ').1 hφ'eq
    -- the scalar of the alternating insertion
    obtain ⟨c, hc, hc0⟩ : ∃ c : F, φ' = c • (antiSub m).subtype ∧
        (¬ (a % Nat.log 2 (Fintype.card K) = s % Nat.log 2 (Fintype.card K) ∧
          b % Nat.log 2 (Fintype.card K) = s % Nat.log 2 (Fintype.card K)) → c = 0) := by
      split_ifs at h' with hab
      · obtain ⟨c, hc⟩ := h'
        exact ⟨c, hc, fun h => absurd hab h⟩
      · exact ⟨0, by rw [h', zero_smul], fun _ => rfl⟩
    set ψ := φ - c • (gammaSq (F := F) m).subtype with hψ
    have hψalt : ∀ Y : gammaSq (F := F) m, (Y : Matrix (Fin m) (Fin m) F) ∈ antiSub (F := F) m →
        ψ Y = 0 := by
      intro Y hY
      have h1 : φ Y = c • (Y : Matrix (Fin m) (Fin m) F) := by
        have := LinearMap.congr_fun hc ⟨Y, hY⟩
        rw [hφ', LinearMap.comp_apply] at this
        exact this
      simp [hψ, h1]
    have hψd : ∀ Y : gammaSq (F := F) m, (∀ i, (Y : Matrix (Fin m) (Fin m) F) i i = 0) →
        ψ Y = 0 := fun Y hd => hψalt Y (mem_antiSub_of_diag_zero _ Y.2 hd)
    have hψeq : ∀ g ∈ G, ∀ (Y : gammaSq (F := F) m) (hY : glTwistF 2 m s g *
          (Y : Matrix (Fin m) (Fin m) F) * (glTwistF 2 m s g)ᵀ ∈ gammaSq (F := F) m),
        ψ ⟨_, hY⟩ = glTwistF 2 m a g * ψ Y * (glTwistF 2 m b g)ᵀ := by
      intro g hg Y hY
      rw [hψ, LinearMap.sub_apply, LinearMap.sub_apply, hφ ⟨g, hg⟩ Y hY]
      by_cases hab : a % Nat.log 2 (Fintype.card K) = s % Nat.log 2 (Fintype.card K) ∧
          b % Nat.log 2 (Fintype.card K) = s % Nat.log 2 (Fintype.card K)
      · simp [glTwistF_eq_of_mod m a s hab.1 (g : GL (Fin m) K),
          glTwistF_eq_of_mod m b s hab.2 (g : GL (Fin m) K),
          Matrix.mul_sub, Matrix.sub_mul]
      · rw [hc0 hab]
        simp
    -- the diagonal quotient `Γ² → E^{[s+1]}`
    let diagL : (Fin m → F) →ₗ[F] gammaSq (F := F) m :=
      LinearMap.codRestrict _ (Matrix.diagonalLinearMap (Fin m) F F) fun v => by
        change (Matrix.diagonal v)ᵀ = Matrix.diagonal v
        exact Matrix.diagonal_transpose v
    have hdiagL : ∀ v, ((diagL v : gammaSq (F := F) m) : Matrix (Fin m) (Fin m) F) =
        Matrix.diagonal v := fun v => rfl
    have hsq : ∀ (g : GL (Fin m) K) (i k : Fin m),
        glTwistF (F := F) 2 m (s + 1) g i k = (glTwistF (F := F) 2 m s g i k) ^ 2 := by
      intro g i k
      rw [glTwistF_apply, glTwistF_apply, ← map_pow, iterateFrobenius_def, iterateFrobenius_def,
        pow_succ, pow_mul]
    have hχ : ψ ∘ₗ diagL = 0 := by
      refine vec_mat_hom_zero (by omega) G hG (s + 1) a b (ψ ∘ₗ diagL) fun g hg v => ?_
      have hmem := mem_gammaSq_sandwich (glTwistF (K := K) (F := F) 2 m s g) _ (diagL v).2
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hψeq g hg (diagL v) hmem, ← sub_eq_zero,
        ← LinearMap.map_sub]
      refine hψd _ fun i => ?_
      · simp only [Submodule.coe_sub, hdiagL, Matrix.sub_apply, Matrix.diagonal_apply_eq,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hsq]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    have hψ0 : ψ = 0 := by
      refine LinearMap.ext fun Y => ?_
      have hd : ψ (diagL fun i => (Y : Matrix (Fin m) (Fin m) F) i i) = 0 :=
        LinearMap.congr_fun hχ _
      have hoff : ψ (Y - diagL fun i => (Y : Matrix (Fin m) (Fin m) F) i i) = 0 :=
        hψd _ fun i => by simp [hdiagL]
      rw [LinearMap.map_sub, hd, sub_zero] at hoff
      rw [hoff, LinearMap.zero_apply]
    have hφc : φ = c • (gammaSq (F := F) m).subtype := by
      rw [← sub_eq_zero]
      exact hψ0
    split_ifs with hab
    · exact ⟨c, hφc⟩
    · rw [hφc, hc0 hab, zero_smul]
  · -- odd characteristic: `T → Γ²` is onto
    have h2 : (2 : F) ≠ 0 := by
      intro h
      have := (CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
    have hqs : Function.Surjective (qSym (F := F) m) := fun Y => by
      refine ⟨(2 : F)⁻¹ • (Y : Matrix (Fin m) (Fin m) F), Subtype.ext ?_⟩
      rw [qSym_coe, Matrix.transpose_smul, show (Y : Matrix (Fin m) (Fin m) F)ᵀ = Y from Y.2,
        ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
    set Φ := φ ∘ₗ qSym m with hΦdef
    have hΦq : ∀ X, Φ X = φ (qSym m X) := fun X => rfl
    have hΦ : ∀ g ∈ G, ∀ X, Φ (glTwistF p m s g * X * (glTwistF p m s g)ᵀ) =
        glTwistF p m a g * Φ X * (glTwistF p m b g)ᵀ := by
      intro g hg X
      have h := hφ ⟨g, hg⟩ (qSym m X) (mem_gammaSq_sandwich _ _ (qSym m X).2)
      rw [hΦq, hΦq, ← h]
      congr 1
      ext1
      simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    obtain ⟨h0, c₁, c₂, hc⟩ := mat_hom_classify (by omega) G hG s a b Φ hΦ
    split_ifs with hab
    · set X0 : Matrix (Fin m) (Fin m) F :=
        Matrix.single ⟨0, h0m⟩ ⟨1, h1m⟩ 1 - Matrix.single ⟨1, h1m⟩ ⟨0, h0m⟩ 1 with hX0
      have hE : Φ X0 = 0 := by
        rw [hΦq]
        convert map_zero φ
        ext1
        simp only [qSym_coe, hX0, Matrix.transpose_sub, Matrix.transpose_single,
          Submodule.coe_zero]
        abel
      rw [hc] at hE
      have h01 := congrFun (congrFun hE ⟨0, h0m⟩) ⟨1, h1m⟩
      simp [hX0, Fin.ext_iff] at h01
      refine ⟨c₁, LinearMap.ext fun y => ?_⟩
      obtain ⟨X, rfl⟩ := hqs y
      rw [LinearMap.smul_apply, Submodule.subtype_apply, qSym_coe, ← hΦq, hc,
        show c₂ = c₁ by linear_combination -h01]
      module
    · refine LinearMap.ext fun y => ?_
      obtain ⟨X, rfl⟩ := hqs y
      rw [← hΦq, h0 hab]
      rfl

/-- (3) of `family:parabolic-hom`, alternating source (`family:general-linear-cohomology-intertwining-maps`): precompose with
`T → Λ²`; the lengths `2` and `1` differ. -/
theorem parabolic_alt_vec {m : ℕ} (hm : 5 ≤ m) (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G)
    (s a : ℕ) (φ : antiSub (F := F) m →ₗ[F] (Fin m → F))
    (hφ : ∀ (g : G) (X : antiSub (F := F) m) (hX : glTwistF (F := F) p m s (g : GL (Fin m) K) *
        (X : Matrix (Fin m) (Fin m) F) * (glTwistF p m s (g : GL (Fin m) K))ᵀ ∈ antiSub (F := F) m),
      φ ⟨_, hX⟩ = (glTwistF p m a (g : GL (Fin m) K)) *ᵥ φ X) : φ = 0 := by
  have hΦ := mat_vec_hom_zero hm G hG s a (φ ∘ₗ qAlt m) fun g hg X => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hφ ⟨g, hg⟩ (qAlt m X)
      (mem_antiSub_sandwich _ _ (qAlt m X).2)]
    congr 1
    ext1
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  refine LinearMap.ext fun y => ?_
  obtain ⟨X, rfl⟩ := qAlt_surjective (F := F) m y
  exact LinearMap.congr_fun hΦ X

/-- (3) of `family:parabolic-hom`, divided-square source in odd characteristic (`family:parabolic-hom`): `T → Γ²` is onto, and the lengths `2` and `1` differ. -/
theorem parabolic_gamma_vec [CharP F p] (hp : p ≠ 2) {m : ℕ} (hm : 5 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (s a : ℕ)
    (φ : gammaSq (F := F) m →ₗ[F] (Fin m → F))
    (hφ : ∀ (g : G) (X : gammaSq (F := F) m) (hX : glTwistF (F := F) p m s (g : GL (Fin m) K) *
        (X : Matrix (Fin m) (Fin m) F) * (glTwistF p m s (g : GL (Fin m) K))ᵀ ∈ gammaSq (F := F) m),
      φ ⟨_, hX⟩ = (glTwistF p m a (g : GL (Fin m) K)) *ᵥ φ X) : φ = 0 := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have hqs : Function.Surjective (qSym (F := F) m) := fun Y => by
    refine ⟨(2 : F)⁻¹ • (Y : Matrix (Fin m) (Fin m) F), Subtype.ext ?_⟩
    rw [qSym_coe, Matrix.transpose_smul, show (Y : Matrix (Fin m) (Fin m) F)ᵀ = Y from Y.2,
      ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  have hΦ := mat_vec_hom_zero hm G hG s a (φ ∘ₗ qSym m) fun g hg X => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hφ ⟨g, hg⟩ (qSym m X)
      (mem_gammaSq_sandwich _ _ (qSym m X).2)]
    congr 1
    ext1
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  refine LinearMap.ext fun y => ?_
  obtain ⟨X, rfl⟩ := hqs y
  exact LinearMap.congr_fun hΦ X

/-- Coordinates of an alternating matrix: zero diagonal and `Z_ij + Z_ji = 0`. -/
theorem coords_of_mem_antiSub {m : ℕ} {Z : Matrix (Fin m) (Fin m) F}
    (hZ : Z ∈ antiSub (F := F) m) : (∀ i, Z i i = 0) ∧ ∀ i j, Z i j + Z j i = 0 := by
  obtain ⟨W, rfl⟩ := hZ
  change (∀ i, (W - Wᵀ) i i = 0) ∧ ∀ i j, (W - Wᵀ) i j + (W - Wᵀ) j i = 0
  refine ⟨fun i => ?_, fun i j => ?_⟩ <;>
    simp only [Matrix.sub_apply, Matrix.transpose_apply] <;> ring

/-- A matrix with zero diagonal and `Z_ij + Z_ji = 0` is alternating. -/
theorem mem_antiSub_of_coords {m : ℕ} (Z : Matrix (Fin m) (Fin m) F) (hd : ∀ i, Z i i = 0)
    (ho : ∀ i j, Z i j + Z j i = 0) : Z ∈ antiSub (F := F) m := by
  refine ⟨Matrix.of fun i j => if i < j then Z i j else 0, ?_⟩
  change (Matrix.of fun i j => if i < j then Z i j else 0) -
    (Matrix.of fun i j => if i < j then Z i j else 0)ᵀ = Z
  ext i j
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp [hd]
  · simp only [not_lt_of_gt h, h, ↓reduceIte, zero_sub]
    linear_combination -(ho i j)

/-- The entries of `T Y Tᵀ` for the transvection `T = 1 + E_{ji}` (`e_i ↦ e_i + e_j`). -/
theorem transvection_sandwich_apply {m : ℕ} (i j : Fin m) (Y : Matrix (Fin m) (Fin m) F)
    (a b : Fin m) :
    (transvection j i (1 : F) * Y * (transvection j i (1 : F))ᵀ) a b =
      Y a b + (if a = j then Y i b else 0) + (if b = j then Y a i else 0) +
        (if a = j ∧ b = j then Y i i else 0) := by
  simp only [transvection, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_and]
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      ring
    · simp [hb, Ne.symm hb]
  · by_cases hb : b = j
    · subst hb
      simp [ha, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]

end ParabolicProof

/-- (2) of `family:parabolic-hom`: replacing one or both
target factors of `E^{[a]} ⊗ E^{[b]}` by their duals leaves no nonzero `G`-maps from `Γ²(E^{[s]})` or
`Λ²(E^{[s]})`. The proof moves the dual target positions to the source by tensor duality; the
resulting covariant tensor products have unequal lengths, so `family:finite-tensor-maps` gives
zero (for `Γ²` in characteristic 2, first on the exterior submodule and then on the quotient
`E^{[s+1]}`). Proved over any field `F ⊇ K` (no algebraic closedness is used). -/
theorem parabolic_hom_dual_targets {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (m : ℕ) (hm : 10 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (s a b : ℕ)
    (hs : s < Nat.log p (Fintype.card K)) (ha : a < Nat.log p (Fintype.card K))
    (hb : b < Nat.log p (Fintype.card K))
    (P : Submodule F (Matrix (Fin m) (Fin m) F)) (hP : P = gammaSq m ∨ P = antiSub m)
    (φ : P →ₗ[F] Matrix (Fin m) (Fin m) F) :
    let M : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => glTwistF p m s (g : GL (Fin m) K)
    let Mdual : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => ((M s g)⁻¹)ᵀ
    (TwoSidedEquivariant P (M s) (Mdual a) (M b) φ ∨
      TwoSidedEquivariant P (M s) (M a) (Mdual b) φ ∨
      TwoSidedEquivariant P (M s) (Mdual a) (Mdual b) φ) → φ = 0 := by
  classical
  intro M Mdual h
  have hm0 : 0 < m := by omega
  -- the target action `X ↦ L X Rᵀ`
  obtain ⟨L, R, hLR, hTS⟩ : ∃ L R : GL (Fin m) K → Matrix (Fin m) (Fin m) F,
      ((L = (fun g => ((glTwistF p m a g)⁻¹)ᵀ) ∧ R = fun g => glTwistF p m b g) ∨
        (L = (fun g => glTwistF p m a g) ∧ R = fun g => ((glTwistF p m b g)⁻¹)ᵀ) ∨
        (L = (fun g => ((glTwistF p m a g)⁻¹)ᵀ) ∧ R = fun g => ((glTwistF p m b g)⁻¹)ᵀ)) ∧
      TwoSidedEquivariant P (M s) (fun g => L g) (fun g => R g) φ := by
    rcases h with h | h | h
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
    · exact ⟨_, _, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
  -- maps from the tensor square through a quotient `q : T → P`
  have hquot : ∀ (Q : Submodule F (Matrix (Fin m) (Fin m) F)) (ψ : Q →ₗ[F] Matrix (Fin m) (Fin m) F)
      (q : Matrix (Fin m) (Fin m) F →ₗ[F] Q), Function.Surjective q →
      (∀ (g : GL (Fin m) K) X, ((q (glTwistF p m s g * X * (glTwistF p m s g)ᵀ) : Q) :
        Matrix (Fin m) (Fin m) F) = glTwistF p m s g * (q X : Matrix (Fin m) (Fin m) F) *
          (glTwistF p m s g)ᵀ) →
      TwoSidedEquivariant Q (M s) (fun g => L g) (fun g => R g) ψ → ψ = 0 := by
    intro Q ψ q hq hqeq hψ
    have h0 := dual_any_hom_zero (by omega) (by omega) ![s, s] a b G hG
      (ψ ∘ₗ q ∘ₗ (matTensor (F := F) m).symm.toLinearMap) L R hLR fun g hg z => by
        obtain ⟨X, rfl⟩ := (matTensor (F := F) m).surjective z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← matTensor_act,
          LinearEquiv.symm_apply_apply]
        rw [← hψ ⟨g, hg⟩ (q X) (by
          rw [show M s ⟨g, hg⟩ = glTwistF p m s g from rfl, ← hqeq g X]
          exact (q _).2)]
        congr 1
        exact Subtype.ext (hqeq g X)
    refine LinearMap.ext fun y => ?_
    obtain ⟨X, rfl⟩ := hq y
    have := LinearMap.congr_fun h0 (matTensor m X)
    simpa using this
  have hqAlt : ∀ (g : GL (Fin m) K) X, ((qAlt m (glTwistF (K := K) (F := F) p m s g * X *
      (glTwistF p m s g)ᵀ) : antiSub (F := F) m) : Matrix (Fin m) (Fin m) F) =
      glTwistF p m s g * (qAlt m X : Matrix (Fin m) (Fin m) F) * (glTwistF p m s g)ᵀ := by
    intro g X
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rcases hP with rfl | rfl
  swap
  · exact hquot _ φ (qAlt m) (qAlt_surjective m) hqAlt hTS
  by_cases hp2 : p = 2
  · -- characteristic 2: the exterior submodule, then the diagonal quotient `E^{[s+1]}`
    subst hp2
    have hle := antiSub_le_gammaSq (F := F) m
    have halt0 := hquot _ (φ ∘ₗ Submodule.inclusion hle) (qAlt m) (qAlt_surjective m) hqAlt
      fun g Y hY => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hTS g (Submodule.inclusion hle Y)
          (hle hY)]
        rfl
    have halt : ∀ Y : gammaSq (F := F) m, (Y : Matrix (Fin m) (Fin m) F) ∈ antiSub (F := F) m →
        φ Y = 0 := fun Y hY => LinearMap.congr_fun halt0 ⟨Y, hY⟩
    have hd : ∀ Y : gammaSq (F := F) m, (∀ i, (Y : Matrix (Fin m) (Fin m) F) i i = 0) → φ Y = 0 :=
      fun Y hd => halt Y (mem_antiSub_of_diag_zero _ Y.2 hd)
    let diagL : (Fin m → F) →ₗ[F] gammaSq (F := F) m :=
      LinearMap.codRestrict _ (Matrix.diagonalLinearMap (Fin m) F F) fun v => by
        change (Matrix.diagonal v)ᵀ = Matrix.diagonal v
        exact Matrix.diagonal_transpose v
    have hdiagL : ∀ v, ((diagL v : gammaSq (F := F) m) : Matrix (Fin m) (Fin m) F) =
        Matrix.diagonal v := fun v => rfl
    have hsq : ∀ (g : GL (Fin m) K) (i k : Fin m),
        glTwistF (F := F) 2 m (s + 1) g i k = (glTwistF (F := F) 2 m s g i k) ^ 2 := by
      intro g i k
      rw [glTwistF_apply, glTwistF_apply, ← map_pow, iterateFrobenius_def, iterateFrobenius_def,
        pow_succ, pow_mul]
    have hχ := dual_any_hom_zero le_rfl (by omega) ![s + 1] a b G hG
      (φ ∘ₗ diagL ∘ₗ (vecTensor (F := F) m).symm.toLinearMap) L R hLR fun g hg z => by
        obtain ⟨v, rfl⟩ := (vecTensor (F := F) m).surjective z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← vecTensor_act,
          LinearEquiv.symm_apply_apply]
        have hmem := mem_gammaSq_sandwich (glTwistF (K := K) (F := F) 2 m s g) _ (diagL v).2
        rw [← hTS ⟨g, hg⟩ (diagL v) hmem, ← sub_eq_zero, ← LinearMap.map_sub]
        refine hd _ fun i => ?_
        simp only [Submodule.coe_sub, hdiagL, Matrix.sub_apply, Matrix.diagonal_apply_eq,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hsq]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [M]
        ring
    refine LinearMap.ext fun Y => ?_
    have h1 : φ (diagL fun i => (Y : Matrix (Fin m) (Fin m) F) i i) = 0 := by
      have := LinearMap.congr_fun hχ (vecTensor m fun i => (Y : Matrix (Fin m) (Fin m) F) i i)
      simpa using this
    have h2 : φ (Y - diagL fun i => (Y : Matrix (Fin m) (Fin m) F) i i) = 0 :=
      hd _ fun i => by simp [hdiagL]
    rw [LinearMap.map_sub, h1, sub_zero] at h2
    rw [h2, LinearMap.zero_apply]
  · -- odd characteristic: `T → Γ²` is onto
    have h2 : (2 : F) ≠ 0 := by
      intro h
      have := (CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
    have hqs : Function.Surjective (qSym (F := F) m) := fun Y => by
      refine ⟨(2 : F)⁻¹ • (Y : Matrix (Fin m) (Fin m) F), Subtype.ext ?_⟩
      rw [qSym_coe, Matrix.transpose_smul, show (Y : Matrix (Fin m) (Fin m) F)ᵀ = Y from Y.2,
        ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
    exact hquot _ φ (qSym m) hqs (fun g X => by
      simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]) hTS

/-- (4) of `family:parabolic-hom`, characteristic 2: the `G`-maps
`Γ²(E^{[s]}) → Sym²(E^{[a]})` are the multiples of `δ` (the class of the diagonal part) if `a = s`,
and zero otherwise. The proof evaluates on the divided squares `D(v) = v^{[s]} ⊗ v^{[s]}`, which span
`Γ²`: a transvection fixing `D(e_1)` kills the mixed and the other square coefficients of
`L(D(e_1))`, transitivity on nonzero vectors gives `L(D(v)) = c (v^{[a]})²`, and scaling `v` forces
`a = s` when `c ≠ 0`. Here `D(e_0)` is moved only by integer matrices (rotations and transvections,
which every twist fixes) to `D(e_k)` and `D(e_k + e_l)`; these and the exterior submodule span
`Γ²` in characteristic 2. -/
theorem parabolic_hom_sym_target {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (m : ℕ) (hm : 10 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (s a : ℕ)
    (hs : s < Nat.log p (Fintype.card K)) (ha : a < Nat.log p (Fintype.card K)) (hp : p = 2) :
    let M : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => glTwistF p m s (g : GL (Fin m) K)
    let alt : Submodule F (Matrix (Fin m) (Fin m) F) := antiSub m
    ∀ φ : gammaSq (F := F) m →ₗ[F] (Matrix (Fin m) (Fin m) F ⧸ alt),
      ((∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈
            gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ =
            (symSqRep (K := K) (F := F) p m a (g : GL (Fin m) K)) (φ X)) ↔
        (if a = s then ∃ c : F, ∀ X : gammaSq (F := F) m,
            φ X = c • Submodule.Quotient.mk (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) F) i i)
          else φ = 0)) := by
  classical
  intro M alt φ
  subst hp
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  set e0 : Fin m := ⟨0, hm0⟩ with he0
  set e1 : Fin m := ⟨1, hm1⟩ with he1
  have he01 : e0 ≠ e1 := by simp [he0, he1, Fin.ext_iff]
  -- `[Y] = [diag Y]` for a symmetric `Y` (characteristic 2)
  have hdiag : ∀ Y : Matrix (Fin m) (Fin m) F, Yᵀ = Y →
      (Submodule.Quotient.mk Y : Matrix (Fin m) (Fin m) F ⧸ alt) =
        Submodule.Quotient.mk (Matrix.diagonal fun i => Y i i) := by
    intro Y hY
    rw [Submodule.Quotient.eq]
    refine mem_antiSub_of_diag_zero _ ?_ fun i => by simp
    rw [Matrix.transpose_sub, hY, Matrix.diagonal_transpose]
  have hsandw : ∀ (A : Matrix (Fin m) (Fin m) F) (v : Fin m → F),
      A * Matrix.vecMulVec v v * Aᵀ = Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) := by
    intro A v
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  have hE : ∀ k : Fin m, Matrix.single k k (1 : F) =
      Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1) := fun k =>
    Matrix.single_eq_single_vecMulVec_single k k
  have hsymm : ∀ v : Fin m → F, (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := fun v => by
    rw [Matrix.transpose_vecMulVec]
  -- the divided squares `D(v) = v vᵀ` in `Γ²`
  let D : (Fin m → F) → gammaSq (F := F) m := fun v => ⟨Matrix.vecMulVec v v, hsymm v⟩
  constructor
  · intro hφ
    have hφ' : ∀ g ∈ G, ∀ (v : Fin m → F) (Z : Matrix (Fin m) (Fin m) F),
        φ (D v) = Submodule.Quotient.mk Z →
        φ (D (glTwistF 2 m s g *ᵥ v)) =
          Submodule.Quotient.mk (glTwistF 2 m a g * Z * (glTwistF 2 m a g)ᵀ) := by
      intro g hg v Z hZ
      have hmem : glTwistF (K := K) (F := F) 2 m s g * Matrix.vecMulVec v v *
          (glTwistF 2 m s g)ᵀ ∈ gammaSq (F := F) m := by
        change (glTwistF (K := K) (F := F) 2 m s g * Matrix.vecMulVec v v *
          (glTwistF 2 m s g)ᵀ)ᵀ = _
        rw [hsandw]; exact hsymm _
      have h := hφ ⟨g, hg⟩ (D v) hmem
      rw [hZ] at h
      have hDv : D (glTwistF (K := K) (F := F) 2 m s g *ᵥ v) = ⟨_, hmem⟩ :=
        Subtype.ext (hsandw _ v).symm
      rw [hDv, h]
      rfl
    -- Step 1: `φ(E₀₀) = c [E₀₀]`
    obtain ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective alt (φ (D (Pi.single e0 1)))
    set c := Z e0 e0 with hc
    have hcoord : ∀ i j : Fin m, i ≠ e0 → j ≠ e0 → j ≠ i →
        Z - transvection j i (1 : F) * Z * (transvection j i (1 : F))ᵀ ∈ alt := by
      intro i j hi hj hji
      have hdet : (transvection j i (1 : ℤ)).det = 1 := det_transvection_of_ne _ _ hji 1
      have h1 := hφ' (slInt _ hdet) (hG (slInt_mem _ hdet)) (Pi.single e0 1) Z hZ.symm
      rw [glTwistF_slInt, glTwistF_slInt, transvection_map_int, Int.cast_one,
        transvection_mulVec_single, ite_eq_right (Ne.symm hi), add_zero, ← hZ] at h1
      exact (Submodule.Quotient.eq _).1 h1
    have hmix : ∀ i k : Fin m, i ≠ k → Z i k + Z k i = 0 := by
      have key : ∀ i k : Fin m, i ≠ e0 → i ≠ k → Z i k + Z k i = 0 := by
        intro i k hi hik
        have hcard : ({e0, i, k} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
          refine lt_of_le_of_lt (Finset.card_le_three) ?_
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hkj : k ≠ j := Ne.symm hj.2.2
        have h := (coords_of_mem_antiSub (hcoord i j hi hj.1 hj.2.1)).2 j k
        simp only [Matrix.sub_apply, transvection_sandwich_apply, hkj,
          ite_true, ite_false, and_true, and_false, add_zero] at h
        linear_combination -h
      intro i k hik
      by_cases hi : i = e0
      · subst hi
        rw [add_comm]
        exact key k _ (Ne.symm hik) (Ne.symm hik)
      · exact key i k hi hik
    have hd : ∀ i : Fin m, i ≠ e0 → Z i i = 0 := by
      intro i hi
      have hcard : ({e0, i} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        refine lt_of_le_of_lt (Finset.card_le_two) ?_
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h := (coords_of_mem_antiSub (hcoord i j hi hj.1 hj.2)).1 j
      simp only [Matrix.sub_apply, transvection_sandwich_apply, ↓reduceIte, and_self] at h
      have := hmix i j (Ne.symm hj.2)
      linear_combination -h - this
    have hφE : φ (D (Pi.single e0 1)) = c • Submodule.Quotient.mk (Matrix.single e0 e0 1) := by
      rw [← hZ, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine mem_antiSub_of_coords _ (fun i => ?_) (fun i j => ?_)
      · by_cases hi : i = e0
        · subst hi; simp [hc]
        · simp [hd i hi, Ne.symm hi]
      · by_cases hij : i = j
        · subst hij
          by_cases hi : i = e0
          · subst hi; simp [hc]
          · simp [hd i hi, Ne.symm hi]
        · have := hmix i j hij
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [ite_eq_right (fun h => hij (h.1.symm.trans h.2)),
            ite_eq_right (fun h => hij (h.2.symm.trans h.1))]
          linear_combination this
    -- Step 2: `φ(D(g e₀)) = c [D(g e₀)]` for integer matrices of determinant one
    have hint : ∀ (T : Matrix (Fin m) (Fin m) ℤ) (hT : T.det = 1),
        φ (D (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) =
          c • Submodule.Quotient.mk (Matrix.vecMulVec (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)
            (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) := by
      intro T hT
      have h := hφ' (slInt T hT) (hG (slInt_mem _ hT)) (Pi.single e0 1)
        (c • Matrix.single e0 e0 1) (by rw [hφE, Submodule.Quotient.mk_smul])
      rw [glTwistF_slInt, glTwistF_slInt] at h
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Submodule.Quotient.mk_smul, hE, hsandw]
    have hbasic : ∀ k : Fin m, ∃ T : Matrix (Fin m) (Fin m) ℤ, T.det = 1 ∧
        T.map (Int.castRingHom F) *ᵥ Pi.single e0 1 = Pi.single k 1 := by
      intro k
      by_cases hk : k = e0
      · refine ⟨1, Matrix.det_one, ?_⟩
        rw [hk, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      · refine ⟨rotMat e0 k, rotMat_det (Ne.symm hk), ?_⟩
        rw [rotMat_map_int, rotMat_mulVec_single (Ne.symm hk), ite_eq_left rfl]
    set θ := φ - c • (alt.mkQ ∘ₗ (gammaSq (F := F) m).subtype) with hθ
    have hθD : ∀ (T : Matrix (Fin m) (Fin m) ℤ) (hT : T.det = 1),
        θ (D (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) = 0 := by
      intro T hT
      rw [hθ, LinearMap.sub_apply, hint T hT]
      simp [D]
    have hθk : ∀ k : Fin m, θ (D (Pi.single k 1)) = 0 := by
      intro k
      obtain ⟨T, hT, hTk⟩ := hbasic k
      rw [← hTk]
      exact hθD T hT
    have hθkl : ∀ k l : Fin m, k ≠ l → θ (D (Pi.single k 1 + Pi.single l 1)) = 0 := by
      intro k l hkl
      obtain ⟨T, hT, hTk⟩ := hbasic k
      have hdet : (transvection l k (1 : ℤ) * T).det = 1 := by
        rw [Matrix.det_mul, det_transvection_of_ne _ _ (Ne.symm hkl), hT, one_mul]
      have := hθD _ hdet
      rwa [Matrix.map_mul, ← Matrix.mulVec_mulVec, hTk, transvection_map_int, Int.cast_one,
        transvection_mulVec_single, ite_eq_left rfl, one_smul] at this
    -- Step 3: `θ = 0`, by the decomposition `Y = (U - Uᵀ) + diag Y`
    have hle := antiSub_le_gammaSq (F := F) m
    have hθalt : θ ∘ₗ Submodule.inclusion hle ∘ₗ qAlt m = 0 := by
      refine LinearMap.ext fun X => ?_
      rw [LinearMap.zero_apply]
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [show Matrix.single k l (X k l) = X k l • Matrix.single k l (1 : F) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, LinearMap.comp_apply,
        LinearMap.comp_apply]
      by_cases hkl : k = l
      · subst hkl
        have : qAlt (F := F) m (Matrix.single k k 1) = 0 :=
          Subtype.ext (by simp [Matrix.transpose_single])
        rw [this, map_zero, map_zero, smul_zero]
      · have hsplit : Submodule.inclusion hle (qAlt m (Matrix.single k l (1 : F))) =
            D (Pi.single k 1 + Pi.single l 1) - D (Pi.single k 1) - D (Pi.single l 1) := by
          apply Subtype.ext
          simp only [Submodule.coe_inclusion, qAlt_coe, Submodule.coe_sub, D,
            Matrix.transpose_single]
          rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add,
            ← hE, ← hE, ← Matrix.single_eq_single_vecMulVec_single,
            ← Matrix.single_eq_single_vecMulVec_single]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply]
          linear_combination (-(Matrix.single l k (1 : F) i j)) * (CharTwo.two_eq_zero : (2 : F) = 0)
        rw [hsplit, map_sub, map_sub, hθkl k l hkl, hθk, hθk, sub_zero, sub_zero, smul_zero]
    have hθ0 : θ = 0 := by
      refine LinearMap.ext fun Y => ?_
      set U : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => if i < j then
        (Y : Matrix (Fin m) (Fin m) F) i j else 0 with hU
      have hY : Y = Submodule.inclusion hle (qAlt m U) +
          ∑ k, (Y : Matrix (Fin m) (Fin m) F) k k • D (Pi.single k 1) := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_inclusion, qAlt_coe, Submodule.coe_sum,
          Submodule.coe_smul, D, ← hE]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, hU,
          Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hYs : ∀ a b, (Y : Matrix (Fin m) (Fin m) F) b a = (Y : Matrix (Fin m) (Fin m) F) a b :=
          fun a b => by rw [← Matrix.transpose_apply (Y : Matrix (Fin m) (Fin m) F) a b, Y.2]
        have hsum0 : ∀ i j : Fin m, i ≠ j →
            (∑ c, if c = i ∧ c = j then (Y : Matrix (Fin m) (Fin m) F) c c else 0) = 0 :=
          fun i j hij => Finset.sum_eq_zero fun c _ =>
            ite_eq_right fun h => hij (h.1.symm.trans h.2)
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt_of_gt h, hsum0 i j h.ne]
        · simp
        · simp [h, not_lt_of_gt h, hYs, CharTwo.neg_eq, hsum0 i j h.ne']
      rw [hY, map_add, map_sum, LinearMap.zero_apply]
      have h1 := LinearMap.congr_fun hθalt U
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
      rw [h1, LinearMap.zero_apply, zero_add]
      exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hθk, smul_zero]
    have hφc : ∀ Y : gammaSq (F := F) m,
        φ Y = c • Submodule.Quotient.mk (Y : Matrix (Fin m) (Fin m) F) := fun Y => by
      have := LinearMap.congr_fun hθ0 Y
      rw [LinearMap.zero_apply, hθ, LinearMap.sub_apply, sub_eq_zero] at this
      simpa using this
    -- Step 4: scaling `e₀` forces `a = s` when `c ≠ 0`
    have hcs : c ≠ 0 → a = s := by
      intro hc0
      have hfrob : ∀ x : K, x ^ 2 ^ s = x ^ 2 ^ a := by
        intro x
        rcases eq_or_ne x 0 with rfl | hx
        · rw [zero_pow (pow_pos two_pos _).ne', zero_pow (pow_pos two_pos _).ne']
        set d : Fin m → K := Function.update (Function.update 1 e0 x) e1 x⁻¹ with hdd
        have hdet : (Matrix.diagonal d).det = 1 := by
          rw [Matrix.det_diagonal, Fintype.prod_eq_mul e0 e1 he01 (fun z hz => by
            rw [hdd, Function.update_of_ne hz.2, Function.update_of_ne hz.1, Pi.one_apply]),
            hdd, Function.update_of_ne he01, Function.update_self, Function.update_self,
            mul_inv_cancel₀ hx]
        have htw : ∀ e : ℕ, glTwistF (K := K) (F := F) 2 m e (slOf _ hdet) *ᵥ Pi.single e0 1 =
            Pi.single e0 (algebraMap K F (x ^ 2 ^ e)) := by
          intro e
          ext z
          rw [Matrix.mulVec_single_one, Matrix.col_apply, glTwistF_apply, slOf_coe,
            Matrix.diagonal_apply, iterateFrobenius_def, Pi.single_apply]
          by_cases hz : z = e0
          · subst hz
            rw [ite_eq_left rfl, ite_eq_left rfl, hdd, Function.update_of_ne he01,
              Function.update_self]
          · rw [ite_eq_right hz, ite_eq_right hz, zero_pow (pow_pos two_pos _).ne', map_zero]
        have h := hφ' (slOf _ hdet) (hG (slOf_mem _ hdet)) (Pi.single e0 1)
          (c • Matrix.single e0 e0 1) (by rw [hφE, Submodule.Quotient.mk_smul])
        rw [htw, hφc, Matrix.mul_smul, Matrix.smul_mul, hE, hsandw, htw] at h
        simp only [D, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
        have h00 := (coords_of_mem_antiSub h).1 e0
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_eq_same,
          smul_eq_mul] at h00
        have h2 : (algebraMap K F (x ^ 2 ^ s)) ^ 2 = (algebraMap K F (x ^ 2 ^ a)) ^ 2 := by
          have := mul_left_cancel₀ hc0 (sub_eq_zero.1 h00)
          linear_combination this
        rw [← map_pow, ← map_pow] at h2
        exact frobenius_inj K 2 ((algebraMap K F).injective h2)
      have := mod_eq_of_frob_eq (p := 2) s a hfrob
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha] at this
      exact this.symm
    split_ifs with has
    · exact ⟨c, fun X => by rw [hφc, hdiag _ X.2]⟩
    · have hc0 : c = 0 := by
        by_contra h
        exact has (hcs h)
      exact LinearMap.ext fun Y => by rw [hφc, hc0, zero_smul, LinearMap.zero_apply]
  · intro h g Y hY
    split_ifs at h with has
    · obtain ⟨c, hc⟩ := h
      subst has
      rw [hc, hc, map_smul]
      congr 1
      dsimp only [M]
      rw [← hdiag _ hY, ← hdiag _ Y.2]
      rfl
    · subst h
      simp

/-- (5) of `family:parabolic-hom`, characteristic 2: there are no nonzero
`G`-maps from `Γ²(E^{[s]})` to the dual of `Sym²(E^{[a]})`. The dual symmetric square embeds in the
tensor square of the dual (evaluate a functional on the classes of the matrix units), so this is
the case of two dual target factors of (2), `parabolic_hom_dual_targets`. -/
theorem parabolic_hom_dual_sym {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (m : ℕ) (hm : 10 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (s a : ℕ)
    (hs : s < Nat.log p (Fintype.card K)) (ha : a < Nat.log p (Fintype.card K)) :
    let M : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => glTwistF p m s (g : GL (Fin m) K)
    let alt : Submodule F (Matrix (Fin m) (Fin m) F) := antiSub m
    ∀ φ : gammaSq (F := F) m →ₗ[F] Module.Dual F (Matrix (Fin m) (Fin m) F ⧸ alt),
      (∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈
            gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ =
            (symSqRep (K := K) (F := F) p m a).dual (g : GL (Fin m) K) (φ X)) → φ = 0 := by
  classical
  intro M alt φ hφ
  let ev : Module.Dual F (Matrix (Fin m) (Fin m) F ⧸ alt) →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun f => Matrix.of fun i j => f (Submodule.Quotient.mk (Matrix.single i j 1))
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  have hev : ∀ f i j, ev f i j = f (Submodule.Quotient.mk (Matrix.single i j 1)) := fun _ _ _ => rfl
  have hinv : ∀ g : GL (Fin m) K, glTwistF (K := K) (F := F) p m a g⁻¹ = (glTwistF p m a g)⁻¹ :=
    fun g => (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  -- evaluation of a functional on a class, expanded in matrix units
  have hexp : ∀ (f : Module.Dual F (Matrix (Fin m) (Fin m) F ⧸ alt)) (X : Matrix (Fin m) (Fin m) F),
      f (Submodule.Quotient.mk X) = ∑ k, ∑ l, X k l * ev f k l := by
    intro f X
    have h := congrArg (f.comp alt.mkQ) (Matrix.matrix_eq_sum_single X)
    simp only [map_sum, LinearMap.comp_apply, Submodule.mkQ_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hev, ← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]
  have hsand : ∀ (N : Matrix (Fin m) (Fin m) F) (i j k l : Fin m),
      (N * Matrix.single i j (1 : F) * Nᵀ : Matrix (Fin m) (Fin m) F) k l = N k i * N l j := by
    intro N i j k l
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply, ite_and]
  have hΦ : TwoSidedEquivariant (gammaSq (F := F) m) (M s)
      (fun g => ((M a g)⁻¹)ᵀ) (fun g => ((M a g)⁻¹)ᵀ) (ev ∘ₗ φ) := by
    intro g Y hY
    ext i j
    rw [LinearMap.comp_apply, hφ g Y hY, hev, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply]
    simp only [symSqRep, Representation.quotient_apply, Submodule.mapQ_apply]
    rw [hexp]
    change ∑ k, ∑ l, (glTwistF (K := K) (F := F) p m a (g : GL (Fin m) K)⁻¹ *
      Matrix.single i j (1 : F) * (glTwistF p m a (g : GL (Fin m) K)⁻¹)ᵀ :
        Matrix (Fin m) (Fin m) F) k l * ev (φ Y) k l = _
    simp only [hsand, hinv, M, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.comp_apply]
    ring
  have h0 := parabolic_hom_dual_targets m hm G hG s a a hs ha ha _ (Or.inl rfl) (ev ∘ₗ φ)
    (Or.inr (Or.inr hΦ))
  refine LinearMap.ext fun Y => ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun X => ?_)
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, hexp]
  have : ∀ k l, ev (φ Y) k l = 0 := fun k l => by
    have := congrFun (congrFun (LinearMap.congr_fun h0 Y) k) l
    simpa using this
  simp [this]

/-- **`family:parabolic-hom`**. Let `K = F_{p^f}`, `F` a field containing `K`, `E = F ⊗_K K^m` with `m ≥ 10`, and `SL_m(K) ≤ G ≤ GL(m, K)`. Let `M_s(g)` be
the matrix of `g` on `E^{[s]}`, and `P_s` the symmetric (`Γ²(E^{[s]})`) or alternating
(`Λ²(E^{[s]})`) matrices, with `g` acting by `X ↦ M_s X M_sᵀ`. For `0 ≤ s, a, b < f`:

1. `Hom_G(P_s, E^{[a]} ⊗ E^{[b]})` is `F ι` (`ι` the inclusion) if `a = b = s`, and `0` otherwise;
2. replacing one or both target factors by duals gives `0`;
3. `Hom_G(Λ²(E^{[s]}), E^{[a]}) = 0`, and in odd characteristic `Hom_G(Γ²(E^{[s]}), E^{[a]}) = 0`;
4. in characteristic 2, `Hom_G(Γ²(E^{[s]}), Sym²(E^{[a]}))` is `F δ` if `a = s` and `0` otherwise,
   where `δ(e_i ⊗ e_i) = e_i²` and `δ` kills the mixed symmetric tensors, i.e. `δ(X)` is the class
   of the diagonal part of `X`;
5. in characteristic 2, the corresponding Hom into the dual of `Sym²(E^{[a]})` is `0`.

(The paper adds that these determine all additive prime-field maps from matrix parameter spaces
by summing over `s`; that is `family_parabolic_hom_additive` (`F1ClCoh/ParabolicAdd.lean`).)

Proved, following the proof of `family:general-linear-cohomology-intertwining-maps`: (1), (2), (3) and (5) come from
`family:finite-tensor-maps` (`parabolic_alt_iff`, `parabolic_gamma_iff`,
`parabolic_hom_dual_targets`, `parabolic_alt_vec`, `parabolic_gamma_vec`, `parabolic_hom_dual_sym`):
the tensor-square quotient for `Λ²` and, in odd characteristic, `Γ²`; in characteristic 2 the
exterior submodule of `Γ²` with quotient `E^{[s+1]}`; dual target positions moved to the source;
and the embedding of the dual `Sym²` in the tensor square of the dual. The `Sym²` target (4) is the
divided-square calculation `parabolic_hom_sym_target`. These proofs use `m ≥ 6` (and `m ≥ 4` for
(4)) and work over any field `F ⊇ K`; the statement uses the paper's bound `m ≥ 10`. -/
theorem family_parabolic_hom {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (m : ℕ) (hm : 10 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) :
    let f := Nat.log p (Fintype.card K)
    let M : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => glTwistF p m s (g : GL (Fin m) K)
    let Mdual : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => ((M s g)⁻¹)ᵀ
    let alt : Submodule F (Matrix (Fin m) (Fin m) F) := antiSub m
    ∀ s a b : ℕ, s < f → a < f → b < f →
      -- (1)
      (∀ P ∈ ({gammaSq (F := F) m, alt} : Set (Submodule F (Matrix (Fin m) (Fin m) F))),
        ∀ φ : P →ₗ[F] Matrix (Fin m) (Fin m) F,
          TwoSidedEquivariant P (M s) (M a) (M b) φ ↔
            (if a = s ∧ b = s then ∃ c : F, φ = c • P.subtype else φ = 0)) ∧
      -- (2)
      (∀ P ∈ ({gammaSq (F := F) m, alt} : Set (Submodule F (Matrix (Fin m) (Fin m) F))),
        ∀ φ : P →ₗ[F] Matrix (Fin m) (Fin m) F,
          (TwoSidedEquivariant P (M s) (Mdual a) (M b) φ ∨
            TwoSidedEquivariant P (M s) (M a) (Mdual b) φ ∨
            TwoSidedEquivariant P (M s) (Mdual a) (Mdual b) φ) → φ = 0) ∧
      -- (3)
      (∀ φ : alt →ₗ[F] (Fin m → F),
        (∀ g (X : alt) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈ alt),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ = (M a g).mulVec (φ X)) → φ = 0) ∧
      (p ≠ 2 → ∀ φ : gammaSq (F := F) m →ₗ[F] (Fin m → F),
        (∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈ gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ = (M a g).mulVec (φ X)) → φ = 0) ∧
      -- (4)
      (p = 2 → ∀ φ : gammaSq (F := F) m →ₗ[F] (Matrix (Fin m) (Fin m) F ⧸ alt),
        ((∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈ gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ =
            (symSqRep (K := K) (F := F) p m a (g : GL (Fin m) K)) (φ X)) ↔
          (if a = s then ∃ c : F, ∀ X : gammaSq (F := F) m,
              φ X = c • Submodule.Quotient.mk (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) F) i i)
            else φ = 0))) ∧
      -- (5)
      (p = 2 → ∀ φ : gammaSq (F := F) m →ₗ[F] Module.Dual F (Matrix (Fin m) (Fin m) F ⧸ alt),
        (∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈ gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ =
            (symSqRep (K := K) (F := F) p m a).dual (g : GL (Fin m) K) (φ X)) → φ = 0) := by
  intro f M Mdual alt s a b hs ha hb
  have hcond : (a % f = s % f ∧ b % f = s % f) ↔ (a = s ∧ b = s) := by
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hs]
  refine ⟨fun P hP φ => ?_, fun P hP φ => ?_, fun φ hφ => ?_, fun hp φ hφ => ?_,
    fun hp => parabolic_hom_sym_target m hm G hG s a hs ha hp,
    fun _ => parabolic_hom_dual_sym m hm G hG s a hs ha⟩
  · rcases hP with rfl | hP
    · rw [parabolic_gamma_iff (by omega) G hG s a b φ]
      exact iff_of_eq (if_congr hcond rfl rfl)
    · rw [Set.mem_singleton_iff] at hP
      subst hP
      rw [parabolic_alt_iff (by omega) G hG s a b φ]
      exact iff_of_eq (if_congr hcond rfl rfl)
  · refine parabolic_hom_dual_targets m hm G hG s a b hs ha hb P ?_ φ
    rcases hP with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.1 h)
  · exact parabolic_alt_vec (by omega) G hG s a φ hφ
  · exact parabolic_gamma_vec hp (by omega) G hG s a φ hφ


end GroupIso.Classical
