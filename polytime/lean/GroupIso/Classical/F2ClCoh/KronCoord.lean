import GroupIso.Classical.Pairing.Base
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Kronecker coordinates of tensor products, and Hom spaces as matrices

Helpers for the algorithmic clause of `tensor:insertion-support` (iii) (`tensor:insertion-support`). The
algorithm works in coordinates: `K^a ⊗_K K^b` is `K^{ab}` with the basis tensor `e_i ⊗ e_j` at
index `j + b i` (`finProdFinEquiv`), and a linear map `K^d → K^c` is the vector of length `cd` of
its matrix entries, the entry `(i, j)` at index `j + d i`.

* `kronE a b : K^{ab} ≃ K^a ⊗ K^b`, with `kronE_symm_tmul` (coordinates of a pure tensor) and
  `kronE_symm_map` (a tensor product of matrices acts by their Kronecker product `kronMat`).
* `kronE3 : K^{n₁ (n₂ n₃)} ≃ K^{n₁} ⊗ (K^{n₂} ⊗ K^{n₃})`, with the coordinates of the insertions
  `κ₂`, `κ₃` (`kronE3_symm_kappa₂`, `kronE3_symm_kappa₃`) and the action of a cubic tensor
  product of matrices (`kronE3_symm_map`).
* `homE c d : K^{cd} ≃ Hom(K^d, K^c)`.
* `homSub σ τ`: the intertwiners `Hom_G(W, W')`; `invariant_of_gens`, `intertwines_of_gens`: it
  suffices to test generators.

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open Matrix GroupIso.Classical
open scoped TensorProduct

variable {K : Type} [Field K]

/-! ### Kronecker coordinates -/

/-- The basis `e_i ⊗ e_j` of `K^a ⊗ K^b`, indexed by `j + b i`. -/
noncomputable def kronBasis (a b : ℕ) : Module.Basis (Fin (a * b)) K ((Fin a → K) ⊗[K] (Fin b → K)) :=
  ((Pi.basisFun K (Fin a)).tensorProduct (Pi.basisFun K (Fin b))).reindex finProdFinEquiv

/-- **Kronecker coordinates** `K^{ab} ≃ K^a ⊗ K^b`. -/
noncomputable def kronE (a b : ℕ) : (Fin (a * b) → K) ≃ₗ[K] (Fin a → K) ⊗[K] (Fin b → K) :=
  (kronBasis a b).equivFun.symm

theorem kronE_symm_tmul {a b : ℕ} (x : Fin a → K) (y : Fin b → K) (i : Fin a) (j : Fin b) :
    (kronE a b).symm (x ⊗ₜ y) (finProdFinEquiv (i, j)) = x i * y j := by
  simp [kronE, kronBasis, Module.Basis.equivFun_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

/-- The Kronecker product of square matrices, in the index `j + b i`. -/
def kronMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a * b)) (Fin (a * b)) K :=
  Matrix.of fun s s' => A s.divNat s'.divNat * B s.modNat s'.modNat

theorem sum_finProd {a b : ℕ} (g : Fin (a * b) → K) :
    ∑ s, g s = ∑ i : Fin a, ∑ j : Fin b, g (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]

theorem eq_finProd {a b : ℕ} (s : Fin (a * b)) : ∃ i j, s = finProdFinEquiv (i, j) :=
  ⟨s.divNat, s.modNat, (finProdFinEquiv.apply_symm_apply s).symm⟩

theorem divNat_fpf {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i, j)).divNat = i := by
  simpa using congrArg Prod.fst (finProdFinEquiv_symm_apply (finProdFinEquiv (i, j))).symm

theorem modNat_fpf {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i, j)).modNat = j := by
  simpa using congrArg Prod.snd (finProdFinEquiv_symm_apply (finProdFinEquiv (i, j))).symm

/-- **A tensor product of matrices acts by the Kronecker product.** -/
theorem kronE_symm_map {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    (kronE a b).symm (TensorProduct.map A.mulVecLin B.mulVecLin t) =
      kronMat A B *ᵥ (kronE a b).symm t := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, Matrix.mulVec_add]
  | tmul x y =>
    funext s
    obtain ⟨i, j, rfl⟩ := eq_finProd s
    rw [TensorProduct.map_tmul, kronE_symm_tmul, Matrix.mulVec, dotProduct, sum_finProd]
    simp only [kronE_symm_tmul, kronMat, Matrix.of_apply, divNat_fpf, modNat_fpf,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

/-! ### Cubic coordinates -/

/-- **Cubic Kronecker coordinates** `K^{n₁ (n₂ n₃)} ≃ K^{n₁} ⊗ (K^{n₂} ⊗ K^{n₃})`. -/
noncomputable def kronE3 (n₁ n₂ n₃ : ℕ) :
    (Fin (n₁ * (n₂ * n₃)) → K) ≃ₗ[K] (Fin n₁ → K) ⊗[K] ((Fin n₂ → K) ⊗[K] (Fin n₃ → K)) :=
  (kronE n₁ (n₂ * n₃)).trans (TensorProduct.congr (LinearEquiv.refl K _) (kronE n₂ n₃))

theorem kronE3_symm_tmul {n₁ n₂ n₃ : ℕ} (x : Fin n₁ → K) (w : (Fin n₂ → K) ⊗[K] (Fin n₃ → K))
    (a : Fin n₁) (bc : Fin (n₂ * n₃)) :
    (kronE3 n₁ n₂ n₃).symm (x ⊗ₜ w) (finProdFinEquiv (a, bc)) = x a * (kronE n₂ n₃).symm w bc := by
  simp [kronE3, kronE_symm_tmul]

theorem kronE3_symm_tmul_tmul {n₁ n₂ n₃ : ℕ} (x : Fin n₁ → K) (y : Fin n₂ → K) (z : Fin n₃ → K)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) :
    (kronE3 n₁ n₂ n₃).symm (x ⊗ₜ (y ⊗ₜ z)) (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      x a * (y b * z c) := by
  rw [kronE3_symm_tmul, kronE_symm_tmul]

theorem kronE3_symm_kappa₂ {n₁ n₂ n₃ : ℕ} (η : (Fin n₁ → K) ⊗[K] (Fin n₃ → K)) (v : Fin n₂ → K)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) :
    (kronE3 n₁ n₂ n₃).symm (kappa₂ (η ⊗ₜ v)) (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      (kronE n₁ n₃).symm η (finProdFinEquiv (a, c)) * v b := by
  induction η using TensorProduct.inductionOn with
  | add u w hu hw => simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, hu, hw, add_mul]
  | tmul x z =>
    simp only [kappa₂, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    rw [kronE3_symm_tmul_tmul, kronE_symm_tmul]
    ring

theorem kronE3_symm_kappa₃ {n₁ n₂ n₃ : ℕ} (η : (Fin n₁ → K) ⊗[K] (Fin n₂ → K)) (v : Fin n₃ → K)
    (a : Fin n₁) (b : Fin n₂) (c : Fin n₃) :
    (kronE3 n₁ n₂ n₃).symm (kappa₃ (η ⊗ₜ v)) (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      (kronE n₁ n₂).symm η (finProdFinEquiv (a, b)) * v c := by
  induction η using TensorProduct.inductionOn with
  | add u w hu hw => simp only [TensorProduct.add_tmul, map_add, Pi.add_apply, hu, hw, add_mul]
  | tmul x y =>
    simp only [kappa₃, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rw [kronE3_symm_tmul_tmul, kronE_symm_tmul]
    ring

/-- **A cubic tensor product of matrices acts by the iterated Kronecker product.** -/
theorem kronE3_symm_map {n₁ n₂ n₃ : ℕ} (A₁ : Matrix (Fin n₁) (Fin n₁) K)
    (A₂ : Matrix (Fin n₂) (Fin n₂) K) (A₃ : Matrix (Fin n₃) (Fin n₃) K)
    (t : (Fin n₁ → K) ⊗[K] ((Fin n₂ → K) ⊗[K] (Fin n₃ → K))) :
    (kronE3 n₁ n₂ n₃).symm (TensorProduct.map A₁.mulVecLin
        (TensorProduct.map A₂.mulVecLin A₃.mulVecLin) t) =
      kronMat A₁ (kronMat A₂ A₃) *ᵥ (kronE3 n₁ n₂ n₃).symm t := by
  have h : (TensorProduct.congr (LinearEquiv.refl K (Fin n₁ → K)) (kronE n₂ n₃)).symm
      (TensorProduct.map A₁.mulVecLin (TensorProduct.map A₂.mulVecLin A₃.mulVecLin) t) =
      TensorProduct.map A₁.mulVecLin (kronMat A₂ A₃).mulVecLin
        ((TensorProduct.congr (LinearEquiv.refl K (Fin n₁ → K)) (kronE n₂ n₃)).symm t) := by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    | tmul x w =>
      simp only [TensorProduct.map_tmul, TensorProduct.congr_symm_tmul, LinearEquiv.refl_symm,
        LinearEquiv.refl_apply]
      rw [kronE_symm_map]
      rfl
  change (kronE n₁ (n₂ * n₃)).symm ((TensorProduct.congr (LinearEquiv.refl K _) (kronE n₂ n₃)).symm
    _) = _
  rw [h, kronE_symm_map]
  rfl

/-! ### Hom spaces as vectors -/

/-- **Matrix coordinates** `K^{cd} ≃ Hom(K^d, K^c)`: the entry `(i, j)` at index `j + d i`. -/
noncomputable def homE (c d : ℕ) : (Fin (c * d) → K) ≃ₗ[K] ((Fin d → K) →ₗ[K] (Fin c → K)) :=
  (LinearEquiv.funCongrLeft K K finProdFinEquiv).trans
    ((LinearEquiv.curry K K (Fin c) (Fin d)).trans Matrix.toLin')

/-- The matrix of a vector of length `cd`. -/
def unflat {c d : ℕ} (v : Fin (c * d) → K) : Matrix (Fin c) (Fin d) K :=
  Matrix.of fun i j => v (finProdFinEquiv (i, j))

theorem homE_apply {c d : ℕ} (v : Fin (c * d) → K) : homE c d v = Matrix.toLin' (unflat v) := rfl

/-! ### Intertwiners and generators -/

variable {G : Type} [Group G] {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W']
  [Module K W']

/-- **`Hom_G(W, W')`**: the intertwiners. -/
def homSub (σ : Representation K G W) (τ : Representation K G W') : Submodule K (W →ₗ[K] W') where
  carrier := {φ | ∀ g, φ ∘ₗ σ g = τ g ∘ₗ φ}
  add_mem' {φ ψ} hφ hψ g := by
    simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
    rw [LinearMap.add_comp, LinearMap.comp_add, hφ g, hψ g]
  zero_mem' g := by simp
  smul_mem' a φ hφ g := by
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hφ g]

theorem invariant_of_gens (σ : Representation K G W) {S : Set G}
    (hS : Subgroup.closure S = ⊤) {w : W} (h : ∀ s ∈ S, σ s w = w) : ∀ g, σ g w = w := by
  intro g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, mul_apply_eq_comp, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem intertwines_of_gens (σ : Representation K G W) (τ : Representation K G W') {S : Set G}
    (hS : Subgroup.closure S = ⊤) {φ : W →ₗ[K] W'} (h : ∀ s ∈ S, φ ∘ₗ σ s = τ s ∘ₗ φ) :
    φ ∈ homSub σ τ := by
  intro g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => ext; simp
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  | inv x _ hx =>
    ext w
    have e := LinearMap.congr_fun hx (σ x⁻¹ w)
    simp only [LinearMap.coe_comp, Function.comp_apply] at e ⊢
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at e
    rw [e, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

end GroupIso.F2ClCoh
