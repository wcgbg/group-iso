import GroupIso.MatrixGroup.Linear
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The centraliser of a classical group: common tools, `SL` and `Sp`

Tools for `GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar` (the centraliser of a
classical group in its natural representation is scalar; used at `matrix:local-structural-input-its-construction`, `thm:large-component`).

* `scalar_of_eig`: a matrix `C` is scalar when it has a set `P` of eigenvectors containing a
  nonzero subspace `U`, spanning `K^a`, such that every `v ∈ P \ U` has a partner `u ∈ U \ {0}`
  with `u + v ∈ P` (then `v`, `u` and `u + v` are eigenvectors, so `v` has the eigenvalue of `U`).
* `eig_of_comm`: a matrix commuting with a transvection `1 + v φᵀ` (`φ ≠ 0`) has `v` as an
  eigenvector; `transv` is the transvection as an element of `GL(a, K)` when `φ ⬝ v = 0`.
* `dual_vec`: for a nondegenerate `M` and independent `e_1, …, e_n`, the equations
  `e_iᵀ M x = c_i` have a solution.
* `sl_scalar`, `sp_scalar`: the cases `SL` and `Sp` (transvections and symplectic
  transvections).

All proved.
-/

namespace GroupIso.MatrixGroup.LCCent

open Matrix Module

variable {K : Type*} [Field K] {a : ℕ}

/-! ### Matrices with many eigenvectors -/

/-- Two vectors `u ≠ 0` and `w ∉ K u` are linearly independent. -/
theorem pair_indep {u w : Fin a → K} (hu : u ≠ 0) (hw : w ∉ Submodule.span K {u}) {s t : K}
    (h : s • u + t • w = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    refine hw (Submodule.mem_span_singleton.2 ⟨-(t⁻¹ * s), ?_⟩)
    have h2 : t • w = -(s • u) := eq_neg_of_add_eq_zero_right h
    calc (-(t⁻¹ * s)) • u = t⁻¹ • (t • w) := by rw [h2, smul_neg, neg_smul, mul_smul]
      _ = w := inv_smul_smul₀ ht w
  subst ht
  rw [zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right hu, rfl⟩

/-- If `u ≠ 0`, `w ∉ K u`, and `u`, `w`, `u + w` are eigenvectors of `C`, then `u` and `w` have
the same eigenvalue. -/
theorem eig_eq {C : Matrix (Fin a) (Fin a) K} {u w : Fin a → K} (hu : u ≠ 0)
    (hw : w ∉ Submodule.span K {u}) {α β γ : K} (h1 : C *ᵥ u = α • u) (h2 : C *ᵥ w = β • w)
    (h3 : C *ᵥ (u + w) = γ • (u + w)) : β = α := by
  rw [mulVec_add, h1, h2] at h3
  have h4 : (α - γ) • u + (β - γ) • w = 0 := by
    rw [sub_smul, sub_smul, smul_add] at *
    rw [← sub_eq_zero] at h3
    rw [← h3]
    abel
  obtain ⟨h5, h6⟩ := pair_indep hu hw h4
  linear_combination h6 - h5

/-- If every vector of a subspace `W` is an eigenvector of `C`, all of them have the eigenvalue
`c` of a nonzero `u ∈ W`. -/
theorem scalar_on {C : Matrix (Fin a) (Fin a) K} {W : Submodule K (Fin a → K)}
    (hW : ∀ w ∈ W, ∃ μ : K, C *ᵥ w = μ • w) {u : Fin a → K} (hu : u ∈ W) (hu0 : u ≠ 0) {c : K}
    (hc : C *ᵥ u = c • u) {w : Fin a → K} (hw : w ∈ W) : C *ᵥ w = c • w := by
  by_cases hwu : w ∈ Submodule.span K {u}
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hwu
    rw [mulVec_smul, hc, smul_comm]
  · obtain ⟨μ, hμ⟩ := hW w hw
    obtain ⟨ν, hν⟩ := hW (u + w) (W.add_mem hu hw)
    rw [hμ, eig_eq hu0 hwu hc hμ hν]

/-- **A matrix with enough eigenvectors is scalar.** Let `P` be a set of eigenvectors of `C`
spanning `K^a` and containing a subspace `U ≠ 0`, such that every `v ∈ P \ U` has some
`u ∈ U \ {0}` with `u + v ∈ P`. Then `C` is scalar. -/
theorem scalar_of_eig {C : Matrix (Fin a) (Fin a) K} (P : (Fin a → K) → Prop)
    (hP : ∀ v, P v → ∃ μ : K, C *ᵥ v = μ • v) (U : Submodule K (Fin a → K))
    (hUP : ∀ u ∈ U, P u) {u₀ : Fin a → K} (hu₀ : u₀ ∈ U) (hu₀0 : u₀ ≠ 0)
    (hadj : ∀ v, P v → v ∉ U → ∃ u ∈ U, u ≠ 0 ∧ P (u + v))
    (hspan : ∀ x, x ∈ Submodule.span K {v | P v}) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  obtain ⟨c, hc⟩ := hP u₀ (hUP u₀ hu₀)
  have hU : ∀ u ∈ U, C *ᵥ u = c • u := fun u hu =>
    scalar_on (fun w hw => hP w (hUP w hw)) hu₀ hu₀0 hc hu
  have hPc : ∀ v, P v → C *ᵥ v = c • v := by
    intro v hv
    by_cases hvU : v ∈ U
    · exact hU v hvU
    · obtain ⟨u, hu, hu0, huv⟩ := hadj v hv hvU
      have hvu : v ∉ Submodule.span K {u} := fun h =>
        hvU ((Submodule.span_singleton_le_iff_mem u U).2 hu h)
      obtain ⟨μ, hμ⟩ := hP v hv
      obtain ⟨ν, hν⟩ := hP (u + v) huv
      rw [hμ, eig_eq hu0 hvu (hU u hu) hμ hν]
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, smul_mulVec, one_mulVec]
  have hx := hspan x
  induction hx using Submodule.span_induction with
  | mem y hy => exact hPc y hy
  | zero => simp
  | add y z _ _ hy hz => rw [mulVec_add, hy, hz, smul_add]
  | smul t y _ hy => rw [mulVec_smul, hy, smul_comm]

/-- A matrix of which every nonzero vector is an eigenvector is scalar. -/
theorem scalar_of_all_eig (ha : 0 < a) {C : Matrix (Fin a) (Fin a) K}
    (h : ∀ v : Fin a → K, v ≠ 0 → ∃ μ : K, C *ᵥ v = μ • v) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  refine scalar_of_eig (fun _ => True) (fun v _ => ?_) ⊤ (fun _ _ => trivial)
    (u₀ := Pi.single ⟨0, ha⟩ 1) Submodule.mem_top (by simp)
    (fun v _ hv => absurd Submodule.mem_top hv) (fun x => by simp)
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · exact h v hv

/-! ### Linear algebra -/

/-- The linear form `x ↦ r ⬝ x`. -/
def dotL (r : Fin a → K) : (Fin a → K) →ₗ[K] K where
  toFun x := r ⬝ᵥ x
  map_add' := dotProduct_add r
  map_smul' c x := dotProduct_smul c r x

theorem dotL_apply (r x : Fin a → K) : dotL r x = r ⬝ᵥ x := rfl

/-- The kernel of a linear form meets a subspace `W` in codimension at most one. -/
theorem finrank_inf_ker (W : Submodule K (Fin a → K)) (r : Fin a → K) :
    finrank K W ≤ finrank K ↥(W ⊓ LinearMap.ker (dotL r)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker (dotL r))
  have h2 := Submodule.finrank_le (W ⊔ LinearMap.ker (dotL r))
  have h3 := LinearMap.finrank_range_add_finrank_ker (dotL r)
  have h4 : finrank K (LinearMap.range (dotL r)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (dotL r))
    rwa [Module.finrank_self] at this
  rw [Module.finrank_fin_fun] at h2 h3
  omega

/-- A subspace of positive dimension has a nonzero vector. -/
theorem exists_ne_zero_of_finrank {W : Submodule K (Fin a → K)} (hW : 0 < finrank K W) :
    ∃ u ∈ W, u ≠ 0 := by
  refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
  rw [h, finrank_bot] at hW
  exact lt_irrefl 0 hW

/-- A subspace of dimension at least `3` contains `u`, `w` with `w, u, v` independent, for any
`v ≠ 0`. -/
theorem exists_indep_three {W : Submodule K (Fin a → K)} (hW : 3 ≤ finrank K W)
    {v : Fin a → K} (hv : v ≠ 0) :
    ∃ u ∈ W, ∃ w ∈ W, LinearIndependent K ![w, u, v] := by
  have hle : ∀ {n : ℕ} (e : Fin n → Fin a → K), n < 3 →
      ¬ W ≤ Submodule.span K (Set.range e) := fun e hn h => by
    have h1 := Submodule.finrank_mono h
    have h2 := finrank_range_le_card (R := K) e
    rw [Fintype.card_fin] at h2
    exact absurd (hW.trans (h1.trans h2)) (by omega)
  obtain ⟨u, hu, hu'⟩ := IsConcreteLE.not_le_iff_exists.1 (hle ![v] (by norm_num))
  obtain ⟨w, hw, hw'⟩ := IsConcreteLE.not_le_iff_exists.1 (hle ![u, v] (by norm_num))
  refine ⟨u, hu, w, hw, ?_⟩
  have h1 : LinearIndependent K ![v] := linearIndependent_unique_iff.2 hv
  have h2 : LinearIndependent K ![u, v] := linearIndependent_finCons.2 ⟨h1, hu'⟩
  exact linearIndependent_finCons.2 ⟨h2, hw'⟩

/-- **Dual vectors**: for an invertible `M` and independent `e_1, …, e_n`, the equations
`e_iᵀ M x = c_i` have a solution. -/
theorem dual_vec {M : Matrix (Fin a) (Fin a) K} (hM : IsUnit M.det) {n : ℕ}
    {e : Fin n → Fin a → K} (he : LinearIndependent K e) (c : Fin n → K) :
    ∃ x, ∀ i, e i ⬝ᵥ M *ᵥ x = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span he).constr K c)
  let r : Fin a → K := fun k => g fun j => if k = j then 1 else 0
  have hr : ∀ y, g y = y ⬝ᵥ r := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ g y]
    rfl
  refine ⟨M⁻¹ *ᵥ r, fun i => ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv M hM, one_mulVec, ← hr]
  have := LinearMap.congr_fun hg ⟨e i, Submodule.subset_span (Set.mem_range_self i)⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, ← Basis.span_apply he i, Basis.constr_basis]

/-- A nondegenerate form does not vanish on a nonzero vector: `yᵀ M u ≠ 0` for some `y`. -/
theorem exists_dot_ne_zero {M : Matrix (Fin a) (Fin a) K} (hM : IsUnit M.det) {u : Fin a → K}
    (hu : u ≠ 0) : ∃ j : Fin a, (M *ᵥ u) j ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  have h0 : M *ᵥ u = 0 := funext h
  have := congrArg (fun z => M⁻¹ *ᵥ z) h0
  simpa [mulVec_mulVec, nonsing_inv_mul M hM] using this

/-! ### Transvections -/

/-- A matrix commuting with a transvection `1 + v φᵀ`, `φ ≠ 0`, has `v` as an eigenvector. -/
theorem eig_of_comm {C : Matrix (Fin a) (Fin a) K} {v φ : Fin a → K} (hφ : φ ≠ 0)
    (h : (1 + vecMulVec v φ) * C = C * (1 + vecMulVec v φ)) : ∃ μ : K, C *ᵥ v = μ • v := by
  have h' : vecMulVec v φ * C = C * vecMulVec v φ := by
    rw [add_mul, mul_add, one_mul, mul_one] at h
    exact add_left_cancel h
  rw [vecMulVec_mul, mul_vecMulVec] at h'
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hφ
  refine ⟨(φ ᵥ* C) j / φ j, funext fun i => ?_⟩
  have := congrFun (congrFun h' i) j
  simp only [vecMulVec_apply] at this
  have hj' : φ j ≠ 0 := hj
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj']
  linear_combination -this

theorem vecMulVec_sq {v φ : Fin a → K} (h : φ ⬝ᵥ v = 0) :
    vecMulVec v φ * vecMulVec v φ = 0 := by
  rw [vecMulVec_mul_vecMulVec, h, zero_smul]
  ext i j
  simp [vecMulVec_apply]

/-- The transvection `x ↦ x + (φ ⬝ x) v` for `φ ⬝ v = 0`, with inverse `x ↦ x - (φ ⬝ x) v`. -/
def transv (v φ : Fin a → K) (h : φ ⬝ᵥ v = 0) : GL (Fin a) K :=
  ⟨1 + vecMulVec v φ, 1 - vecMulVec v φ,
    by rw [mul_sub, mul_one, add_mul, one_mul, vecMulVec_sq h]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, vecMulVec_sq h]; abel⟩

theorem transv_val (v φ : Fin a → K) (h : φ ⬝ᵥ v = 0) :
    ((transv v φ h : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 + vecMulVec v φ := rfl

theorem det_transv {v φ : Fin a → K} (h : φ ⬝ᵥ v = 0) : (1 + vecMulVec v φ).det = 1 := by
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow, h, add_zero]

theorem transv_mulVec (v φ x : Fin a → K) : (1 + vecMulVec v φ) *ᵥ x = x + (φ ⬝ᵥ x) • v := by
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- A matrix is determined by its bilinear form. -/
theorem mat_eq_of_dot {M N : Matrix (Fin a) (Fin a) K}
    (h : ∀ x y, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ N *ᵥ y) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [single_dotProduct, mulVec_single_one] using this

/-! ### `SL` -/

/-- **`SL`**: a matrix commuting with `SL_a(K)` is scalar (it commutes with the elementary
transvections). -/
theorem sl_scalar {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1})
    {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct (M := C) fun t => by
    have hdet : IsUnit t.toMatrix.det := by rw [t.det]; exact isUnit_one
    have hmem : nonsingInvUnit t.toMatrix hdet ∈ T := by
      rw [← SetLike.mem_coe, hT]
      exact t.det
    exact hC _ hmem
  exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩

/-! ### `Sp` -/

/-- An alternating matrix (skew-symmetric with zero diagonal) gives an alternating form. -/
theorem dot_self_alt {B : Matrix (Fin a) (Fin a) K} (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0)
    (v : Fin a → K) : v ⬝ᵥ B *ᵥ v = 0 := by
  have hf : ∀ i j, v i * (B i j * v j) + v j * (B j i * v i) = 0 := by
    intro i j
    have : B j i = -B i j := by
      have := congrFun (congrFun hskew i) j
      simpa [transpose_apply] using this
    rw [this]; ring
  have h1 : v ⬝ᵥ B *ᵥ v = ∑ i, ∑ j, v i * (B i j * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  have h2 : ∀ i j, v i * (B i j * v j) =
      (if i < j then v i * (B i j * v j) else 0) + (if j < i then v i * (B i j * v j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then v i * (B i j * v j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact hf i j
  · simp

theorem dot_skew {B : Matrix (Fin a) (Fin a) K} (hskew : Bᵀ = -B) (x y : Fin a → K) :
    x ⬝ᵥ B *ᵥ y = -(y ⬝ᵥ B *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hskew, neg_mulVec, dotProduct_neg]

/-- **`Sp`**: a matrix commuting with `Sp_a(K, B)` is scalar (it commutes with the symplectic
transvections `x ↦ x + B(v, x) v`). -/
theorem sp_scalar (ha : 0 < a) {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det)
    (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B})
    {C : Matrix (Fin a) (Fin a) K}
    (hC : ∀ g ∈ T, (g : Matrix (Fin a) (Fin a) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin a) (Fin a) K) := by
  refine scalar_of_all_eig ha fun v hv => ?_
  have hvv : (v ᵥ* B) ⬝ᵥ v = 0 := by rw [← dotProduct_mulVec]; exact dot_self_alt hskew hdiag v
  have hφ : v ᵥ* B ≠ 0 := by
    intro h0
    apply hv
    have := congrArg (fun r => r ᵥ* B⁻¹) h0
    simpa [vecMul_vecMul, mul_nonsing_inv B hBu] using this
  have hmem : transv v (v ᵥ* B) hvv ∈ T := by
    rw [← SetLike.mem_coe, hT]
    show (1 + vecMulVec v (v ᵥ* B))ᵀ * B * (1 + vecMulVec v (v ᵥ* B)) = B
    refine mat_eq_of_dot fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, transv_mulVec,
      transv_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dot_skew hskew x v, dot_self_alt hskew hdiag v]
    ring
  exact eig_of_comm hφ (hC _ hmem)

end GroupIso.MatrixGroup.LCCent
