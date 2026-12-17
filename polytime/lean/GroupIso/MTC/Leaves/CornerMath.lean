import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# `struct:corner-isomorphism`: the facts behind the algorithm

`prelim:algebra-structures`. The algorithm (`MTC/Leaves/CornerAlg.lean`) works in the matrix factors of
`E/J`: for each factor it computes bases `x_i` of the image of `P = π(e)_j` and `y_i` of the image
of `1 - P`, a matrix `U` with `U x_i = 0` and `U y_i = x_i`, lifts `U` to `u₀ ∈ E`, puts
`u = e u₀ e'` and solves linear equations for `v`. This file proves:

* `exists_pair_of_lift`: the lifting step of the proof (`struct:corner-isomorphism`), for any lift `u₀`
  of the first component of a pair modulo a nilpotent kernel: then `u = e u₀ e'` has a partner
  `v`. (`GroupIso.IsCornerIso.of_surjective` is the case of some lift.)
* `rank_eq_of_pair`: in a matrix factor, a pair forces `rank P = rank (1 - P)` (`struct:corner-isomorphism`).
* `exists_pair_of_basis`: if `x` and `y` are bases of the images of `P` and `1 - P` of the same
  size, every `U` with `U x_i = 0` and `U y_i = x_i` has a partner `W`; and such a `U` exists
  (`exists_U_of_basis`). This is "choose inverse maps between these images and extend each by
  zero on the complementary image" (`struct:corner-isomorphism`).
-/

namespace GroupIso.MTC.Leaves

open Matrix

/-! ### Lifting a pair -/

/-- **The lifting step** (`struct:corner-isomorphism`), for a given lift. Let `f` have a kernel of
nilpotent elements, let `e` be idempotent, and let `(ub, vb)` be a pair for `f e`, with
`vb = f w₀`. For every `u₀` with `f u₀ = ub`, the element `u = e u₀ (1 - e)` has a partner `v`:
`(1 - e) v e = v`, `u v = e` and `v u = 1 - e`. -/
theorem exists_pair_of_lift {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hnil : ∀ x, f x = 0 → IsNilpotent x) {e : R} (he : IsIdempotentElem e) {u₀ w₀ : R}
    (hu : f e * f u₀ * (1 - f e) = f u₀) (hv : (1 - f e) * f w₀ * f e = f w₀)
    (huv : f u₀ * f w₀ = f e) (hvu : f w₀ * f u₀ = 1 - f e) :
    ∃ v : R, (1 - e) * v * e = v ∧ (e * u₀ * (1 - e)) * v = e ∧
      v * (e * u₀ * (1 - e)) = 1 - e := by
  obtain ⟨e', he'def⟩ : ∃ e', e' = 1 - e := ⟨_, rfl⟩
  have he' : IsIdempotentElem e' := he'def ▸ he.one_sub
  have hf' : f e' = 1 - f e := by rw [he'def, map_sub, map_one]
  obtain ⟨u, hudef⟩ : ∃ u, u = e * u₀ * e' := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = e' * w₀ * e := ⟨_, rfl⟩
  have hfu : f u = f u₀ := by rw [hudef, map_mul, map_mul, hf', hu]
  have hfw : f w = f w₀ := by rw [hwdef, map_mul, map_mul, hf', hv]
  have eu : e * u = u := by rw [hudef, ← mul_assoc, ← mul_assoc, he.eq]
  have ue : u * e' = u := by rw [hudef, mul_assoc, he'.eq]
  have ew : e' * w = w := by rw [hwdef, ← mul_assoc, ← mul_assoc, he'.eq]
  have we : w * e = w := by rw [hwdef, mul_assoc, he.eq]
  obtain ⟨j, hj⟩ : ∃ j, j = u * w - e := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = w * u - e' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := (hnil j (by rw [hj, map_sub, map_mul, hfu, hfw, huv, sub_self])).isUnit_one_add
  obtain ⟨t, ht⟩ :=
    (hnil k (by rw [hk, map_sub, map_mul, hfu, hfw, hvu, hf', sub_self])).isUnit_one_add
  have huwl : u * w = e * (1 + j) := by
    rw [hj, mul_add, mul_one, mul_sub, ← mul_assoc, eu, he.eq]; abel
  have hwur : w * u = (1 + k) * e' := by
    rw [hk, add_mul, one_mul, sub_mul, mul_assoc, ue, he'.eq]; abel
  have hs₁ : (1 + j) * (↑s⁻¹ : R) = 1 := by rw [← hs, Units.mul_inv]
  have ht₂ : (↑t⁻¹ : R) * (1 + k) = 1 := by rw [← ht, Units.inv_mul]
  have h1 : u * w * (e * ↑s⁻¹ * e) = e := by
    calc u * w * (e * ↑s⁻¹ * e) = u * (w * e) * ↑s⁻¹ * e := by simp only [mul_assoc]
      _ = e * ((1 + j) * ↑s⁻¹) * e := by rw [we, huwl]; simp only [mul_assoc]
      _ = e := by rw [hs₁, mul_one, he.eq]
  have h3 : e' * ↑t⁻¹ * e' * (w * u) = e' := by
    calc e' * ↑t⁻¹ * e' * (w * u) = e' * ↑t⁻¹ * ((e' * w) * u) := by simp only [mul_assoc]
      _ = e' * (↑t⁻¹ * (1 + k)) * e' := by rw [ew, hwur]; simp only [mul_assoc]
      _ = e' := by rw [ht₂, mul_one, he'.eq]
  have hv' : w * (e * ↑s⁻¹ * e) = e' * ↑t⁻¹ * e' * w := by
    calc w * (e * ↑s⁻¹ * e) = e' * w * (e * ↑s⁻¹ * e) := by rw [ew]
      _ = e' * ↑t⁻¹ * e' * (w * u) * w * (e * ↑s⁻¹ * e) := by rw [h3]
      _ = e' * ↑t⁻¹ * e' * w * (u * w * (e * ↑s⁻¹ * e)) := by simp only [mul_assoc]
      _ = e' * ↑t⁻¹ * e' * w := by rw [h1, mul_assoc (e' * ↑t⁻¹ * e') w e, we]
  refine ⟨w * (e * ↑s⁻¹ * e), ?_, ?_, ?_⟩
  · rw [← he'def]
    calc e' * (w * (e * ↑s⁻¹ * e)) * e = (e' * w) * (e * ↑s⁻¹ * (e * e)) := by
          simp only [mul_assoc]
      _ = w * (e * ↑s⁻¹ * e) := by rw [ew, he.eq]
  · rw [← he'def, ← hudef, ← mul_assoc u w, h1]
  · rw [← he'def, ← hudef, hv', mul_assoc (e' * ↑t⁻¹ * e') w u, h3]

/-! ### Ranks in a matrix factor -/

/-- In a matrix factor, a pair `U = P U (1 - P)`, `W = (1 - P) W P`, `U W = P`, `W U = 1 - P`
forces `rank P = rank (1 - P)` (`struct:corner-isomorphism`). -/
theorem rank_eq_of_pair {K : Type*} [CommRing K] [StrongRankCondition K] {a : ℕ} {P U W : Matrix (Fin a) (Fin a) K}
    (hU : P * U * (1 - P) = U) (hW : (1 - P) * W * P = W) (hUW : U * W = P)
    (hWU : W * U = 1 - P) : P.rank = (1 - P).rank := by
  apply le_antisymm
  · calc P.rank = (U * W).rank := by rw [hUW]
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ = (P * U * (1 - P)).rank := by rw [hU]
      _ ≤ (1 - P).rank := Matrix.rank_mul_le_right _ _
  · calc (1 - P).rank = (W * U).rank := by rw [hWU]
      _ ≤ W.rank := Matrix.rank_mul_le_left _ _
      _ = ((1 - P) * W * P).rank := by rw [hW]
      _ ≤ P.rank := Matrix.rank_mul_le_right _ _

/-! ### Bases of the two images -/

section Basis

variable {K : Type*} [Field K] {a s : ℕ} {P : Matrix (Fin a) (Fin a) K}
  {x y : Fin s → (Fin a → K)}

theorem mulVec_eq_self_of_mem_range (hP : IsIdempotentElem P) {z : Fin a → K}
    (hz : z ∈ LinearMap.range P.mulVecLin) : P *ᵥ z = z := by
  obtain ⟨w, rfl⟩ := hz
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP.eq]

theorem mulVec_eq_zero_of_mem_range (hP : IsIdempotentElem P) {z : Fin a → K}
    (hz : z ∈ LinearMap.range (1 - P).mulVecLin) : P *ᵥ z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
    hP.eq, sub_self, Matrix.zero_mulVec]

variable (hP : IsIdempotentElem P) (hx : LinearIndependent K x) (hy : LinearIndependent K y)
  (hxs : Submodule.span K (Set.range x) = LinearMap.range P.mulVecLin)
  (hys : Submodule.span K (Set.range y) = LinearMap.range (1 - P).mulVecLin)

include hP hxs in
theorem P_mulVec_x (i : Fin s) : P *ᵥ x i = x i :=
  mulVec_eq_self_of_mem_range hP (hxs ▸ Submodule.subset_span ⟨i, rfl⟩)

include hP hys in
theorem P_mulVec_y (i : Fin s) : P *ᵥ y i = 0 :=
  mulVec_eq_zero_of_mem_range hP (hys ▸ Submodule.subset_span ⟨i, rfl⟩)

include hP hx hy hxs hys in
/-- The two bases together form a basis of `K^a`. -/
theorem linearIndependent_sum : LinearIndependent K (Sum.elim x y) := by
  refine hx.sum_type hy ?_
  rw [hxs, hys, Submodule.disjoint_def]
  intro z hz hz'
  have h1 := mulVec_eq_self_of_mem_range hP hz
  rw [mulVec_eq_zero_of_mem_range hP hz'] at h1
  exact h1.symm

include hxs hys in
theorem span_sum : Submodule.span K (Set.range (Sum.elim x y)) = ⊤ := by
  rw [Set.Sum.elim_range, Submodule.span_union, hxs, hys, eq_top_iff]
  intro z _
  have : z = P *ᵥ z + (1 - P) *ᵥ z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [this]
  exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨z, rfl⟩

/-- The basis `x ⊔ y` of `K^a`. -/
noncomputable def sumBasis : Module.Basis (Fin s ⊕ Fin s) K (Fin a → K) :=
  Module.Basis.mk (linearIndependent_sum hP hx hy hxs hys) (span_sum hxs hys).ge

include hP hx hy hxs hys in
/-- Matrices agreeing on the vectors `x_i` and `y_i` are equal. -/
theorem matrix_eq_of_sum {M N : Matrix (Fin a) (Fin a) K} (h1 : ∀ i, M *ᵥ x i = N *ᵥ x i)
    (h2 : ∀ i, M *ᵥ y i = N *ᵥ y i) : M = N := by
  have : M.mulVecLin = N.mulVecLin := by
    refine (sumBasis hP hx hy hxs hys).ext fun k => ?_
    rcases k with i | i
    · simpa [sumBasis] using h1 i
    · simpa [sumBasis] using h2 i
  exact Matrix.toLin'.injective this

include hP hx hy hxs hys in
/-- A matrix with prescribed values on the `x_i` and the `y_i`. -/
theorem exists_matrix_of_sum (fx fy : Fin s → (Fin a → K)) :
    ∃ M : Matrix (Fin a) (Fin a) K, (∀ i, M *ᵥ x i = fx i) ∧ ∀ i, M *ᵥ y i = fy i := by
  let φ := (sumBasis hP hx hy hxs hys).constr K (Sum.elim fx fy)
  refine ⟨LinearMap.toMatrix' φ, fun i => ?_, fun i => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    have h := (sumBasis hP hx hy hxs hys).constr_basis K (Sum.elim fx fy) (Sum.inl i)
    simp only [sumBasis, Module.Basis.mk_apply, Sum.elim_inl] at h
    exact h
  · rw [LinearMap.toMatrix'_mulVec]
    have h := (sumBasis hP hx hy hxs hys).constr_basis K (Sum.elim fx fy) (Sum.inr i)
    simp only [sumBasis, Module.Basis.mk_apply, Sum.elim_inr] at h
    exact h

include hP hx hy hxs hys in
/-- **Inverse maps between the two images** (`struct:corner-isomorphism`). If `U x_i = 0` and
`U y_i = x_i`, then `W` with `W x_i = y_i` and `W y_i = 0` completes a pair for `P`. -/
theorem exists_pair_of_basis {U : Matrix (Fin a) (Fin a) K} (hU0 : ∀ i, U *ᵥ x i = 0)
    (hU1 : ∀ i, U *ᵥ y i = x i) :
    ∃ W : Matrix (Fin a) (Fin a) K, P * U * (1 - P) = U ∧ (1 - P) * W * P = W ∧ U * W = P ∧
      W * U = 1 - P := by
  obtain ⟨W, hW0, hW1⟩ := exists_matrix_of_sum hP hx hy hxs hys y 0
  have Px := P_mulVec_x hP hxs
  have Py := P_mulVec_y hP hys
  have Qx : ∀ i, (1 - P) *ᵥ x i = 0 := fun i => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Px, sub_self]
  have Qy : ∀ i, (1 - P) *ᵥ y i = y i := fun i => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Py, sub_zero]
  refine ⟨W, matrix_eq_of_sum hP hx hy hxs hys (fun i => ?_) (fun i => ?_),
    matrix_eq_of_sum hP hx hy hxs hys (fun i => ?_) (fun i => ?_),
    matrix_eq_of_sum hP hx hy hxs hys (fun i => ?_) (fun i => ?_),
    matrix_eq_of_sum hP hx hy hxs hys (fun i => ?_) (fun i => ?_)⟩ <;>
    simp only [← Matrix.mulVec_mulVec, Px, Py, Qx, Qy, hU0, hU1, hW0, hW1, Pi.zero_apply,
      Matrix.mulVec_zero]

end Basis

end GroupIso.MTC.Leaves
