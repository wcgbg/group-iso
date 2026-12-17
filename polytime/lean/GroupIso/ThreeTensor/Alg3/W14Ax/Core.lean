import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The tensor cube in coordinates over a general letter type

Matrix algebra on the coordinates `L × L × L → K` of a tensor cube `V ⊗ V ⊗ V`, `V = K^L`, used
for the symplectic pure cube (`Sp.lean` and the following files):

* `kr A B C = A ⊗ₖ (B ⊗ₖ C)` and the pure tensors `t3 f g h = f ⊗ g ⊗ h` (`kr_t3`);
* the derivation `dv X = X ⊗ 1 ⊗ 1 + 1 ⊗ X ⊗ 1 + 1 ⊗ 1 ⊗ X`, linear and a Lie homomorphism
  (`dv_lie`), and its action on pure tensors (`dv_t3`);
* `Pres Y T`: the matrix `T` maps the subspace `Y` into itself; for a square-zero matrix `N` the
  root elements `kr (1 + tN) (1 + tN) (1 + tN)`, `t = ±1, ±2`, recover `12 · dv N` (the truncated
  exponential; `pres_dv_of_pres`).

This is the passage between root elements and root vectors in characteristic `p > 3` of
`GroupIso.W13Ax` (`W13Ax/Lie.lean`), for an arbitrary finite letter type. It supports the
highest-weight construction of `cubic:detection` for the symplectic groups (`cubic:detection`). All proved.
-/

namespace GroupIso.W14Ax

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

/-- Index triples `(x, y, z)` of the basis tensors `e_x ⊗ e_y ⊗ e_z`. -/
abbrev I3 (L : Type*) := L × L × L

/-- The Kronecker product `A ⊗ₖ (B ⊗ₖ C)` on index triples. -/
noncomputable def kr (A B C : Matrix L L K) : Matrix (I3 L) (I3 L) K := A ⊗ₖ (B ⊗ₖ C)

omit [Fintype L] [DecidableEq L] in
theorem kr_apply (A B C : Matrix L L K) (ι κ : I3 L) :
    kr A B C ι κ = A ι.1 κ.1 * (B ι.2.1 κ.2.1 * C ι.2.2 κ.2.2) := rfl

omit [DecidableEq L] in
theorem kr_mul (A B C A' B' C' : Matrix L L K) :
    kr A B C * kr A' B' C' = kr (A * A') (B * B') (C * C') := by
  simp only [kr, ← Matrix.mul_kronecker_mul]

omit [Fintype L] in
@[simp] theorem kr_one : kr (1 : Matrix L L K) 1 1 = 1 := by
  simp [kr]

omit [Fintype L] [DecidableEq L] in
@[simp] theorem kr_zero_left (B C : Matrix L L K) : kr 0 B C = 0 := by simp [kr]
omit [Fintype L] [DecidableEq L] in
@[simp] theorem kr_zero_mid (A C : Matrix L L K) : kr A 0 C = 0 := by simp [kr]
omit [Fintype L] [DecidableEq L] in
@[simp] theorem kr_zero_right (A B : Matrix L L K) : kr A B 0 = 0 := by simp [kr]

omit [Fintype L] [DecidableEq L] in
theorem kr_add_left (A A' B C : Matrix L L K) : kr (A + A') B C = kr A B C + kr A' B C := by
  simp [kr, Matrix.add_kronecker]

omit [Fintype L] [DecidableEq L] in
theorem kr_add_mid (A B B' C : Matrix L L K) : kr A (B + B') C = kr A B C + kr A B' C := by
  simp [kr, Matrix.add_kronecker, Matrix.kronecker_add]

omit [Fintype L] [DecidableEq L] in
theorem kr_add_right (A B C C' : Matrix L L K) : kr A B (C + C') = kr A B C + kr A B C' := by
  simp [kr, Matrix.kronecker_add]

omit [Fintype L] [DecidableEq L] in
theorem kr_smul_left (c : K) (A B C : Matrix L L K) : kr (c • A) B C = c • kr A B C := by
  simp [kr, Matrix.smul_kronecker]

omit [Fintype L] [DecidableEq L] in
theorem kr_smul_mid (c : K) (A B C : Matrix L L K) : kr A (c • B) C = c • kr A B C := by
  simp [kr, Matrix.smul_kronecker, Matrix.kronecker_smul]

omit [Fintype L] [DecidableEq L] in
theorem kr_smul_right (c : K) (A B C : Matrix L L K) : kr A B (c • C) = c • kr A B C := by
  simp [kr, Matrix.kronecker_smul]

omit [Fintype L] [DecidableEq L] in
theorem kr_sub_left (A A' B C : Matrix L L K) : kr (A - A') B C = kr A B C - kr A' B C := by
  rw [sub_eq_add_neg, kr_add_left, ← neg_one_smul K A', kr_smul_left]; simp [sub_eq_add_neg]

omit [Fintype L] [DecidableEq L] in
theorem kr_sub_mid (A B B' C : Matrix L L K) : kr A (B - B') C = kr A B C - kr A B' C := by
  rw [sub_eq_add_neg, kr_add_mid, ← neg_one_smul K B', kr_smul_mid]; simp [sub_eq_add_neg]

omit [Fintype L] [DecidableEq L] in
theorem kr_sub_right (A B C C' : Matrix L L K) : kr A B (C - C') = kr A B C - kr A B C' := by
  rw [sub_eq_add_neg, kr_add_right, ← neg_one_smul K C', kr_smul_right]; simp [sub_eq_add_neg]

/-! ## Pure tensors -/

/-- The pure tensor `f ⊗ g ⊗ h` in coordinates. -/
def t3 (f g h : L → K) : I3 L → K := fun ι => f ι.1 * (g ι.2.1 * h ι.2.2)

omit [Fintype L] [DecidableEq L] in
theorem t3_apply (f g h : L → K) (ι : I3 L) : t3 f g h ι = f ι.1 * (g ι.2.1 * h ι.2.2) := rfl

omit [DecidableEq L] in
theorem kr_t3 (A B C : Matrix L L K) (f g h : L → K) :
    kr A B C *ᵥ t3 f g h = t3 (A *ᵥ f) (B *ᵥ g) (C *ᵥ h) := by
  funext ι
  simp only [Matrix.mulVec, dotProduct, kr_apply, t3_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_add_left (f f' g h : L → K) : t3 (f + f') g h = t3 f g h + t3 f' g h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_add_mid (f g g' h : L → K) : t3 f (g + g') h = t3 f g h + t3 f g' h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_add_right (f g h h' : L → K) : t3 f g (h + h') = t3 f g h + t3 f g h' := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_sub_left (f f' g h : L → K) : t3 (f - f') g h = t3 f g h - t3 f' g h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_sub_mid (f g g' h : L → K) : t3 f (g - g') h = t3 f g h - t3 f g' h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_sub_right (f g h h' : L → K) : t3 f g (h - h') = t3 f g h - t3 f g h' := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_smul_left (c : K) (f g h : L → K) : t3 (c • f) g h = c • t3 f g h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_smul_mid (c : K) (f g h : L → K) : t3 f (c • g) h = c • t3 f g h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_smul_right (c : K) (f g h : L → K) : t3 f g (c • h) = c • t3 f g h := by
  funext ι; simp [t3_apply]; ring
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_zero_left (g h : L → K) : t3 0 g h = 0 := by funext ι; simp [t3_apply]
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_zero_mid (f h : L → K) : t3 f 0 h = 0 := by funext ι; simp [t3_apply]
omit [Fintype L] [DecidableEq L] in
@[simp] theorem t3_zero_right (f g : L → K) : t3 f g 0 = 0 := by funext ι; simp [t3_apply]

/-- The standard basis vector `e_x`. -/
abbrev ev (x : L) : L → K := Pi.single x 1

/-- The basis tensor `e_x ⊗ e_y ⊗ e_z`. -/
abbrev bv (ι : I3 L) : I3 L → K := Pi.single ι 1

omit [Fintype L] in
theorem bv_eq_t3 (x y z : L) : (bv (x, y, z) : I3 L → K) = t3 (ev x) (ev y) (ev z) := by
  funext ⟨a, b, c⟩
  simp only [t3_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> by_cases h3 : c = z <;> simp [h1, h2, h3]

/-! ## The derivation -/

/-- The derivation `X ⊗ 1 ⊗ 1 + 1 ⊗ X ⊗ 1 + 1 ⊗ 1 ⊗ X` of `X` on the cube. -/
noncomputable def dv (X : Matrix L L K) : Matrix (I3 L) (I3 L) K := kr X 1 1 + kr 1 X 1 + kr 1 1 X

theorem dv_t3 (X : Matrix L L K) (f g h : L → K) :
    dv X *ᵥ t3 f g h = t3 (X *ᵥ f) g h + t3 f (X *ᵥ g) h + t3 f g (X *ᵥ h) := by
  simp only [dv, Matrix.add_mulVec, kr_t3, Matrix.one_mulVec]

omit [Fintype L] in
theorem dv_add (X Y : Matrix L L K) : dv (X + Y) = dv X + dv Y := by
  simp only [dv, kr_add_left, kr_add_mid, kr_add_right]; abel

omit [Fintype L] in
theorem dv_smul (c : K) (X : Matrix L L K) : dv (c • X) = c • dv X := by
  simp only [dv, kr_smul_left, kr_smul_mid, kr_smul_right, smul_add]

omit [Fintype L] in
theorem dv_sub (X Y : Matrix L L K) : dv (X - Y) = dv X - dv Y := by
  simp only [dv, kr_sub_left, kr_sub_mid, kr_sub_right]; abel

/-- `dv` is a Lie homomorphism. -/
theorem dv_lie (X Y : Matrix L L K) : dv (X * Y - Y * X) = dv X * dv Y - dv Y * dv X := by
  simp only [dv, Matrix.add_mul, Matrix.mul_add, kr_mul, Matrix.mul_one, Matrix.one_mul,
    kr_sub_left, kr_sub_mid, kr_sub_right]
  abel

omit [Fintype L] in
theorem dv_diagonal (d : L → K) :
    dv (diagonal d) = diagonal (fun ι : I3 L => d ι.1 + d ι.2.1 + d ι.2.2) := by
  ext ι κ
  simp only [dv, Matrix.add_apply, kr_apply, Matrix.diagonal_apply, Matrix.one_apply]
  obtain ⟨a, b, c⟩ := ι
  obtain ⟨a', b', c'⟩ := κ
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

/-! ## The truncated exponential -/

/-- `X ⊗ X ⊗ 1 + X ⊗ 1 ⊗ X + 1 ⊗ X ⊗ X`. -/
noncomputable def dv2 (X : Matrix L L K) : Matrix (I3 L) (I3 L) K :=
  kr X X 1 + kr X 1 X + kr 1 X X

omit [Fintype L] in
theorem kr_one_add (t : K) (X : Matrix L L K) :
    kr (1 + t • X) (1 + t • X) (1 + t • X) = 1 + t • dv X + t ^ 2 • dv2 X + t ^ 3 • kr X X X := by
  simp only [dv, dv2, kr_add_left, kr_add_mid, kr_add_right, kr_smul_left, kr_smul_mid,
    kr_smul_right, kr_one, smul_add, smul_smul]
  module

/-! ## Preserving a subspace -/

/-- The matrix `T` maps the subspace `Y` into itself. -/
def Pres (Y : Submodule K (I3 L → K)) (T : Matrix (I3 L) (I3 L) K) : Prop :=
  ∀ y ∈ Y, T *ᵥ y ∈ Y

section Pres

variable {Y : Submodule K (I3 L → K)}

theorem pres_one : Pres Y 1 := fun y hy => by simpa using hy

omit [DecidableEq L] in
theorem pres_add {T T' : Matrix (I3 L) (I3 L) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T + T') := fun y hy => by
  rw [Matrix.add_mulVec]; exact Y.add_mem (h y hy) (h' y hy)

omit [DecidableEq L] in
theorem pres_sub {T T' : Matrix (I3 L) (I3 L) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T - T') := fun y hy => by
  rw [Matrix.sub_mulVec]; exact Y.sub_mem (h y hy) (h' y hy)

omit [DecidableEq L] in
theorem pres_smul (c : K) {T : Matrix (I3 L) (I3 L) K} (h : Pres Y T) : Pres Y (c • T) :=
  fun y hy => by rw [Matrix.smul_mulVec]; exact Y.smul_mem c (h y hy)

omit [DecidableEq L] in
theorem pres_mul {T T' : Matrix (I3 L) (I3 L) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T * T') := fun y hy => by
  rw [← Matrix.mulVec_mulVec]; exact h _ (h' y hy)

theorem pres_pow {T : Matrix (I3 L) (I3 L) K} (h : Pres Y T) (k : ℕ) : Pres Y (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact pres_one
  | succ k ih => rw [pow_succ]; exact pres_mul ih h

omit [DecidableEq L] in
theorem pres_of_smul {c : K} (hc : c ≠ 0) {T : Matrix (I3 L) (I3 L) K} (h : Pres Y (c • T)) :
    Pres Y T := by
  have := pres_smul c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **Root vectors from root elements**: if `kr (1 + tN) (1 + tN) (1 + tN)` preserves `Y` for
`t = ±1, ±2`, then so does the derivation `dv N` (`12 ≠ 0`). -/
theorem pres_dv_of_pres {N : Matrix L L K} (h12 : (12 : K) ≠ 0)
    (h : ∀ t : K, t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 →
      Pres Y (kr (1 + t • N) (1 + t • N) (1 + t • N))) :
    Pres Y (dv N) := by
  refine pres_of_smul h12 ?_
  have e : (12 : K) • dv N =
      (8 : K) • (kr (1 + (1 : K) • N) (1 + (1 : K) • N) (1 + (1 : K) • N) -
        kr (1 + (-1 : K) • N) (1 + (-1 : K) • N) (1 + (-1 : K) • N)) -
      (kr (1 + (2 : K) • N) (1 + (2 : K) • N) (1 + (2 : K) • N) -
        kr (1 + (-2 : K) • N) (1 + (-2 : K) • N) (1 + (-2 : K) • N)) := by
    simp only [kr_one_add]
    module
  rw [e]
  exact pres_sub (pres_smul _ (pres_sub (h 1 (by simp)) (h (-1) (by simp))))
    (pres_sub (h 2 (by simp)) (h (-2) (by simp)))

end Pres

end GroupIso.W14Ax
