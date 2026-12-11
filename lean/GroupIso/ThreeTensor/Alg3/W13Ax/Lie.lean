import GroupIso.ThreeTensor.Alg3.W12Ax.MAct

/-!
# Root elements on the cubic product: the derivation of a square-zero matrix

Matrix algebra on the coordinates `Idx n → K` of a cubic product (`W11Ax/Act.lean`,
`W12Ax/MAct.lean`) used to compare invariant subspaces of a group of matrices with those of
`SL_n(K)` (`USpan.lean`):

* `kr A B C = A ⊗ₖ (B ⊗ₖ C)` and the action `actG d h = kr h h (θ_d h)`, with `θ_d h = h`
  (`d = false`, the pure cube `W11Ax.act`) or `θ_d h = h^{-t}` (`d = true`, the mixed product
  `W12Ax.actM`);
* the derivation `sG d X = X ⊗ 1 ⊗ 1 + 1 ⊗ X ⊗ 1 + 1 ⊗ 1 ⊗ τ_d X` (`τ_d X = X` or `-Xᵀ`), linear
  in `X`;
* for a square-zero matrix `N`, `actG d (1 + c N) = 1 + c s + c² s₂ + c³ s₃` with `s = sG d N`,
  `s² = 2 s₂` and `s³ = 6 s₃` (`kr_one_add`, `sq_s`, `cube_s`): the truncated exponential;
* `Pres Y T`: the matrix `T` maps the subspace `Y` into itself. If `actG d (1 + t N)` preserves
  `Y` for `t = ±1, ±2` then so does `12 sG d N` (`pres_s_of_pres`), and if `sG d N` preserves `Y`
  then so does `actG d (1 + c N)` for every `c` (`pres_one_add_of_pres_s`), when `6 ≠ 0` in `K`;
* `sG d` is equivariant for conjugation (`kr_conj`).

This is the passage between root elements and root vectors of the hyperalgebra in characteristic
`p > 3`, used for the comparison of the cubic products of `SU_n` and `SL_n` (`cubic:highest-weight-setup`,
"a single connected classical group", and the twisted form of Steinberg's restriction theorem,
`cubic:finite-restriction`). All proved.
-/

namespace GroupIso.W13Ax

open Matrix GroupIso.W11Ax GroupIso.W12Ax
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ}

/-- The Kronecker product `A ⊗ₖ (B ⊗ₖ C)` on index triples. -/
noncomputable def kr (A B C : Matrix (Fin n) (Fin n) K) : Matrix (Idx n) (Idx n) K :=
  A ⊗ₖ (B ⊗ₖ C)

theorem kr_mul (A B C A' B' C' : Matrix (Fin n) (Fin n) K) :
    kr A B C * kr A' B' C' = kr (A * A') (B * B') (C * C') := by
  simp only [kr, ← Matrix.mul_kronecker_mul]

@[simp] theorem kr_one : kr (1 : Matrix (Fin n) (Fin n) K) 1 1 = 1 := by
  simp [kr]

@[simp] theorem kr_zero_left (B C : Matrix (Fin n) (Fin n) K) : kr 0 B C = 0 := by
  simp [kr]

@[simp] theorem kr_zero_mid (A C : Matrix (Fin n) (Fin n) K) : kr A 0 C = 0 := by
  simp [kr]

@[simp] theorem kr_zero_right (A B : Matrix (Fin n) (Fin n) K) : kr A B 0 = 0 := by
  simp [kr]

theorem kr_add_left (A A' B C : Matrix (Fin n) (Fin n) K) :
    kr (A + A') B C = kr A B C + kr A' B C := by
  simp [kr, Matrix.add_kronecker]

theorem kr_add_mid (A B B' C : Matrix (Fin n) (Fin n) K) :
    kr A (B + B') C = kr A B C + kr A B' C := by
  simp [kr, Matrix.add_kronecker, Matrix.kronecker_add]

theorem kr_add_right (A B C C' : Matrix (Fin n) (Fin n) K) :
    kr A B (C + C') = kr A B C + kr A B C' := by
  simp [kr, Matrix.kronecker_add]

theorem kr_smul_left (c : K) (A B C : Matrix (Fin n) (Fin n) K) :
    kr (c • A) B C = c • kr A B C := by
  simp [kr, Matrix.smul_kronecker]

theorem kr_smul_mid (c : K) (A B C : Matrix (Fin n) (Fin n) K) :
    kr A (c • B) C = c • kr A B C := by
  simp [kr, Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem kr_smul_right (c : K) (A B C : Matrix (Fin n) (Fin n) K) :
    kr A B (c • C) = c • kr A B C := by
  simp [kr, Matrix.kronecker_smul]

theorem act3_eq_kr (A B C : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    act3 A B C f = kr A B C *ᵥ f := rfl

/-! ## The truncated exponential -/

section Exp

variable (A B C : Matrix (Fin n) (Fin n) K)

/-- `A ⊗ 1 ⊗ 1 + 1 ⊗ B ⊗ 1 + 1 ⊗ 1 ⊗ C`. -/
noncomputable def s1 : Matrix (Idx n) (Idx n) K := kr A 1 1 + kr 1 B 1 + kr 1 1 C

/-- `A ⊗ B ⊗ 1 + A ⊗ 1 ⊗ C + 1 ⊗ B ⊗ C`. -/
noncomputable def s2 : Matrix (Idx n) (Idx n) K := kr A B 1 + kr A 1 C + kr 1 B C

theorem kr_one_add (t : K) :
    kr (1 + t • A) (1 + t • B) (1 + t • C) =
      1 + t • s1 A B C + t ^ 2 • s2 A B C + t ^ 3 • kr A B C := by
  simp only [s1, s2, kr_add_left, kr_add_mid, kr_add_right, kr_smul_left, kr_smul_mid,
    kr_smul_right, kr_one, smul_add, smul_smul]
  module

variable {A B C}

theorem sq_s (hA : A * A = 0) (hB : B * B = 0) (hC : C * C = 0) :
    s1 A B C * s1 A B C = (2 : K) • s2 A B C := by
  simp only [s1, s2, Matrix.add_mul, Matrix.mul_add, kr_mul, Matrix.mul_one, Matrix.one_mul, hA,
    hB, hC, kr_zero_left, kr_zero_mid, kr_zero_right, add_zero, zero_add]
  module

theorem cube_s (hA : A * A = 0) (hB : B * B = 0) (hC : C * C = 0) :
    s1 A B C * s1 A B C * s1 A B C = (6 : K) • kr A B C := by
  rw [sq_s hA hB hC]
  simp only [s1, s2, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, kr_mul, Matrix.mul_one,
    Matrix.one_mul, hA, hB, hC, kr_zero_left, kr_zero_mid, kr_zero_right, add_zero, zero_add]
  module

end Exp

/-! ## Preserving a subspace -/

/-- The matrix `T` maps the subspace `Y` into itself. -/
def Pres (Y : Submodule K (Idx n → K)) (T : Matrix (Idx n) (Idx n) K) : Prop :=
  ∀ y ∈ Y, T *ᵥ y ∈ Y

section Pres

variable {Y : Submodule K (Idx n → K)}

theorem pres_one : Pres Y 1 := fun y hy => by simpa using hy

theorem pres_add {T T' : Matrix (Idx n) (Idx n) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T + T') := fun y hy => by
  rw [Matrix.add_mulVec]; exact Y.add_mem (h y hy) (h' y hy)

theorem pres_sub {T T' : Matrix (Idx n) (Idx n) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T - T') := fun y hy => by
  rw [Matrix.sub_mulVec]; exact Y.sub_mem (h y hy) (h' y hy)

theorem pres_smul (c : K) {T : Matrix (Idx n) (Idx n) K} (h : Pres Y T) : Pres Y (c • T) :=
  fun y hy => by rw [Matrix.smul_mulVec]; exact Y.smul_mem c (h y hy)

theorem pres_mul {T T' : Matrix (Idx n) (Idx n) K} (h : Pres Y T) (h' : Pres Y T') :
    Pres Y (T * T') := fun y hy => by
  rw [← Matrix.mulVec_mulVec]; exact h _ (h' y hy)

theorem pres_of_smul {c : K} (hc : c ≠ 0) {T : Matrix (Idx n) (Idx n) K} (h : Pres Y (c • T)) :
    Pres Y T := by
  have := pres_smul c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **Extraction of the derivation.** If the root elements `kr (1 + t A) (1 + t B) (1 + t C)`
preserve `Y` for `t = ±1, ±2`, then so does `12 (A ⊗ 1 ⊗ 1 + 1 ⊗ B ⊗ 1 + 1 ⊗ 1 ⊗ C)`. -/
theorem pres_s1_of_pres {A B C : Matrix (Fin n) (Fin n) K}
    (h : ∀ t : K, t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 →
      Pres Y (kr (1 + t • A) (1 + t • B) (1 + t • C))) :
    Pres Y ((12 : K) • s1 A B C) := by
  have e : (12 : K) • s1 A B C =
      (8 : K) • (kr (1 + (1 : K) • A) (1 + (1 : K) • B) (1 + (1 : K) • C) -
        kr (1 + (-1 : K) • A) (1 + (-1 : K) • B) (1 + (-1 : K) • C)) -
      (kr (1 + (2 : K) • A) (1 + (2 : K) • B) (1 + (2 : K) • C) -
        kr (1 + (-2 : K) • A) (1 + (-2 : K) • B) (1 + (-2 : K) • C)) := by
    simp only [kr_one_add]
    module
  rw [e]
  exact pres_sub (pres_smul _ (pres_sub (h 1 (by simp)) (h (-1) (by simp))))
    (pres_sub (h 2 (by simp)) (h (-2) (by simp)))

/-- **From the derivation to the root elements.** If `s = A ⊗ 1 ⊗ 1 + 1 ⊗ B ⊗ 1 + 1 ⊗ 1 ⊗ C`
(square-zero `A, B, C`) preserves `Y` and `6 ≠ 0`, then `kr (1 + c A) (1 + c B) (1 + c C)`
preserves `Y` for every `c`. -/
theorem pres_kr_of_pres_s1 {A B C : Matrix (Fin n) (Fin n) K} (hA : A * A = 0) (hB : B * B = 0)
    (hC : C * C = 0) (h6 : (6 : K) ≠ 0) (hs : Pres Y (s1 A B C)) (c : K) :
    Pres Y (kr (1 + c • A) (1 + c • B) (1 + c • C)) := by
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by rw [show (6 : K) = 2 * 3 by norm_num, h, zero_mul])
  have hs2 : Pres Y (s2 A B C) :=
    pres_of_smul h2 (by rw [← sq_s hA hB hC]; exact pres_mul hs hs)
  have hs3 : Pres Y (kr A B C) :=
    pres_of_smul h6 (by rw [← cube_s hA hB hC]; exact pres_mul (pres_mul hs hs) hs)
  rw [kr_one_add]
  exact pres_add (pres_add (pres_add pres_one (pres_smul _ hs)) (pres_smul _ hs2))
    (pres_smul _ hs3)

end Pres

/-! ## The pure and the mixed action -/

/-- The third slot: `θ_d h = h` (pure cube) or `h^{-t}` (mixed product). -/
noncomputable def th (d : Bool) (h : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  if d then (h⁻¹)ᵀ else h

/-- The derivative of `θ_d`: `τ_d X = X` or `-Xᵀ`. -/
def ta (d : Bool) (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  if d then -Xᵀ else X

/-- The action `h ⊗ h ⊗ θ_d h` on the cubic product. -/
noncomputable def actG (d : Bool) (h : Matrix (Fin n) (Fin n) K) : Matrix (Idx n) (Idx n) K :=
  kr h h (th d h)

/-- The derivation `X ⊗ 1 ⊗ 1 + 1 ⊗ X ⊗ 1 + 1 ⊗ 1 ⊗ τ_d X`. -/
noncomputable def sG (d : Bool) (X : Matrix (Fin n) (Fin n) K) : Matrix (Idx n) (Idx n) K :=
  s1 X X (ta d X)

theorem actG_false_mulVec (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    actG false h *ᵥ f = act h f := rfl

theorem actG_true_mulVec (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    actG true h *ᵥ f = actM h f := rfl

theorem th_mul (d : Bool) (g h : Matrix (Fin n) (Fin n) K) : th d (g * h) = th d g * th d h := by
  cases d <;> simp [th, Matrix.mul_inv_rev, Matrix.transpose_mul]

theorem th_one (d : Bool) : th d (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  cases d <;> simp [th]

theorem actG_mul (d : Bool) (g h : Matrix (Fin n) (Fin n) K) :
    actG d (g * h) = actG d g * actG d h := by
  rw [actG, actG, actG, kr_mul, th_mul]

theorem actG_one (d : Bool) : actG d (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [actG, th_one, kr_one]

theorem ta_add (d : Bool) (X X' : Matrix (Fin n) (Fin n) K) : ta d (X + X') = ta d X + ta d X' := by
  cases d <;> simp [ta, Matrix.transpose_add]; abel

theorem ta_smul (d : Bool) (c : K) (X : Matrix (Fin n) (Fin n) K) : ta d (c • X) = c • ta d X := by
  cases d <;> simp [ta, Matrix.transpose_smul]

theorem ta_sq {d : Bool} {N : Matrix (Fin n) (Fin n) K} (hN : N * N = 0) : ta d N * ta d N = 0 := by
  cases d
  · simpa [ta] using hN
  · simp [ta, ← Matrix.transpose_mul, hN]

theorem th_one_add {d : Bool} {N : Matrix (Fin n) (Fin n) K} (hN : N * N = 0) (c : K) :
    th d (1 + c • N) = 1 + c • ta d N := by
  cases d
  · rfl
  · have h : (1 + c • N) * (1 - c • N) = 1 := by
      simp [Matrix.mul_sub, Matrix.add_mul, hN]
    simp only [th, ta, ite_true, Matrix.inv_eq_right_inv h, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, smul_neg]
    abel

theorem sG_add (d : Bool) (X X' : Matrix (Fin n) (Fin n) K) : sG d (X + X') = sG d X + sG d X' := by
  simp only [sG, s1, ta_add, kr_add_left, kr_add_mid, kr_add_right]
  abel

theorem sG_smul (d : Bool) (c : K) (X : Matrix (Fin n) (Fin n) K) : sG d (c • X) = c • sG d X := by
  simp only [sG, s1, ta_smul, kr_smul_left, kr_smul_mid, kr_smul_right, smul_add]

theorem actG_one_add {d : Bool} {N : Matrix (Fin n) (Fin n) K} (hN : N * N = 0) (c : K) :
    actG d (1 + c • N) = kr (1 + c • N) (1 + c • N) (1 + c • ta d N) := by
  rw [actG, th_one_add hN]

/-- **Root vectors from root elements**: if `actG d (1 + t N)` preserves `Y` for `t = ±1, ±2`
(`N² = 0`, `12 ≠ 0`) then so does the derivation `sG d N`. -/
theorem pres_sG_of_pres {d : Bool} {Y : Submodule K (Idx n → K)} {N : Matrix (Fin n) (Fin n) K}
    (hN : N * N = 0) (h12 : (12 : K) ≠ 0)
    (h : ∀ t : K, t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 → Pres Y (actG d (1 + t • N))) :
    Pres Y (sG d N) :=
  pres_of_smul h12 (pres_s1_of_pres fun t ht => by rw [← actG_one_add hN]; exact h t ht)

/-- **Root elements from root vectors**: if the derivation `sG d N` preserves `Y` (`N² = 0`,
`6 ≠ 0`) then so does `actG d (1 + c N)` for every `c`. -/
theorem pres_actG_of_pres_sG {d : Bool} {Y : Submodule K (Idx n → K)}
    {N : Matrix (Fin n) (Fin n) K} (hN : N * N = 0) (h6 : (6 : K) ≠ 0) (hs : Pres Y (sG d N))
    (c : K) : Pres Y (actG d (1 + c • N)) := by
  rw [actG_one_add hN]
  exact pres_kr_of_pres_s1 hN hN (ta_sq hN) h6 hs c

/-! ## Conjugation -/

theorem th_inv_mul {d : Bool} {g g' : Matrix (Fin n) (Fin n) K} (h : g * g' = 1) :
    th d g * th d g' = 1 := by
  rw [← th_mul, h, th_one]

theorem ta_conj (d : Bool) {g g' : Matrix (Fin n) (Fin n) K} (h : g * g' = 1)
    (X : Matrix (Fin n) (Fin n) K) : th d g * ta d X * th d g' = ta d (g * X * g') := by
  cases d
  · rfl
  · simp only [th, ta, ite_true, Matrix.inv_eq_right_inv h, Matrix.inv_eq_left_inv h,
      Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]

/-- **Conjugation of the derivation**: `actG d g · sG d X · actG d g⁻¹ = sG d (g X g⁻¹)`. -/
theorem kr_conj (d : Bool) {g g' : Matrix (Fin n) (Fin n) K} (h : g * g' = 1)
    (X : Matrix (Fin n) (Fin n) K) : actG d g * sG d X * actG d g' = sG d (g * X * g') := by
  have h1 : th d g * th d g' = 1 := th_inv_mul h
  simp only [actG, sG, s1, Matrix.add_mul, Matrix.mul_add, kr_mul, Matrix.mul_one, h, h1,
    ta_conj d h]

end GroupIso.W13Ax
