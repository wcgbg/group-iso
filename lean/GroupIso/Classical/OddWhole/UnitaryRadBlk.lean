import GroupIso.Classical.OddWhole.UnitaryRadHom
import GroupIso.Classical.OddWhole.UnitaryOrbit

/-!
# `family:odd-whole-hom`, special unitary factors: block calculus for the radical

Helpers for the radical steps `unitary_radical_center` and `unitary_radical_odd`
(`family:odd-whole-hom`), namespace `GroupIso.Classical.P6Unit`, in the coordinates
`E ⊕ Z ⊕ E^∨` of `UnitaryStd.lean`:

* the nine blocks of a matrix on `E ⊕ Z ⊕ E^∨` (`bEE`, …, `bFF`, with `eq_blk3`) and the three
  parts of a vector (`vE`, `vZ`, `vF`);
* the two-sided products `T₁ Y T₂ᵀ` and the products `T v` for the Levi elements, the center and
  the elements `u(X, 0)` of the radical, block by block (`levi_sandwich`, `center_sandwich`,
  `rad_sandwich`, `levi_mulVec`, `center_mulVec`, `rad_mulVec`);
* the images of these elements under the Frobenius twist (`tdI_levi`, `tdI_center`, `tdI_rad`);
* the group identities in the parabolic: `u(0, B) u(0, B') = u(0, B + B')`,
  `ℓ(A) u(0, B) ℓ(A)⁻¹ = u(0, A B Aᴴ)`, `u(X, 0) u(X', 0) = u(X + X', β) = u(X + X', 0) u(0, β)`,
  `u(0, B) u(X, 0) = u(X, 0) u(0, B)` and `ℓ(A) u(X, 0) ℓ(A)⁻¹ = u(A X, 0)`
  (`family:odd-whole-hom`, "the cocycle commuting identities with this center");
* the resulting identities for a cocycle on the parabolic vanishing on the Levi
  (`coc_center_add`, `coc_center_levi`, `coc_rad_add`, `coc_rad_center`, `coc_rad_levi`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

section Blocks

variable {K : Type} [Field K] {m k : ℕ}

/-- The block `(E, E)`. -/
def bEE (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin m) K :=
  fun x y => Y (.inl (.inl x)) (.inl (.inl y))
/-- The block `(E, Z)`. -/
def bEZ (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin k) K :=
  fun x y => Y (.inl (.inl x)) (.inl (.inr y))
/-- The block `(E, E^∨)`. -/
def bEF (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin m) K :=
  fun x y => Y (.inl (.inl x)) (.inr y)
/-- The block `(Z, E)`. -/
def bZE (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin k) (Fin m) K :=
  fun x y => Y (.inl (.inr x)) (.inl (.inl y))
/-- The block `(Z, Z)`. -/
def bZZ (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin k) (Fin k) K :=
  fun x y => Y (.inl (.inr x)) (.inl (.inr y))
/-- The block `(Z, E^∨)`. -/
def bZF (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin k) (Fin m) K :=
  fun x y => Y (.inl (.inr x)) (.inr y)
/-- The block `(E^∨, E)`. -/
def bFE (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin m) K :=
  fun x y => Y (.inr x) (.inl (.inl y))
/-- The block `(E^∨, Z)`. -/
def bFZ (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin k) K :=
  fun x y => Y (.inr x) (.inl (.inr y))
/-- The block `(E^∨, E^∨)`. -/
def bFF (Y : Matrix (Idx m k) (Idx m k) K) : Matrix (Fin m) (Fin m) K :=
  fun x y => Y (.inr x) (.inr y)

theorem eq_blk3 (Y : Matrix (Idx m k) (Idx m k) K) :
    Y = blk3 (bEE Y) (bEZ Y) (bEF Y) (bZE Y) (bZZ Y) (bZF Y) (bFE Y) (bFZ Y) (bFF Y) :=
  blk3_eta Y

variable {a c g i : Matrix (Fin m) (Fin m) K} {b h : Matrix (Fin m) (Fin k) K}
  {d f : Matrix (Fin k) (Fin m) K} {e : Matrix (Fin k) (Fin k) K}

@[simp] theorem bEE_blk3 : bEE (blk3 a b c d e f g h i) = a := rfl
@[simp] theorem bEZ_blk3 : bEZ (blk3 a b c d e f g h i) = b := rfl
@[simp] theorem bEF_blk3 : bEF (blk3 a b c d e f g h i) = c := rfl
@[simp] theorem bZE_blk3 : bZE (blk3 a b c d e f g h i) = d := rfl
@[simp] theorem bZZ_blk3 : bZZ (blk3 a b c d e f g h i) = e := rfl
@[simp] theorem bZF_blk3 : bZF (blk3 a b c d e f g h i) = f := rfl
@[simp] theorem bFE_blk3 : bFE (blk3 a b c d e f g h i) = g := rfl
@[simp] theorem bFZ_blk3 : bFZ (blk3 a b c d e f g h i) = h := rfl
@[simp] theorem bFF_blk3 : bFF (blk3 a b c d e f g h i) = i := rfl

theorem blk3_transpose :
    (blk3 a b c d e f g h i)ᵀ = blk3 aᵀ dᵀ gᵀ bᵀ eᵀ hᵀ cᵀ fᵀ iᵀ := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem blk3_map (φ : K →+* K) :
    (blk3 a b c d e f g h i).map φ =
      blk3 (a.map φ) (b.map φ) (c.map φ) (d.map φ) (e.map φ) (f.map φ) (g.map φ) (h.map φ)
        (i.map φ) := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem blk3_add {a' c' g' i' : Matrix (Fin m) (Fin m) K} {b' h' : Matrix (Fin m) (Fin k) K}
    {d' f' : Matrix (Fin k) (Fin m) K} {e' : Matrix (Fin k) (Fin k) K} :
    blk3 a b c d e f g h i + blk3 a' b' c' d' e' f' g' h' i' =
      blk3 (a + a') (b + b') (c + c') (d + d') (e + e') (f + f') (g + g') (h + h') (i + i') := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem blk3_sub {a' c' g' i' : Matrix (Fin m) (Fin m) K} {b' h' : Matrix (Fin m) (Fin k) K}
    {d' f' : Matrix (Fin k) (Fin m) K} {e' : Matrix (Fin k) (Fin k) K} :
    blk3 a b c d e f g h i - blk3 a' b' c' d' e' f' g' h' i' =
      blk3 (a - a') (b - b') (c - c') (d - d') (e - e') (f - f') (g - g') (h - h') (i - i') := by
  ext x y
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

@[simp] theorem bEE_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bEE (Y + Y') = bEE Y + bEE Y' := rfl
@[simp] theorem bEZ_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bEZ (Y + Y') = bEZ Y + bEZ Y' := rfl
@[simp] theorem bEF_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bEF (Y + Y') = bEF Y + bEF Y' := rfl
@[simp] theorem bZE_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bZE (Y + Y') = bZE Y + bZE Y' := rfl
@[simp] theorem bZZ_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bZZ (Y + Y') = bZZ Y + bZZ Y' := rfl
@[simp] theorem bZF_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bZF (Y + Y') = bZF Y + bZF Y' := rfl
@[simp] theorem bFE_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bFE (Y + Y') = bFE Y + bFE Y' := rfl
@[simp] theorem bFZ_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bFZ (Y + Y') = bFZ Y + bFZ Y' := rfl
@[simp] theorem bFF_add (Y Y' : Matrix (Idx m k) (Idx m k) K) : bFF (Y + Y') = bFF Y + bFF Y' := rfl

/-- The Levi element acts block by block. -/
theorem levi_sandwich (A₁ A₁' A₂ A₂' : Matrix (Fin m) (Fin m) K) (Y : Matrix (Idx m k) (Idx m k) K) :
    blk3 A₁ 0 0 0 1 0 0 0 A₁' * Y * (blk3 A₂ 0 0 0 1 0 0 0 A₂')ᵀ =
      blk3 (A₁ * bEE Y * A₂ᵀ) (A₁ * bEZ Y) (A₁ * bEF Y * A₂'ᵀ) (bZE Y * A₂ᵀ) (bZZ Y)
        (bZF Y * A₂'ᵀ) (A₁' * bFE Y * A₂ᵀ) (A₁' * bFZ Y) (A₁' * bFF Y * A₂'ᵀ) := by
  conv_lhs => rw [eq_blk3 Y]
  rw [blk3_transpose, blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- The center element `u(0, B)` acts block by block. -/
theorem center_sandwich (B₁ B₂ : Matrix (Fin m) (Fin m) K) (Y : Matrix (Idx m k) (Idx m k) K) :
    blk3 1 0 B₁ 0 1 0 0 0 1 * Y * (blk3 1 0 B₂ 0 1 0 0 0 1)ᵀ =
      blk3 (bEE Y + B₁ * bFE Y + bEF Y * B₂ᵀ + B₁ * bFF Y * B₂ᵀ) (bEZ Y + B₁ * bFZ Y)
        (bEF Y + B₁ * bFF Y) (bZE Y + bZF Y * B₂ᵀ) (bZZ Y) (bZF Y) (bFE Y + bFF Y * B₂ᵀ) (bFZ Y)
        (bFF Y) := by
  conv_lhs => rw [eq_blk3 Y]
  rw [blk3_transpose, blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- The element `u(X, 0)` acts block by block on matrices with vanishing blocks
`(E^∨, E^∨)`, `(E^∨, Z)`, `(Z, E^∨)`. -/
theorem rad_sandwich (X₁ X₂ : Matrix (Fin m) (Fin k) K) (Q₁ Q₂ : Matrix (Fin m) (Fin m) K)
    (R₁ R₂ : Matrix (Fin k) (Fin m) K) (Y : Matrix (Idx m k) (Idx m k) K) (hFF : bFF Y = 0)
    (hFZ : bFZ Y = 0) (hZF : bZF Y = 0) :
    blk3 1 X₁ Q₁ 0 1 R₁ 0 0 1 * Y * (blk3 1 X₂ Q₂ 0 1 R₂ 0 0 1)ᵀ =
      blk3 (bEE Y + X₁ * bZE Y + Q₁ * bFE Y + (bEZ Y + X₁ * bZZ Y) * X₂ᵀ + bEF Y * Q₂ᵀ)
        (bEZ Y + X₁ * bZZ Y + bEF Y * R₂ᵀ) (bEF Y) (bZE Y + R₁ * bFE Y + bZZ Y * X₂ᵀ) (bZZ Y) 0
        (bFE Y) 0 0 := by
  conv_lhs => rw [eq_blk3 Y]
  rw [hFF, hFZ, hZF, blk3_transpose, blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.add_mul, Matrix.mul_assoc]

/-- The three parts of a vector on `E ⊕ Z ⊕ E^∨`. -/
def vE (v : Idx m k → K) : Fin m → K := fun x => v (.inl (.inl x))
/-- The `Z`-part. -/
def vZ (v : Idx m k → K) : Fin k → K := fun x => v (.inl (.inr x))
/-- The `E^∨`-part. -/
def vF (v : Idx m k → K) : Fin m → K := fun x => v (.inr x)

omit [Field K] in
theorem eq_vec3 (v : Idx m k → K) : v = Sum.elim (Sum.elim (vE v) (vZ v)) (vF v) := by
  ext x
  rcases x with (x | x) | x <;> rfl

omit [Field K] in
@[simp] theorem vE_elim (u : Fin m → K) (w : Fin k → K) (u' : Fin m → K) :
    vE (Sum.elim (Sum.elim u w) u') = u := rfl
omit [Field K] in
@[simp] theorem vZ_elim (u : Fin m → K) (w : Fin k → K) (u' : Fin m → K) :
    vZ (Sum.elim (Sum.elim u w) u') = w := rfl
omit [Field K] in
@[simp] theorem vF_elim (u : Fin m → K) (w : Fin k → K) (u' : Fin m → K) :
    vF (Sum.elim (Sum.elim u w) u') = u' := rfl

theorem levi_mulVec (A A' : Matrix (Fin m) (Fin m) K) (v : Idx m k → K) :
    blk3 A 0 0 0 1 0 0 0 A' *ᵥ v = Sum.elim (Sum.elim (A *ᵥ vE v) (vZ v)) (A' *ᵥ vF v) := by
  rw [blk3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  rfl

theorem center_mulVec (B : Matrix (Fin m) (Fin m) K) (v : Idx m k → K) :
    blk3 1 0 B 0 1 0 0 0 1 *ᵥ v = Sum.elim (Sum.elim (vE v + B *ᵥ vF v) (vZ v)) (vF v) := by
  rw [blk3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  rfl

theorem rad_mulVec (X : Matrix (Fin m) (Fin k) K) (Q : Matrix (Fin m) (Fin m) K)
    (R : Matrix (Fin k) (Fin m) K) (v : Idx m k → K) :
    blk3 1 X Q 0 1 R 0 0 1 *ᵥ v =
      Sum.elim (Sum.elim (vE v + X *ᵥ vZ v + Q *ᵥ vF v) (vZ v + R *ᵥ vF v)) (vF v) := by
  rw [blk3_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  rfl

end Blocks

/-! ## The elements under the Frobenius twist -/

section Twist

variable {K : Type} [Field K] {m k : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]

theorem map_zero_frob {α β : Type} (r : ℕ) :
    (0 : Matrix α β K).map (iterateFrobenius K p r) = 0 :=
  Matrix.map_zero _ (map_zero _)

theorem map_one_frob {α : Type} [DecidableEq α] (r : ℕ) :
    (1 : Matrix α α K).map (iterateFrobenius K p r) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem tdI_levi (r : ℕ) (σ : K ≃+* K) (A : GL (Fin m) K) :
    ((tdI p r false (leviHom (k := k) σ A) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) =
      blk3 ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p r)) 0 0 0 1 0 0 0
        ((cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).map (iterateFrobenius K p r)) := by
  rw [tdI_false_val, leviHom_val, leviMat, blk3_map]
  simp only [map_zero_frob, map_one_frob]

theorem tdI_center (r : ℕ) (B : Matrix (Fin m) (Fin m) K) :
    ((tdI p r false (centerGL (k := k) B) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) =
      blk3 1 0 (B.map (iterateFrobenius K p r)) 0 1 0 0 0 1 := by
  rw [tdI_false_val]
  change (centerMat B).map _ = _
  rw [centerMat, blk3_map]
  simp only [map_zero_frob, map_one_frob]

theorem tdI_rad (r : ℕ) (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (HZ : Matrix (Fin k) (Fin k) K)
    (X : Matrix (Fin m) (Fin k) K) :
    ((tdI p r false (radGL σ h2 HZ X 0) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) =
      blk3 1 (X.map (iterateFrobenius K p r))
        ((0 - (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r)) 0 1
        ((-(HZ⁻¹ * cT σ X)).map (iterateFrobenius K p r)) 0 0 1 := by
  rw [tdI_false_val]
  change (radMat σ HZ X 0).map _ = _
  rw [radMat, blk3_map]
  simp only [map_zero_frob, map_one_frob]

end Twist

/-! ## Identities in the parabolic -/

section Group

variable {K : Type} [Field K] {m k : ℕ}

theorem cT_mul_cT_inv (σ : K ≃+* K) (A : GL (Fin m) K) :
    cT σ (A : Matrix (Fin m) (Fin m) K) * cT σ ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      1 := by
  rw [← cT_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cT_one]

theorem cT_mul_cT_inv' (σ : K ≃+* K) (A : GL (Fin m) K) :
    cT σ (A : Matrix (Fin m) (Fin m) K) * cT σ (A : Matrix (Fin m) (Fin m) K)⁻¹ = 1 := by
  rw [← Matrix.coe_units_inv, cT_mul_cT_inv]

theorem centerMat_mul (B B' : Matrix (Fin m) (Fin m) K) :
    (centerMat B : Matrix (Idx m k) (Idx m k) K) * centerMat B' = centerMat (B + B') := by
  unfold centerMat
  rw [blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [add_comm]

theorem leviMat_centerMat (σ : K ≃+* K) (A : GL (Fin m) K) (B : Matrix (Fin m) (Fin m) K) :
    (leviMat σ A : Matrix (Idx m k) (Idx m k) K) * centerMat B =
      centerMat ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) *
        leviMat σ A := by
  unfold leviMat centerMat
  rw [blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_assoc, cT_mul_cT_inv']

theorem centerMat_radMat (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K)
    (X : Matrix (Fin m) (Fin k) K) (B : Matrix (Fin m) (Fin m) K) :
    (centerMat B : Matrix (Idx m k) (Idx m k) K) * radMat σ HZ X 0 =
      radMat σ HZ X 0 * centerMat B := by
  unfold centerMat radMat
  rw [blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [add_comm]

theorem leviMat_radMat (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K)
    (A : GL (Fin m) K) (X : Matrix (Fin m) (Fin k) K) :
    (leviMat σ A : Matrix (Idx m k) (Idx m k) K) * radMat σ HZ X 0 =
      radMat σ HZ ((A : Matrix (Fin m) (Fin m) K) * X) 0 * leviMat σ A := by
  have e1 : cT σ ((A : Matrix (Fin m) (Fin m) K) * X) * cT σ ((A⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = cT σ X := by
    rw [cT_mul, Matrix.mul_assoc, cT_mul_cT_inv, Matrix.mul_one]
  unfold leviMat radMat
  rw [blk3_mul, blk3_mul]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp only [zero_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_assoc, e1, neg_zero,
      Matrix.mul_one]
  · simp
  · simp
  · simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.neg_mul,
      Matrix.mul_assoc, e1]
  · simp
  · simp
  · simp

theorem radMat_mul_radMat (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (HZ : Matrix (Fin k) (Fin k) K)
    (X X' : Matrix (Fin m) (Fin k) K) :
    (radMat σ HZ X 0 : Matrix (Idx m k) (Idx m k) K) * radMat σ HZ X' 0 =
      radMat σ HZ (X + X') ((2 : K)⁻¹ • (X' * HZ⁻¹ * cT σ X - X * HZ⁻¹ * cT σ X')) := by
  unfold radMat
  rw [blk3_mul]
  have hh : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [add_comm]
  · simp only [Matrix.one_mul, Matrix.mul_one, zero_sub, Matrix.mul_neg, cT_add, Matrix.mul_add,
      Matrix.add_mul]
    simp only [← Matrix.mul_assoc]
    set P := X * HZ⁻¹ * cT σ X
    set P' := X' * HZ⁻¹ * cT σ X'
    set R := X * HZ⁻¹ * cT σ X'
    set R' := X' * HZ⁻¹ * cT σ X
    have hR : -R = -((2 : K)⁻¹ • R) + -((2 : K)⁻¹ • R) := by
      rw [← neg_add, ← add_smul, hh, one_smul]
    rw [hR, smul_sub, smul_add, smul_add, smul_add]
    abel
  · simp
  · simp
  · simp [cT_add, Matrix.mul_add]
  · simp
  · simp
  · simp

/-- `u(X, B)` with `B` antihermitian only through the parameter: the parameter of
`u(X, 0) u(X', 0)` is antihermitian. -/
theorem radMat_param_antiherm (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (HZ : Matrix (Fin k) (Fin k) K) (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det)
    (X X' : Matrix (Fin m) (Fin k) K) :
    cT σ ((2 : K)⁻¹ • (X' * HZ⁻¹ * cT σ X - X * HZ⁻¹ * cT σ X')) =
      -((2 : K)⁻¹ • (X' * HZ⁻¹ * cT σ X - X * HZ⁻¹ * cT σ X')) := by
  have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [cT_smul, cT_sub, cT_mul, cT_mul, cT_mul, cT_mul, cT_cT hσ, cT_cT hσ, hHi, hσ2, ← smul_neg,
    neg_sub]
  simp only [Matrix.mul_assoc]

end Group

/-! ## Cocycles on the parabolic vanishing on the Levi -/

section Coc

variable {K : Type} [Field K] {m k : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
  {ρ : Representation K (GL (Idx m k) K) W} {σ : K ≃+* K} {HZ : Matrix (Fin k) (Fin k) K}
  {c : GL (Idx m k) K → W}

theorem coc_one (hc : CocOn ρ (parab m k σ HZ) c) : c 1 = 0 := by
  have := hc 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [mul_one, map_one, one_apply_eq_self] at this
  exact (add_eq_left.1 this.symm)

/-- A cocycle on the parabolic vanishing at `h ∈ P₀` is equivariant for conjugation by `h`. -/
theorem coc_conj (hc : CocOn ρ (parab m k σ HZ) c) {h u : GL (Idx m k) K}
    (hh : h ∈ parab m k σ HZ) (hch : c h = 0) (hu : u ∈ parab m k σ HZ) :
    c (h * u * h⁻¹) = ρ h (c u) := by
  have hhi : h⁻¹ ∈ parab m k σ HZ := Subgroup.inv_mem _ hh
  have hci : c h⁻¹ = 0 := by
    have := hc h hh h⁻¹ hhi
    rw [mul_inv_cancel, coc_one hc, hch, zero_add] at this
    have h' := congrArg (ρ h⁻¹) this
    rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at h'
    exact h'.symm
  rw [hc _ (Subgroup.mul_mem _ hh hu) _ hhi, hc _ hh _ hu, hch, hci, map_zero, add_zero, zero_add]

/-- If `g u = u' g` with `g` in the Levi, then `c u' = g · c u`. -/
theorem coc_intertwine (hc : CocOn ρ (parab m k σ HZ) c)
    (hL : ∀ g ∈ leviSub m k σ, c g = 0) {g u u' : GL (Idx m k) K} (hg : g ∈ leviSub m k σ)
    (hu : u ∈ parab m k σ HZ) (h : g * u = u' * g) : c u' = ρ g (c u) := by
  have : u' = g * u * g⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [this]
  exact coc_conj hc (leviSub_le_parab σ HZ hg) (hL g hg) hu

theorem centerGL_mem_parab {B : Matrix (Fin m) (Fin m) K} (hB : cT σ B = -B) :
    (centerGL B : GL (Idx m k) K) ∈ parab m k σ HZ :=
  radSet_subset_parab σ HZ (centerSet_subset_radSet σ HZ ⟨B, hB, rfl⟩)

theorem radGL_mem_parab (h2 : (2 : K) ≠ 0) (X : Matrix (Fin m) (Fin k) K) :
    radGL σ h2 HZ X 0 ∈ parab m k σ HZ :=
  radSet_subset_parab σ HZ (radXSet_subset_radSet σ HZ ⟨X, rfl⟩)

theorem leviHom_mem_leviSub {A : GL (Fin m) K} (hA : A ∈ detK0 m σ) :
    leviHom (k := k) σ A ∈ leviSub m k σ := ⟨A, hA, rfl⟩

/-- `c(u(0, B + B')) = c(u(0, B)) + u(0, B) · c(u(0, B'))`. -/
theorem coc_center_add (hc : CocOn ρ (parab m k σ HZ) c) {B B' : Matrix (Fin m) (Fin m) K}
    (hB : cT σ B = -B) (hB' : cT σ B' = -B') :
    c (centerGL (B + B')) = c (centerGL B) + ρ (centerGL B) (c (centerGL B')) := by
  have : (centerGL (B + B') : GL (Idx m k) K) = centerGL B * centerGL B' :=
    Units.ext (centerMat_mul B B').symm
  rw [this, hc _ (centerGL_mem_parab hB) _ (centerGL_mem_parab hB')]

/-- `c(u(0, A B Aᴴ)) = ℓ(A) · c(u(0, B))`. -/
theorem coc_center_levi (hc : CocOn ρ (parab m k σ HZ) c)
    (hL : ∀ g ∈ leviSub m k σ, c g = 0) {A : GL (Fin m) K} (hA : A ∈ detK0 m σ)
    {B : Matrix (Fin m) (Fin m) K} (hB : cT σ B = -B) :
    c (centerGL ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K))) =
      ρ (leviHom σ A) (c (centerGL B)) :=
  coc_intertwine hc hL (leviHom_mem_leviSub hA) (centerGL_mem_parab hB)
    (Units.ext (leviMat_centerMat σ A B))

/-- `c(u(X + X', 0)) = c(u(X, 0)) + u(X, 0) · c(u(X', 0))` when `c` vanishes on the center. -/
theorem coc_rad_add (hσ : ∀ x, σ (σ x) = x) (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det)
    (h2 : (2 : K) ≠ 0) (hc : CocOn ρ (parab m k σ HZ) c)
    (hC : ∀ g ∈ centerSet σ, c g = 0) (X X' : Matrix (Fin m) (Fin k) K) :
    c (radGL σ h2 HZ (X + X') 0) =
      c (radGL σ h2 HZ X 0) + ρ (radGL σ h2 HZ X 0) (c (radGL σ h2 HZ X' 0)) := by
  set β := (2 : K)⁻¹ • (X' * HZ⁻¹ * cT σ X - X * HZ⁻¹ * cT σ X')
  have hβ : cT σ β = -β := radMat_param_antiherm σ hσ HZ hHZ hdet X X'
  have e1 : radGL σ h2 HZ X 0 * radGL σ h2 HZ X' 0 = radGL σ h2 HZ (X + X') 0 * centerGL β := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    change radMat σ HZ X 0 * radMat σ HZ X' 0 = radMat σ HZ (X + X') 0 * centerMat β
    rw [radMat_mul_radMat σ h2, radMat_decomp]
  have := hc _ (radGL_mem_parab h2 X) _ (radGL_mem_parab h2 X')
  rw [e1, hc _ (radGL_mem_parab h2 _) _ (centerGL_mem_parab hβ), hC (centerGL β) ⟨β, hβ, rfl⟩, map_zero,
    add_zero] at this
  exact this

/-- `u(0, B) · c(u(X, 0)) = c(u(X, 0))` when `c` vanishes on the center ("the cocycle commuting
identities with this center", `family:odd-whole-hom`). -/
theorem coc_rad_center (h2 : (2 : K) ≠ 0) (hc : CocOn ρ (parab m k σ HZ) c)
    (hC : ∀ g ∈ centerSet σ, c g = 0) (X : Matrix (Fin m) (Fin k) K)
    {B : Matrix (Fin m) (Fin m) K} (hB : cT σ B = -B) :
    ρ (centerGL B) (c (radGL σ h2 HZ X 0)) = c (radGL σ h2 HZ X 0) := by
  have e1 : (centerGL B : GL (Idx m k) K) * radGL σ h2 HZ X 0 = radGL σ h2 HZ X 0 * centerGL B :=
    Units.ext (centerMat_radMat σ HZ X B)
  have h1 := hc _ (centerGL_mem_parab hB) _ (radGL_mem_parab h2 X)
  have h2' := hc _ (radGL_mem_parab h2 X) _ (centerGL_mem_parab (HZ := HZ) hB)
  rw [e1, h2', hC (centerGL B) ⟨B, hB, rfl⟩, map_zero, add_zero, zero_add] at h1
  exact h1.symm

/-- `c(u(A X, 0)) = ℓ(A) · c(u(X, 0))`. -/
theorem coc_rad_levi (h2 : (2 : K) ≠ 0)
    (hc : CocOn ρ (parab m k σ HZ) c) (hL : ∀ g ∈ leviSub m k σ, c g = 0) {A : GL (Fin m) K}
    (hA : A ∈ detK0 m σ) (X : Matrix (Fin m) (Fin k) K) :
    c (radGL σ h2 HZ ((A : Matrix (Fin m) (Fin m) K) * X) 0) =
      ρ (leviHom σ A) (c (radGL σ h2 HZ X 0)) :=
  coc_intertwine hc hL (leviHom_mem_leviSub hA) (radGL_mem_parab h2 X)
    (Units.ext (leviMat_radMat σ HZ A X))

end Coc

end GroupIso.Classical.P6Unit
