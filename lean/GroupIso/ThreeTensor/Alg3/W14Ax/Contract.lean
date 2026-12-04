import GroupIso.ThreeTensor.Alg3.W14Ax.Weights

/-!
# Contractions, insertions and root vectors in coordinates

For the symplectic cube `V^{⊗3}` (`V = K^{2m}` with the standard form `J`):

* the contractions `c₁₂, c₁₃, c₂₃ : V^{⊗3} → V` with `J` in two positions, and their values on
  basis tensors (`c12_bv`, `c13_bv`, `c23_bv`); they are `Sp`-equivariant (`c12_kr` and companions)
  and kill the derivations of the Lie algebra applied to anything they kill (`c12_dv` and
  companions);
* the insertions `ins₁₂, ins₁₃, ins₂₃ : V → V^{⊗3}` of the invariant tensor
  `ω = Σ_a sg a e_a ⊗ e_{a'}`
  (`Sp`-equivariant, `ins12_kr` and companions);
* the derivation of a root vector in coordinates (`dv_rv_apply`, `dv_lv_apply`).

These are the contraction and insertion maps of `cubic:mixed-powers` and of the symplectic
summands of `(***)` (`cubic:detection`). All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Contractions -/

/-- Contraction of positions `1, 2`. -/
def c12 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K) where
  toFun f z := ∑ x, sg x * f (x, pt x, z)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext z; simp [Finset.mul_sum, mul_left_comm]

/-- Contraction of positions `1, 3`. -/
def c13 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K) where
  toFun f y := ∑ x, sg x * f (x, y, pt x)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext z; simp [Finset.mul_sum, mul_left_comm]

/-- Contraction of positions `2, 3`. -/
def c23 : (I3 (Lt m) → K) →ₗ[K] (Lt m → K) where
  toFun f x := ∑ y, sg y * f (x, y, pt y)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext z; simp [Finset.mul_sum, mul_left_comm]

theorem c12_apply (f : I3 (Lt m) → K) (z : Lt m) : c12 f z = ∑ x, sg x * f (x, pt x, z) := rfl
theorem c13_apply (f : I3 (Lt m) → K) (y : Lt m) : c13 f y = ∑ x, sg x * f (x, y, pt x) := rfl
theorem c23_apply (f : I3 (Lt m) → K) (x : Lt m) : c23 f x = ∑ y, sg y * f (x, y, pt y) := rfl

theorem c23_bv (x y z a : Lt m) :
    c23 (bv (x, y, z) : I3 (Lt m) → K) a = if x = a ∧ z = pt y then sg y else 0 := by
  rw [c23_apply, Finset.sum_eq_single y]
  · by_cases h1 : x = a <;> by_cases h2 : z = pt y <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem c13_bv (x y z a : Lt m) :
    c13 (bv (x, y, z) : I3 (Lt m) → K) a = if y = a ∧ z = pt x then sg x else 0 := by
  rw [c13_apply, Finset.sum_eq_single x]
  · by_cases h1 : y = a <;> by_cases h2 : z = pt x <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem c12_bv (x y z a : Lt m) :
    c12 (bv (x, y, z) : I3 (Lt m) → K) a = if z = a ∧ y = pt x then sg x else 0 := by
  rw [c12_apply, Finset.sum_eq_single x]
  · by_cases h1 : z = a <;> by_cases h2 : y = pt x <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

/-! ## Insertions of the invariant tensor -/

/-- `v ↦ v ⊗ ω` (`ω` in positions `2, 3`). -/
def ins23 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun v ι := Jm ι.2.1 ι.2.2 * v ι.1
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

/-- `ω` in positions `1, 3`, `v` in position `2`. -/
def ins13 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun v ι := Jm ι.1 ι.2.2 * v ι.2.1
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

/-- `ω ⊗ v` (`ω` in positions `1, 2`). -/
def ins12 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K) where
  toFun v ι := Jm ι.1 ι.2.1 * v ι.2.2
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

theorem ins23_apply (v : Lt m → K) (x y z : Lt m) :
    ins23 v (x, y, z) = (if z = pt y then sg y else 0) * v x := rfl
theorem ins13_apply (v : Lt m → K) (x y z : Lt m) :
    ins13 v (x, y, z) = (if z = pt x then sg x else 0) * v y := rfl
theorem ins12_apply (v : Lt m → K) (x y z : Lt m) :
    ins12 v (x, y, z) = (if y = pt x then sg x else 0) * v z := rfl

/-! ## Single-position actions -/

theorem kr_X11_apply (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (kr X 1 1 *ᵥ w) (x, y, z) = ∑ u, X x u * w (u, y, z) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kr_1X1_apply (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (kr 1 X 1 *ᵥ w) (x, y, z) = ∑ v, X y v * w (x, v, z) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kr_11X_apply (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (kr 1 1 X *ᵥ w) (x, y, z) = ∑ t, X z t * w (x, y, t) := by
  simp [Matrix.mulVec, dotProduct, kr_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem dv_apply (X : Matrix (Lt m) (Lt m) K) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (dv X *ᵥ w) (x, y, z) =
      ∑ u, X x u * w (u, y, z) + ∑ v, X y v * w (x, v, z) + ∑ t, X z t * w (x, y, t) := by
  simp only [dv, Matrix.add_mulVec, Pi.add_apply, kr_X11_apply, kr_1X1_apply, kr_11X_apply]

theorem sum_rv (b c x : Lt m) (F : Lt m → K) :
    ∑ u, (rv b c : Matrix (Lt m) (Lt m) K) x u * F u =
      (if x = b then F c else 0) - sg b * sg c * (if x = pt c then F (pt b) else 0) := by
  simp only [rv_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  · by_cases h : x = b
    · subst h; simp
    · have h' : b ≠ x := fun e => h e.symm
      simp [h, h']
  · congr 1
    by_cases h : x = pt c
    · subst h; simp
    · have h' : pt c ≠ x := fun e => h e.symm
      simp [h, h']

theorem sum_lv (a x : Lt m) (F : Lt m → K) :
    ∑ u, (lv a : Matrix (Lt m) (Lt m) K) x u * F u = if x = a then F (pt a) else 0 := by
  by_cases h : x = a
  · subst h; simp [lv_apply]
  · have h' : a ≠ x := fun e => h e.symm
    simp [lv_apply, h, h']

/-- **The derivation of a root vector in coordinates.** -/
theorem dv_rv_apply (b c : Lt m) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (dv (rv b c) *ᵥ w) (x, y, z) =
      ((if x = b then w (c, y, z) else 0) -
          sg b * sg c * (if x = pt c then w (pt b, y, z) else 0)) +
        ((if y = b then w (x, c, z) else 0) -
          sg b * sg c * (if y = pt c then w (x, pt b, z) else 0)) +
        ((if z = b then w (x, y, c) else 0) -
          sg b * sg c * (if z = pt c then w (x, y, pt b) else 0)) := by
  rw [dv_apply, sum_rv, sum_rv, sum_rv]

theorem dv_lv_apply (a : Lt m) (w : I3 (Lt m) → K) (x y z : Lt m) :
    (dv (lv a) *ᵥ w) (x, y, z) =
      (if x = a then w (pt a, y, z) else 0) + (if y = a then w (x, pt a, z) else 0) +
        (if z = a then w (x, y, pt a) else 0) := by
  rw [dv_apply, sum_lv, sum_lv, sum_lv]

end GroupIso.W14Ax
