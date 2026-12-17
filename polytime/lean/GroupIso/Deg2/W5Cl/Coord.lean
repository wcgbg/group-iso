import GroupIso.Deg2.W5Cl.Defs
import GroupIso.Algo.FqLinAlg.Spec

/-!
# Prime-field coordinates of a summand of the target model

A summand of the target model (`SumPres`) is `Mat(a × b, L)²` over a presented field `L`, with `g`
acting by `Y ↦ ρ₁(g) Y ρ₂(g)ᵀ`; the flattened coordinates (`ModelPres.unflat`) list, for each entry
`(x, y)` of the first copy, the coefficients of the entry in the power basis of `L`. This file
gives these coordinates (`Coord`) and the prime-field matrices of the left and right actions:

* `cvec a w`: the vector of `L^a` with power-basis coordinates `w` (as in `presCoord`);
* `RcolM C`, `RrowM C`: the matrices acting by `C` on every column, resp. every row, of the
  coordinates; `Coord_RcolM`: if `C` is the coordinate matrix of `A` on `L^a`, then
  `Coord (RcolM C · u) = A · Coord u`; `Coord_RrowM`: likewise `Coord (RrowM C · u) = Coord u · Aᵀ`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical

noncomputable section

variable (P : ℕ) (S : SumPres)

local notation "θ" => AdjoinRoot.root S.field.toPoly

/-- The vector of `L^a` with power-basis coordinates `w` (entry `x f + t` is the coefficient of
`θ^t` in entry `x`), as in `presCoord`. -/
def cvec (a : ℕ) (w : Fin (a * S.field.deg) → ZMod P) : Fin a → S.L :=
  fun x => ∑ t : Fin S.field.deg,
    (((w (finProdFinEquiv (x, t))).val : ZMod S.field.p) : S.L) * θ ^ (t : ℕ)

theorem presCoord_eq (a d : ℕ) (E : FMat) (v : Fin d → ZMod P) :
    presCoord S.field a E v = cvec P S a (decMat (decFp P) (a * S.field.deg) d E *ᵥ v) := rfl

/-- The coordinates of the first copy of a summand: entry `(x, y)` has power-basis coefficients
at `(x b + y) f + t`. -/
def Coord (u : Fin (S.a * S.b * S.field.deg) → ZMod P) : Matrix (Fin S.a) (Fin S.b) S.L :=
  Matrix.of fun x y => ∑ t : Fin S.field.deg,
    (((u (finProdFinEquiv (finProdFinEquiv (x, y), t))).val : ZMod S.field.p) : S.L) *
      θ ^ (t : ℕ)

/-- The coordinates of the column `y`. -/
def colS (u : Fin (S.a * S.b * S.field.deg) → ZMod P) (y : Fin S.b) :
    Fin (S.a * S.field.deg) → ZMod P :=
  fun r => u (finProdFinEquiv (finProdFinEquiv (r.divNat, y), r.modNat))

/-- The coordinates of the row `x`. -/
def rowS (u : Fin (S.a * S.b * S.field.deg) → ZMod P) (x : Fin S.a) :
    Fin (S.b * S.field.deg) → ZMod P :=
  fun r => u (finProdFinEquiv (finProdFinEquiv (x, r.divNat), r.modNat))

theorem divNat_fpf {m n : ℕ} (j : Fin m) (k : Fin n) : (finProdFinEquiv (j, k)).divNat = j :=
  FqLA.divNat_finProdFinEquiv j k

theorem modNat_fpf {m n : ℕ} (j : Fin m) (k : Fin n) : (finProdFinEquiv (j, k)).modNat = k :=
  FqLA.modNat_finProdFinEquiv j k

theorem fpf_divNat_modNat {m n : ℕ} (r : Fin (m * n)) : finProdFinEquiv (r.divNat, r.modNat) = r :=
  finProdFinEquiv.apply_symm_apply r

theorem Coord_apply_col (u) (x : Fin S.a) (y : Fin S.b) :
    Coord P S u x y = cvec P S S.a (colS P S u y) x := by
  simp only [Coord, of_apply, cvec, colS, divNat_fpf, modNat_fpf]

theorem Coord_apply_row (u) (x : Fin S.a) (y : Fin S.b) :
    Coord P S u x y = cvec P S S.b (rowS P S u x) y := by
  simp only [Coord, of_apply, cvec, rowS, divNat_fpf, modNat_fpf]

/-- The matrix acting by `C` on the coordinates of every column. -/
def RcolM (C : Matrix (Fin (S.a * S.field.deg)) (Fin (S.a * S.field.deg)) (ZMod P)) :
    Matrix (Fin (S.a * S.b * S.field.deg)) (Fin (S.a * S.b * S.field.deg)) (ZMod P) :=
  Matrix.of fun r c => if r.divNat.modNat = c.divNat.modNat then
    C (finProdFinEquiv (r.divNat.divNat, r.modNat)) (finProdFinEquiv (c.divNat.divNat, c.modNat))
    else 0

/-- The matrix acting by `C` on the coordinates of every row. -/
def RrowM (C : Matrix (Fin (S.b * S.field.deg)) (Fin (S.b * S.field.deg)) (ZMod P)) :
    Matrix (Fin (S.a * S.b * S.field.deg)) (Fin (S.a * S.b * S.field.deg)) (ZMod P) :=
  Matrix.of fun r c => if r.divNat.divNat = c.divNat.divNat then
    C (finProdFinEquiv (r.divNat.modNat, r.modNat)) (finProdFinEquiv (c.divNat.modNat, c.modNat))
    else 0

/-- The decomposition of the coordinates of a summand. -/
def idx3 : (Fin S.a × Fin S.b) × Fin S.field.deg ≃ Fin (S.a * S.b * S.field.deg) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem idx3_apply (x : Fin S.a) (y : Fin S.b) (t : Fin S.field.deg) :
    idx3 S ((x, y), t) = finProdFinEquiv (finProdFinEquiv (x, y), t) := rfl

theorem sum_idx3 {M : Type*} [AddCommMonoid M] (f : Fin (S.a * S.b * S.field.deg) → M) :
    ∑ c, f c = ∑ x : Fin S.a, ∑ y : Fin S.b, ∑ t : Fin S.field.deg,
      f (finProdFinEquiv (finProdFinEquiv (x, y), t)) := by
  rw [← (idx3 S).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

theorem sum_fpf {M : Type*} [AddCommMonoid M] {m n : ℕ} (f : Fin (m * n) → M) :
    ∑ c, f c = ∑ x : Fin m, ∑ t : Fin n, f (finProdFinEquiv (x, t)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem colS_RcolM (C) (u : Fin (S.a * S.b * S.field.deg) → ZMod P) (y : Fin S.b) :
    colS P S (RcolM P S C *ᵥ u) y = C *ᵥ colS P S u y := by
  funext r
  simp only [colS, mulVec, dotProduct, RcolM, of_apply, divNat_fpf, modNat_fpf, fpf_divNat_modNat]
  rw [sum_idx3, sum_fpf (m := S.a) (n := S.field.deg)]
  simp only [divNat_fpf, modNat_fpf, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (Ne.symm hy')]
  · simp

theorem rowS_RrowM (C) (u : Fin (S.a * S.b * S.field.deg) → ZMod P) (x : Fin S.a) :
    rowS P S (RrowM P S C *ᵥ u) x = C *ᵥ rowS P S u x := by
  funext r
  simp only [rowS, mulVec, dotProduct, RrowM, of_apply, divNat_fpf, modNat_fpf, fpf_divNat_modNat]
  rw [sum_idx3, sum_fpf (m := S.b) (n := S.field.deg)]
  simp only [divNat_fpf, modNat_fpf, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right (Ne.symm hx')]
  · simp

theorem Coord_RcolM {C} {A : Matrix (Fin S.a) (Fin S.a) S.L}
    (hC : ∀ w, cvec P S S.a (C *ᵥ w) = A *ᵥ cvec P S S.a w) (u) :
    Coord P S (RcolM P S C *ᵥ u) = A * Coord P S u := by
  ext x y
  rw [Coord_apply_col, colS_RcolM, hC, Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Coord_apply_col]

theorem Coord_RrowM {C} {A : Matrix (Fin S.b) (Fin S.b) S.L}
    (hC : ∀ w, cvec P S S.b (C *ᵥ w) = A *ᵥ cvec P S S.b w) (u) :
    Coord P S (RrowM P S C *ᵥ u) = Coord P S u * Aᵀ := by
  ext x y
  rw [Coord_apply_row, rowS_RrowM, hC, Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Coord_apply_row, transpose_apply, mul_comm]

end

end GroupIso.W5Cl
