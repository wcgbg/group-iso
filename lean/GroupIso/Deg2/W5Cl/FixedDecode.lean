import GroupIso.Deg2.W5Cl.FixedIdx
import GroupIso.Deg2.W5Cl.Coord
import GroupIso.Algo.FpLinAlg.Spec

/-!
# The fixed-shift branch: decoding the linear systems

The lists of `W5Cl/FixedAlg.lean` decoded against Mathlib matrices over `F_p`:

* `reshapeM v`: a vector of length `w²` as a `w × w` matrix (`reshapeL`);
* `ggM G`: the matrix of `F ↦ G F Gᵀ` on these coordinates (`reshapeM_ggM`);
* `sysInv_ker`: the kernel of `sysInv` consists of the forms preserved by the listed matrices;
* `sysHom_ker`: the kernel of `sysHom` consists of the coefficient matrices `Φ` with
  `Φ R_k = ggM G_k Φ`, the equivariant maps;
* `applyHom_decode`: `applyHom` is `Φ v`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp p) n m A
local notation "V[" n "] " v => decVec (decFp p) n v

/-- A vector of length `w²` as a `w × w` matrix (entry `(r, c)` at `r w + c`). -/
def reshapeM {w : ℕ} (v : Fin (w * w) → ZMod p) : Matrix (Fin w) (Fin w) (ZMod p) :=
  Matrix.of fun r c => v (finProdFinEquiv (r, c))

/-- The matrix of `F ↦ G F Gᵀ` on the coordinates `r w + c`. -/
def ggM {w : ℕ} (G : Matrix (Fin w) (Fin w) (ZMod p)) : Matrix (Fin (w * w)) (Fin (w * w)) (ZMod p) :=
  Matrix.of fun u u' => G u.divNat u'.divNat * G u.modNat u'.modNat

theorem reshapeM_ggM {w : ℕ} (G : Matrix (Fin w) (Fin w) (ZMod p)) (v : Fin (w * w) → ZMod p) :
    reshapeM (ggM G *ᵥ v) = G * reshapeM v * Gᵀ := by
  ext r c
  simp only [reshapeM, ggM, of_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    divNat_fpf, modNat_fpf, Finset.sum_mul]
  rw [sum_fpf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun r' _ => ?_
  simp only [divNat_fpf, modNat_fpf]
  ring

omit [Fact p.Prime] in
theorem reshapeM_injective {w : ℕ} : Function.Injective (reshapeM (p := p) (w := w)) := by
  intro v v' h
  funext u
  rw [← fpf_divNat_modNat u]
  exact congrFun (congrFun h u.divNat) u.modNat

theorem reshapeM_add {w : ℕ} (v v' : Fin (w * w) → ZMod p) :
    reshapeM (v + v') = reshapeM v + reshapeM v' := by
  ext r c; simp [reshapeM]

theorem reshapeM_smul {w : ℕ} (a : ZMod p) (v : Fin (w * w) → ZMod p) :
    reshapeM (a • v) = a • reshapeM v := by
  ext r c; simp [reshapeM]

/-- `reshapeM` as a linear equivalence. -/
def reshapeE (w : ℕ) : (Fin (w * w) → ZMod p) ≃ₗ[ZMod p] Matrix (Fin w) (Fin w) (ZMod p) :=
  LinearEquiv.ofBijective
    { toFun := reshapeM, map_add' := reshapeM_add, map_smul' := reshapeM_smul }
    ⟨reshapeM_injective, fun F => ⟨fun u => F u.divNat u.modNat, by
      ext r c; simp [reshapeM, divNat_fpf, modNat_fpf]⟩⟩

@[simp] theorem reshapeE_apply (w : ℕ) (v : Fin (w * w) → ZMod p) : reshapeE w v = reshapeM v :=
  rfl

theorem cast_sub_md (a : ℕ) : ((p - md p a : ℕ) : ZMod p) = -(a : ZMod p) := by
  rw [Nat.cast_sub (md_le p a), ZMod.natCast_self, cast_md, zero_sub]

theorem cast_pred : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have := cast_sub_md (p := p) 1
  rwa [Nat.cast_one, show md p 1 = 1 % p by rw [md_eq], Nat.mod_eq_of_lt
    (Fact.out : p.Prime).one_lt] at this

theorem beq_cast {a b : ℕ} {x : ZMod p} :
    ((if (a == b) = true then x else 0) : ZMod p) = if a = b then x else 0 := by
  simp only [beq_iff_eq]

theorem sysInv_entry (w : ℕ) (gams : List FMat) (row : Fin (gams.length * (w * w)))
    (u' : Fin (w * w)) :
    (M[gams.length * (w * w), w * w] (sysInv p w gams)) row u' =
      (ggM (M[w, w] (gams.getD row.divNat [])) - 1) row.modNat u' := by
  simp only [decMat, sysInv, sysInvEnt, ggM, Matrix.sub_apply, of_apply, Matrix.one_apply]
  rw [getD_map_range _ _ row.2, getD_map_range _ _ u'.2, decFp_singleton, cast_md, Nat.cast_add,
    Nat.cast_mul]
  rw [apply_ite (fun n : ℕ => (n : ZMod p)), cast_pred, Nat.cast_zero]
  by_cases h : row.modNat = u'
  · rw [ite_eq_left h, ite_eq_left, sub_eq_add_neg]
    · rfl
    · simp [← h, Fin.modNat]
  · rw [ite_eq_right h, ite_eq_right, add_zero, sub_zero]
    · rfl
    · intro h'
      apply h
      ext
      simpa [Fin.modNat] using h'

/-- **The forms preserved by the listed matrices** (`sysInv`). -/
theorem sysInv_ker (w : ℕ) (gams : List FMat) (v : Fin (w * w) → ZMod p) :
    (M[gams.length * (w * w), w * w] (sysInv p w gams)) *ᵥ v = 0 ↔
      ∀ k < gams.length, (M[w, w] (gams.getD k [])) * reshapeM v *
        (M[w, w] (gams.getD k []))ᵀ = reshapeM v := by
  have hrow : ∀ (k : Fin gams.length) (u : Fin (w * w)),
      ((M[gams.length * (w * w), w * w] (sysInv p w gams)) *ᵥ v) (finProdFinEquiv (k, u)) =
        (ggM (M[w, w] (gams.getD k [])) *ᵥ v - v) u := by
    intro k u
    simp only [mulVec, dotProduct, sysInv_entry, divNat_fpf, modNat_fpf, Pi.sub_apply,
      Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  constructor
  · intro h k hk
    rw [← reshapeM_ggM]
    congr 1
    funext u
    have := hrow ⟨k, hk⟩ u
    rw [h, Pi.zero_apply, Pi.sub_apply, eq_comm, sub_eq_zero] at this
    exact this
  · intro h
    funext row
    rw [← fpf_divNat_modNat row, hrow]
    have := h row.divNat row.divNat.2
    rw [← reshapeM_ggM] at this
    have := reshapeM_injective this
    rw [Pi.sub_apply, this, sub_self, Pi.zero_apply]

/-- The coefficients `φ` of a map `F_p^m → F_p^{w²}` as a `w² × m` matrix. -/
def phiM {w m : ℕ} (φ : Fin (w * w * m) → ZMod p) : Matrix (Fin (w * w)) (Fin m) (ZMod p) :=
  Matrix.of fun u mm => φ (finProdFinEquiv (u, mm))

theorem sysHom_entry (w m : ℕ) (gams racts : List FMat)
    (row : Fin (gams.length * (w * w) * m)) (col : Fin (w * w * m)) :
    (M[gams.length * (w * w) * m, w * w * m] (sysHom p w m gams racts)) row col =
      (if row.divNat.modNat = col.divNat then
        (M[m, m] (racts.getD row.divNat.divNat [])) col.modNat row.modNat else 0) -
      (if col.modNat = row.modNat then
        ggM (M[w, w] (gams.getD row.divNat.divNat [])) row.divNat.modNat col.divNat else 0) := by
  simp only [decMat, sysHom, sysHomEnt, sysHomA, sysHomB, ggM, of_apply]
  rw [getD_map_range _ _ row.2, getD_map_range _ _ col.2, decFp_singleton, cast_md, Nat.cast_add,
    sub_eq_add_neg]
  congr 1
  · rw [apply_ite (fun n : ℕ => (n : ZMod p)), Nat.cast_zero]
    by_cases h : row.divNat.modNat = col.divNat
    · rw [ite_eq_left h, ite_eq_left]
      · rfl
      · simpa [Fin.modNat, Fin.divNat] using congrArg Fin.val h
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      exact h (Fin.ext (by simpa [Fin.modNat, Fin.divNat] using h'))
  · rw [apply_ite (fun n : ℕ => (n : ZMod p)), Nat.cast_zero, cast_sub_md, Nat.cast_mul]
    by_cases h : col.modNat = row.modNat
    · rw [ite_eq_left h, ite_eq_left]
      · rfl
      · simpa [Fin.modNat] using congrArg Fin.val h
    · rw [ite_eq_right h, ite_eq_right, neg_zero]
      intro h'
      exact h (Fin.ext (by simpa [Fin.modNat] using h'))

/-- **The equivariant maps** (`sysHom`). -/
theorem sysHom_ker (w m : ℕ) (gams racts : List FMat) (φ : Fin (w * w * m) → ZMod p) :
    (M[gams.length * (w * w) * m, w * w * m] (sysHom p w m gams racts)) *ᵥ φ = 0 ↔
      ∀ k < gams.length, phiM φ * (M[m, m] (racts.getD k [])) =
        ggM (M[w, w] (gams.getD k [])) * phiM φ := by
  have hrow : ∀ (k : Fin gams.length) (u : Fin (w * w)) (m' : Fin m),
      ((M[gams.length * (w * w) * m, w * w * m] (sysHom p w m gams racts)) *ᵥ φ)
          (finProdFinEquiv (finProdFinEquiv (k, u), m')) =
        (phiM φ * (M[m, m] (racts.getD k [])) - ggM (M[w, w] (gams.getD k [])) * phiM φ) u m' := by
    intro k u m'
    simp only [mulVec, dotProduct, sysHom_entry, divNat_fpf, modNat_fpf, sub_mul,
      Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, phiM, of_apply, ite_mul, zero_mul]
    rw [sum_fpf (m := w * w) (n := m), sum_fpf (m := w * w) (n := m)]
    simp only [divNat_fpf, modNat_fpf]
    congr 1
    · rw [Finset.sum_eq_single u]
      · simp [mul_comm]
      · intro u' _ hu'; simp [Ne.symm hu']
      · simp
    · refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_eq_single m']
      · simp
      · intro mm _ hmm; simp [hmm]
      · simp
  constructor
  · intro h k hk
    ext u m'
    have := hrow ⟨k, hk⟩ u m'
    rw [h, Pi.zero_apply, Matrix.sub_apply, eq_comm, sub_eq_zero] at this
    exact this
  · intro h
    funext row
    rw [← fpf_divNat_modNat row, ← fpf_divNat_modNat row.divNat, hrow, h _ row.divNat.divNat.2,
      Matrix.sub_apply, sub_self, Pi.zero_apply]

theorem applyFold_cast (m : ℕ) (φ v : FVec) (u n : ℕ) :
    (((List.range n).foldl (applyStep p m φ v u) 0 : ℕ) : ZMod p) =
      ∑ mm ∈ Finset.range n, (vel φ (u * m + mm) : ZMod p) * (vel v mm : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, applyStep, cast_md,
      Nat.cast_add, ih, Finset.sum_range_succ, Nat.cast_mul]

/-- **`applyHom` is `Φ v`.** -/
theorem applyHom_decode (w m : ℕ) (φ v : FVec) :
    (V[w * w] (applyHom p w m φ v)) = phiM (V[w * w * m] φ) *ᵥ V[m] v := by
  funext u
  simp only [decVec, applyHom, mulVec, dotProduct, phiM, of_apply]
  rw [getD_map_range _ _ u.2, decFp_singleton, applyEnt, applyFold_cast, Finset.sum_range]
  refine Finset.sum_congr rfl fun mm _ => ?_
  congr 1
  show (vel φ (u * m + mm) : ZMod p) = decFp p (φ.getD (mm + m * u) [])
  rw [decFp_eq_vel]
  congr 2
  ring

/-- **`reshapeL` is `reshapeM`.** -/
theorem reshapeL_decode (w : ℕ) (y : FVec) : (M[w, w] (reshapeL p w y)) = reshapeM (V[w * w] y) := by
  ext r c
  simp only [decMat, reshapeL, reshapeM, decVec, of_apply]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton, cast_md]
  show (vel y (r * w + c) : ZMod p) = decFp p (y.getD (c + w * r) [])
  rw [decFp_eq_vel]
  congr 2
  ring

end

end GroupIso.W5Cl
