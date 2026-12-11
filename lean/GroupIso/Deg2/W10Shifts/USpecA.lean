import GroupIso.Deg2.W10Shifts.UAlg
import GroupIso.Deg2.W10Shifts.Den
import GroupIso.Deg2.W9Forms.SpecF

/-!
# The affine target of the `ℓ`-values: decoding the conditions on one summand

For the algorithm of `W10Shifts/UAlg.lean`:

* `dotP_padRow`, `decVec_mapDot`: rows of length `dim` and their products with vectors;
* `condF_zero_iff`, `condF_alt_iff`, `condF_omega_iff`: the kernel of `condF S code` on the
  coordinates `u` of one copy of a summand is `Coord u = 0`, `Coord u ∈ A` (characteristic `2`)
  or `Coord u ∈ Kω` (characteristic `2`, `J` invertible);
* `rowL_decode`: the `F_p`-matrix of a row over the summand field (`ℓ`, the corner).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms GroupIso.W6Cl Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### Rows of length `dim` -/

section Rows

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

theorem vel_padRow (n off m : ℕ) (row : FVec) {k : ℕ} (hk : k < n) :
    vel (padRow n off m row) k = if off ≤ k ∧ k < off + m then vel row (k - off) else 0 := by
  simp only [vel, padRow]
  rw [getD_map_range _ _ hk]
  by_cases h : off ≤ k ∧ k < off + m
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    rfl

theorem dotP_padRow {n off m : ℕ} (h : off + m ≤ n) (row v : FVec) :
    ((dotP p n (padRow n off m row) v : ℕ) : ZMod p) =
      ((dotP p m row (sliceL v off m) : ℕ) : ZMod p) := by
  rw [cast_dotP, cast_dotP]
  rw [Fin.sum_univ_eq_sum_range (fun l => (vel (padRow n off m row) l : ZMod p) * vel v l),
    Fin.sum_univ_eq_sum_range (fun l => (vel row l : ZMod p) * vel (sliceL v off m) l)]
  rw [← Finset.sum_subset (s₁ := Finset.Ico off (off + m)) (fun l hl => by
      simp only [Finset.mem_Ico] at hl; simp only [Finset.mem_range]; omega)
    (fun l hl hl' => by
      simp only [Finset.mem_range] at hl
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hl'
      rw [vel_padRow _ _ _ _ hl, ite_eq_right (by omega), Nat.cast_zero, zero_mul])]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [vel_padRow _ _ _ _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  congr 2
  simp only [vel]
  rw [sliceL_getD _ _ _ _ hk]

theorem decVec_mapDot (A : FMat) (n : ℕ) (v : FVec) :
    (V[A.length] (A.map fun row => [dotP p n row v])) = (M[A.length, n] A) *ᵥ (V[n] v) := by
  funext i
  simp only [decVec, mulVec, dotProduct, decMat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_dotP,
    ← List.getD_eq_getElem _ [] i.2]
  rfl

/-- A list matrix kills a vector exactly when every row does. -/
theorem mulVec_eq_zero_iff (A : FMat) (n : ℕ) (v : Fin n → ZMod p) :
    (M[A.length, n] A) *ᵥ v = 0 ↔ ∀ row ∈ A, ∑ k : Fin n, decFp p (row.getD k []) * v k = 0 := by
  have key : ∀ i : Fin A.length, ((M[A.length, n] A) *ᵥ v) i =
      ∑ k : Fin n, decFp p (A[i].getD k []) * v k := by
    intro i
    simp only [mulVec, dotProduct, decMat]
    rw [List.getD_eq_getElem _ _ i.2]
    rfl
  constructor
  · intro h row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    have := congrFun h ⟨i, hi⟩
    rw [key] at this
    exact this
  · intro h
    funext i
    rw [key]
    exact h _ (List.getElem_mem i.2)

end Rows

/-! ### The conditions on one copy -/

section Cond

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-- **The `L`-matrix of a condition**, entry by entry. -/
theorem decMat_condMatL (F : FieldPres) {a b : ℕ} (code : ℕ) (J : FMat) (x x' : Fin a)
    (y y' : Fin b) :
    decMat F.dec (a * b) (a * b) (condMatL a b code J) (finProdFinEquiv (x, y))
      (finProdFinEquiv (x', y')) =
      F.dec (condEnt b code J (x * b + y) (x' * b + y')) := by
  have hb : ∀ (x : Fin a) (y : Fin b), ((finProdFinEquiv (x, y) : Fin (a * b)) : ℕ) = x * b + y :=
    fun x y => by simp [finProdFinEquiv_apply_val]; ring
  simp only [decMat, condMatL]
  rw [getD_map_range _ _ (finProdFinEquiv (x, y)).2, getD_map_range _ _ (finProdFinEquiv (x', y')).2,
    hb, hb]

theorem div_fpf {a b : ℕ} (x : Fin a) (y : Fin b) : ((x : ℕ) * b + y) / b = x := by
  have := y.2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

theorem mod_fpf {a b : ℕ} (x : Fin a) (y : Fin b) : ((x : ℕ) * b + y) % b = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.2]

theorem dec_one (F : FieldPres) : F.dec [1] = 1 := by
  rw [FqLA.dec_cons, FqLA.dec_nil, mul_zero, add_zero, Nat.cast_one]

/-- The flattened coordinates of a vector over the summand field, read back as a matrix. -/
theorem flat_symm_fpf (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid)
    (u : Fin (S.a * S.b * S.field.deg) → ZMod S.field.p) (x : Fin S.a) (y : Fin S.b) :
    (FqLA.flat hV (S.a * S.b)).symm u (finProdFinEquiv (x, y)) = Coord S.field.p S u x y := by
  rw [FqLA.flat_symm_apply]
  simp only [Coord, of_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  simp only [ZMod.natCast_zmod_val]

/-- **The kernel of `condF`** as a condition on the matrix `Y = Coord u`: the product of the
`L`-matrix with `Y` vanishes entrywise. -/
theorem condF_mulVec_eq_zero_iff (S : SumPres) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid) (code : ℕ) (u : Fin (S.a * S.b * S.field.deg) → ZMod S.field.p) :
    (decMat (decFp S.field.p) (S.a * S.b * S.field.deg) (S.a * S.b * S.field.deg)
      (condF S code)) *ᵥ u = 0 ↔
      ∀ (x : Fin S.a) (y : Fin S.b), ∑ x' : Fin S.a, ∑ y' : Fin S.b,
        S.field.dec (condEnt S.b code S.form (x * S.b + y) (x' * S.b + y')) *
          Coord S.field.p S u x' y' = 0 := by
  unfold condF
  rw [FqLA.decMat_expandMat_mulVec hV, LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h x y
    have := congrFun h (finProdFinEquiv (x, y))
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [sum_fpf] at this
    simpa only [decMat_condMatL, flat_symm_fpf] using this
  · intro h
    funext r
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective r
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [sum_fpf]
    simpa only [decMat_condMatL, flat_symm_fpf] using h x y

end Cond

end

end GroupIso.W10Shifts
