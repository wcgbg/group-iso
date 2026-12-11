import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# An involution of a matrix algebra as a form

For `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`): on a simple factor `S = Mat(r, K)` mapped
to itself, the involution `*` (here `φ`: additive, anti-multiplicative, of order two) induces an
involution `σ` of the center `K`, and `Y^* = D⁻¹ Y^{σt} D` for a matrix `D` with `D^{σt} = D`.

* `IsInvol φ`; `sigma φ i0`: the ring automorphism `σ` of `K` with `φ(c · 1) = σ(c) · 1`
  (`phi_scalar`), of order two (`sigma_sigma`), with `φ(c Y) = σ(c) φ(Y)` (`phi_smul`).
* `conjT σ Y = Y^{σt}`; `IsSol φ σ D`: `D φ(Y) = Y^{σt} D` for all `Y`.
* `candD φ i0 a = Σ_k E_{ka} φ(E_{k i0})`: an explicit solution for each `a` (`candD_sol`; `lem:semisimple-quotient` builds the inverse matrix `P` from the matrix units `φ((E_{ij})^{σt})` in the same
  way), nonzero for some `a` (`exists_candD_ne`).
* `isUnit_of_sol`: a nonzero solution is invertible.
* `conjT_eq_smul`: for an invertible solution `D`, `D^{σt} = ε D` (`lem:semisimple-quotient`).
* `symm_of_sol`: in characteristic two, `S = D + D^{σt}` is a `σt`-symmetric solution when it is
  nonzero, and otherwise `D` itself is `σt`-symmetric (`λ = 1 + ε` in `lem:semisimple-quotient`).
* `phi_mul_iff`: for an invertible solution, `φ(Y) Y = H ↔ Y^{σt} D Y = D H` (`lem:semisimple-quotient`).

All proved.
-/

namespace GroupIso.W8MTC

open Matrix

/-- `Y^{σt}`. -/
def conjT {R : Type*} [CommRing R] {n : Type*} (σ : R →+* R) (Y : Matrix n n R) : Matrix n n R := (Y.map σ)ᵀ

section ConjT

variable {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n] (σ : K →+* K)

omit [Fintype n] [DecidableEq n] in
theorem conjT_apply (Y : Matrix n n K) (a b : n) : conjT σ Y a b = σ (Y b a) := rfl

omit [DecidableEq n] in
theorem conjT_mul (Y Z : Matrix n n K) : conjT σ (Y * Z) = conjT σ Z * conjT σ Y := by
  rw [conjT, conjT, conjT, Matrix.map_mul, transpose_mul]

omit [Fintype n] [DecidableEq n] in
theorem conjT_add (Y Z : Matrix n n K) : conjT σ (Y + Z) = conjT σ Y + conjT σ Z := by
  ext a b; simp [conjT_apply]

omit [Fintype n] [DecidableEq n] in
theorem conjT_smul (c : K) (Y : Matrix n n K) : conjT σ (c • Y) = σ c • conjT σ Y := by
  ext a b; simp [conjT_apply]

omit [Fintype n] in
theorem conjT_one : conjT σ (1 : Matrix n n K) = 1 := by
  ext a b; by_cases h : a = b
  · subst h; simp [conjT_apply]
  · rw [conjT_apply, one_apply_ne (Ne.symm h), one_apply_ne h, map_zero]

omit [Fintype n] [DecidableEq n] in
theorem conjT_conjT (hσ : ∀ a, σ (σ a) = a) (Y : Matrix n n K) : conjT σ (conjT σ Y) = Y := by
  ext a b; simp [conjT_apply, hσ]

end ConjT

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- An involution of `Mat(n, K)`: additive, anti-multiplicative, of order two, `φ(1) = 1`. -/
structure IsInvol {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (φ : Matrix n n R →+ Matrix n n R) : Prop where
  one : φ 1 = 1
  mul : ∀ y z, φ (y * z) = φ z * φ y
  invol : ∀ y, φ (φ y) = y


variable {φ : Matrix n n K →+ Matrix n n K} (hφ : IsInvol φ)
include hφ

theorem IsInvol.surj : Function.Surjective φ := fun y => ⟨φ y, hφ.invol y⟩

theorem IsInvol.inj : Function.Injective φ := fun a b h => by
  rw [← hφ.invol a, h, hφ.invol]

theorem IsInvol.scalar_mem (c : K) : ∃ d, φ (scalar n c) = scalar n d := by
  have hc : Pairwise fun i j => Commute (single i j (1 : K)) (φ (scalar n c)) := by
    intro i j _
    obtain ⟨y, hy⟩ := hφ.surj (single i j 1)
    rw [← hy]
    change φ y * φ (scalar n c) = φ (scalar n c) * φ y
    rw [← hφ.mul, ← hφ.mul, (scalar_commute c (fun r' => mul_comm c r') y).eq]
  obtain ⟨d, hd⟩ := mem_range_scalar_of_commute_single hc
  exact ⟨d, hd.symm⟩

variable (φ) in
/-- The scalar `σ(c)`: the entry `(i0, i0)` of `φ(c · 1)`. -/
def sigF (i0 : n) (c : K) : K := φ (scalar n c) i0 i0

variable (i0 : n)

theorem phi_scalar (c : K) : φ (scalar n c) = scalar n (sigF φ i0 c) := by
  obtain ⟨d, hd⟩ := hφ.scalar_mem c
  rw [sigF, hd]
  simp

/-- **The involution `σ` of the center** (`lem:semisimple-quotient`). -/
def sigma : K →+* K where
  toFun := sigF φ i0
  map_one' := by
    show φ (scalar n 1) i0 i0 = 1
    rw [map_one, hφ.one, one_apply_eq]
  map_mul' c d := by
    show φ (scalar n (c * d)) i0 i0 = φ (scalar n c) i0 i0 * φ (scalar n d) i0 i0
    rw [map_mul (scalar n) c d, hφ.mul, phi_scalar hφ i0, phi_scalar hφ i0, ← map_mul]
    simp [mul_comm]
  map_zero' := by
    show φ (scalar n 0) i0 i0 = 0
    simp
  map_add' c d := by
    show φ (scalar n (c + d)) i0 i0 = φ (scalar n c) i0 i0 + φ (scalar n d) i0 i0
    rw [map_add, map_add]
    rfl

theorem phi_scalar' (c : K) : φ (scalar n c) = scalar n (sigma hφ i0 c) := phi_scalar hφ i0 c

theorem sigma_sigma (c : K) : sigma hφ i0 (sigma hφ i0 c) = c := by
  have h := hφ.invol (scalar n c)
  rw [phi_scalar' hφ i0, phi_scalar' hφ i0] at h
  have := congrArg (fun M : Matrix n n K => M i0 i0) h
  simpa using this

theorem phi_smul (c : K) (Y : Matrix n n K) : φ (c • Y) = sigma hφ i0 c • φ Y := by
  have h1 : c • Y = scalar n c * Y := by rw [smul_eq_diagonal_mul, scalar_apply]
  have h2 : ∀ (d : K) (M : Matrix n n K), M * scalar n d = d • M := fun d M => by
    ext a b; simp [scalar_apply, mul_comm]
  rw [h1, hφ.mul, phi_scalar' hφ i0, h2]

omit hφ in
variable (φ) in
/-- `D φ(Y) = Y^{σt} D` for all `Y`. -/
def IsSol (σ : K →+* K) (D : Matrix n n K) : Prop := ∀ Y, D * φ Y = conjT σ Y * D

omit hφ in
theorem conjT_eq_sum (σ : K →+* K) (Y : Matrix n n K) :
    conjT σ Y = ∑ i : n, ∑ j : n, σ (Y i j) • single j i (1 : K) := by
  ext a b
  simp [conjT_apply, Matrix.sum_apply, single_apply, ite_and]

/-- **The solution condition on matrix units suffices.** -/
theorem isSol_of_single {D : Matrix n n K}
    (h : ∀ i j, D * φ (single i j 1) = single j i 1 * D) : IsSol φ (sigma hφ i0) D := by
  intro Y
  conv_lhs => rw [matrix_eq_sum_single Y]
  rw [conjT_eq_sum, map_sum, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (Y i j) = Y i j • single i j (1 : K) by simp, phi_smul hφ i0,
    Matrix.mul_smul, h, Matrix.smul_mul]

omit hφ [DecidableEq n] in
theorem IsSol.smul {σ : K →+* K} {D : Matrix n n K} (hD : IsSol φ σ D) (c : K) :
    IsSol φ σ (c • D) := fun Y => by
  rw [Matrix.smul_mul, hD, Matrix.mul_smul]

omit hφ [DecidableEq n] in
theorem IsSol.add {σ : K →+* K} {D D' : Matrix n n K} (hD : IsSol φ σ D) (hD' : IsSol φ σ D') :
    IsSol φ σ (D + D') := fun Y => by
  rw [Matrix.add_mul, hD, hD', Matrix.mul_add]

variable (φ) in
/-- The candidate `D_a = Σ_k E_{ka} φ(E_{k i0})`. -/
def candD (a : n) : Matrix n n K := ∑ k : n, single k a 1 * φ (single k i0 1)

omit hφ in
theorem candD_apply (a u v : n) : candD φ i0 a u v = φ (single u i0 1) a v := by
  rw [candD, Matrix.sum_apply, Finset.sum_eq_single u]
  · rw [single_mul_apply_same, one_mul]
  · intro k _ hk
    rw [single_mul_apply_of_ne (h := Ne.symm hk)]
  · simp

/-- **The candidates are solutions** (`lem:semisimple-quotient`). -/
theorem candD_sol (a : n) : IsSol φ (sigma hφ i0) (candD φ i0 a) := by
  refine isSol_of_single hφ i0 fun i j => ?_
  rw [candD, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc, ← hφ.mul, single_mul_single_same, one_mul, ← Matrix.mul_assoc,
      single_mul_single_same, one_mul]
  · intro k _ hk
    rw [← Matrix.mul_assoc, single_mul_single_of_ne (h := Ne.symm hk), Matrix.zero_mul]
  · simp
  · intro k _ hk
    rw [Matrix.mul_assoc, ← hφ.mul, single_mul_single_of_ne (h := Ne.symm hk), map_zero,
      Matrix.mul_zero]
  · simp

/-- **Some candidate is nonzero.** -/
theorem exists_candD_ne : ∃ a, candD φ i0 a ≠ 0 := by
  have h0 : φ (single i0 i0 (1 : K)) ≠ 0 := fun h => by
    have := hφ.invol (single i0 i0 (1 : K))
    rw [h, map_zero] at this
    have := congrFun (congrFun this i0) i0
    simp at this
  obtain ⟨a, v, hav⟩ : ∃ a v, φ (single i0 i0 (1 : K)) a v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Matrix.ext hc)
  refine ⟨a, fun h => hav ?_⟩
  have := congrFun (congrFun h i0) v
  rwa [candD_apply] at this

/-- **A nonzero solution is invertible.** -/
theorem isUnit_of_sol {D : Matrix n n K} (hD : IsSol φ (sigma hφ i0) D) (hne : D ≠ 0) :
    IsUnit D := by
  rw [← mulVec_surjective_iff_isUnit]
  obtain ⟨v, hv⟩ : ∃ v, D *ᵥ v ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Matrix.ext fun a b => ?_)
    have := congrFun (hc (Pi.single b 1)) a
    rwa [mulVec_single_one, col_apply] at this
  obtain ⟨i, hi⟩ : ∃ i, (D *ᵥ v) i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  intro w
  let Y' : Matrix n n K := of fun k l => if l = i then w k / (D *ᵥ v) i else 0
  have hY' : Y' *ᵥ (D *ᵥ v) = w := by
    funext k
    rw [mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [Y', hi]
    · intro l _ hl; simp [Y', hl]
    · simp
  refine ⟨φ (conjT (sigma hφ i0) Y') *ᵥ v, ?_⟩
  rw [mulVec_mulVec, hD, conjT_conjT _ (sigma_sigma hφ i0), ← mulVec_mulVec, hY']

/-- **`D^{σt} = ε D`** for an invertible solution (`lem:semisimple-quotient`). -/
theorem conjT_eq_smul {D : Matrix n n K} (hD : IsSol φ (sigma hφ i0) D) (hu : IsUnit D) :
    ∃ ε : K, conjT (sigma hφ i0) D = ε • D := by
  set σ := sigma hφ i0
  have hσ := sigma_sigma hφ i0
  have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).1 hu
  -- `(φ Z)^{σt} = D Z D⁻¹`
  have h1 : ∀ Z, conjT σ (φ Z) * D = D * Z := fun Z => by
    rw [← hD, hφ.invol]
  have h2 : ∀ Z, conjT σ (φ Z) * conjT σ D = conjT σ D * Z := fun Z => by
    have := congrArg (conjT σ) (hD Z)
    rwa [conjT_mul, conjT_mul, conjT_conjT _ hσ] at this
  have hc : Pairwise fun i j => Commute (single i j (1 : K)) (D⁻¹ * conjT σ D) := by
    intro i j _
    set Z := single i j (1 : K)
    have e1 : conjT σ (φ Z) = D * Z * D⁻¹ := by
      rw [← h1, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    have := h2 Z
    rw [e1] at this
    change Z * (D⁻¹ * conjT σ D) = D⁻¹ * conjT σ D * Z
    calc Z * (D⁻¹ * conjT σ D) = D⁻¹ * (D * Z * D⁻¹ * conjT σ D) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D⁻¹ D, nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = D⁻¹ * conjT σ D * Z := by rw [this, Matrix.mul_assoc]
  obtain ⟨ε, hε⟩ := mem_range_scalar_of_commute_single hc
  refine ⟨ε, ?_⟩
  have : conjT σ D = D * scalar n ε := by
    rw [hε, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [this]
  ext a b; simp [scalar_apply, mul_comm]

/-- **A `σt`-symmetric solution** (`lem:semisimple-quotient`, with `λ = 1 + ε`, in characteristic two):
for a nonzero solution `D`, either `D + D^{σt}` is a nonzero solution, which is `σt`-symmetric,
or `D` is `σt`-symmetric. -/
theorem symm_of_sol (h2 : (2 : K) = 0) {D : Matrix n n K} (hD : IsSol φ (sigma hφ i0) D) (hne : D ≠ 0) :
    IsSol φ (sigma hφ i0) (D + conjT (sigma hφ i0) D) ∧
      conjT (sigma hφ i0) (D + conjT (sigma hφ i0) D) = D + conjT (sigma hφ i0) D ∧
      (D + conjT (sigma hφ i0) D = 0 → conjT (sigma hφ i0) D = D) := by
  obtain ⟨ε, hε⟩ := conjT_eq_smul hφ i0 hD (isUnit_of_sol hφ i0 hD hne)
  refine ⟨hD.add (hε ▸ hD.smul ε), ?_, fun h => ?_⟩
  · rw [conjT_add, conjT_conjT _ (sigma_sigma hφ i0), add_comm]
  · rw [← neg_eq_of_add_eq_zero_right h]
    have hneg : ∀ c : K, -c = c := fun c => by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
    ext a b
    simp [hneg]

/-- **The equation `φ(Y) Y = H` as a form equation** (`lem:semisimple-quotient`). -/
theorem phi_mul_iff {D : Matrix n n K} (hD : IsSol φ (sigma hφ i0) D) (hu : IsUnit D)
    (Y H : Matrix n n K) :
    φ Y * Y = H ↔ conjT (sigma hφ i0) Y * D * Y = D * H := by
  have hdet : IsUnit D.det := (isUnit_iff_isUnit_det D).1 hu
  rw [← hD, Matrix.mul_assoc]
  constructor
  · rintro rfl; rfl
  · intro h
    have := congrArg (D⁻¹ * ·) h
    simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] at this
    exact this

/-- **`D H` is `σt`-symmetric** when `D` is a `σt`-symmetric solution and `φ(H) = H`. -/
theorem conjT_mul_symm {D : Matrix n n K} (hD : IsSol φ (sigma hφ i0) D)
    (hDs : conjT (sigma hφ i0) D = D) {H : Matrix n n K} (hH : φ H = H) :
    conjT (sigma hφ i0) (D * H) = D * H := by
  rw [conjT_mul, hDs, ← hD, hH]

end GroupIso.W8MTC
