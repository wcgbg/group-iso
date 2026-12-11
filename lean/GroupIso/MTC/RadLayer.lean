import GroupIso.MTC.Basic
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# The radical layers of the `*`-algebra `F`

`subsec:lifting`, `lem:obstruction-space-structure`: the data `(F, *, J^i, J^{i+1})` with `J = rad F` and `i ≥ 1` form a
`Layer` (`Lifting.lean`). This shows that `lem:obstruction-space-structure`, which is stated for
every `Layer` with these data, is not vacuous.

* `isUnit_one_add_mul_of_mem_jacobson`, `mem_jacobson_of_forall_isUnit`: `x ∈ rad R` if and only
  if `1 + y x` is a unit for every `y` (for any ring `R`).
* `star_mem_jacobson`: the Jacobson radical is stable under a ring anti-automorphism.
* `radF_*`: `J = rad F` is a `*`-stable two-sided ideal of `F` with `1 + J ⊆ F^×`.
* `exists_radLayer`: for `i ≥ 1` and `char K = 2`, a `Layer` with data
  `(estar, F, J^i, J^{i+1})` exists.
-/

namespace GroupIso.MTC

open Matrix

section Jacobson

variable {R : Type*} [Ring R]

/-- For `x ∈ rad R`, `1 + y x` is a unit. -/
theorem isUnit_one_add_mul_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) (y : R) :
    IsUnit (1 + y * x) := by
  have key : ∀ z ∈ Ring.jacobson R, ∀ y : R, ∃ w : R, w * (1 + y * z) = 1 := by
    intro z hz y
    rw [← Ideal.jacobson_bot] at hz
    obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.1 hz y
    refine ⟨w, ?_⟩
    rw [Submodule.mem_bot] at hw
    rw [mul_add, mul_one, ← mul_assoc, ← sub_eq_zero, ← hw]; abel
  obtain ⟨w, hw⟩ := key x hx y
  -- `w = 1 + (-(w y)) x` with `-(w y) x ∈ rad R`, so `w` has a left inverse too
  have hw' : w = 1 + (-(w * y)) * x := by
    calc w = w * (1 + y * x) - w * y * x := by noncomm_ring
      _ = 1 + (-(w * y)) * x := by rw [hw]; noncomm_ring
  obtain ⟨w', hw''⟩ := key ((-(w * y)) * x) (Ideal.mul_mem_left _ _ hx) 1
  rw [one_mul, ← hw'] at hw''
  have : w' = 1 + y * x := by
    calc w' = w' * (w * (1 + y * x)) := by rw [hw, mul_one]
      _ = 1 + y * x := by rw [← mul_assoc, hw'', one_mul]
  refine isUnit_iff_exists.2 ⟨w, ?_, hw⟩
  rw [← this, hw'']

/-- `x ∈ rad R` as soon as `1 + y x` is a unit for every `y`. -/
theorem mem_jacobson_of_forall_isUnit {x : R} (h : ∀ y : R, IsUnit (1 + y * x)) :
    x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot]
  refine Ideal.mem_jacobson_iff.2 fun y => ?_
  obtain ⟨u, hu⟩ := h y
  refine ⟨↑u⁻¹, ?_⟩
  rw [Submodule.mem_bot]
  have h1 : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
  rw [hu] at h1
  rw [← h1]; noncomm_ring

/-- Jacobson's lemma: if `1 + x y` is a unit, so is `1 + y x`. -/
theorem isUnit_one_add_mul_swap {x y : R} (h : IsUnit (1 + x * y)) : IsUnit (1 + y * x) := by
  obtain ⟨u, hu⟩ := h
  have h1 : (↑u⁻¹ : R) * u = 1 := Units.inv_mul u
  have h2 : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  rw [hu] at h1 h2
  refine isUnit_iff_exists.2 ⟨1 - y * ↑u⁻¹ * x, ?_, ?_⟩
  · calc (1 + y * x) * (1 - y * ↑u⁻¹ * x)
          = 1 + y * x - y * ((1 + x * y) * ↑u⁻¹) * x := by noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring
  · calc (1 - y * ↑u⁻¹ * x) * (1 + y * x)
          = 1 + y * x - y * (↑u⁻¹ * (1 + x * y)) * x := by noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring

/-- The Jacobson radical is stable under every additive anti-multiplicative involution. -/
theorem star_mem_jacobson (σ : R → R) (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hmul : ∀ a b, σ (a * b) = σ b * σ a) (hone : σ 1 = 1) (hinv : ∀ a, σ (σ a) = a)
    {x : R} (hx : x ∈ Ring.jacobson R) : σ x ∈ Ring.jacobson R := by
  refine mem_jacobson_of_forall_isUnit fun y => ?_
  have hu : IsUnit (1 + x * σ y) := isUnit_one_add_mul_swap (isUnit_one_add_mul_of_mem_jacobson hx _)
  obtain ⟨u, hu⟩ := hu
  refine isUnit_iff_exists.2 ⟨σ ↑u⁻¹, ?_, ?_⟩
  · have := congrArg σ (Units.inv_mul u)
    rw [hmul, hone, hu, hadd, hone, hmul, hinv] at this
    exact this
  · have := congrArg σ (Units.mul_inv u)
    rw [hmul, hone, hu, hadd, hone, hmul, hinv] at this
    exact this

end Jacobson

section RadF

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} {B : ι → Matrix (Fin n) (Fin n) K}

theorem mem_radF {z : E n K} : z ∈ radF B ↔ ∃ y ∈ Ring.jacobson (FAlg B), (y : E n K) = z := by
  simp [radF]

theorem radF_le_FAlg {z : E n K} (hz : z ∈ radF B) : z ∈ FAlg B := by
  obtain ⟨y, -, rfl⟩ := mem_radF.1 hz
  exact y.2

theorem radF_mul_left {a z : E n K} (ha : a ∈ FAlg B) (hz : z ∈ radF B) : a * z ∈ radF B := by
  obtain ⟨y, hy, rfl⟩ := mem_radF.1 hz
  exact mem_radF.2 ⟨⟨a, ha⟩ * y, Ideal.mul_mem_left _ _ hy, rfl⟩

theorem radF_mul_right {a z : E n K} (ha : a ∈ FAlg B) (hz : z ∈ radF B) : z * a ∈ radF B := by
  obtain ⟨y, hy, rfl⟩ := mem_radF.1 hz
  exact mem_radF.2 ⟨y * ⟨a, ha⟩, Ideal.mul_mem_right _ _ hy, rfl⟩

/-- `J^* = J`. -/
theorem estar_mem_radF {z : E n K} (hz : z ∈ radF B) : estar n K z ∈ radF B := by
  obtain ⟨y, hy, rfl⟩ := mem_radF.1 hz
  let σ : FAlg B → FAlg B := fun a => ⟨estar n K a, estar_mem_FAlg a.2⟩
  refine mem_radF.2 ⟨σ y, star_mem_jacobson σ (fun a b => Subtype.ext ((estar n K).map_add _ _))
    (fun a b => Subtype.ext ((estar n K).map_mul _ _)) (Subtype.ext (estar n K).map_one)
    (fun a => Subtype.ext ((estar n K).invol _)) hy, rfl⟩

/-- `1 + y` is a unit of `F` for `y ∈ J`. -/
theorem radF_unit {y : E n K} (hy : y ∈ radF B) :
    ∃ u : (E n K)ˣ, (u : E n K) = 1 + y ∧ ((u⁻¹ : (E n K)ˣ) : E n K) ∈ FAlg B := by
  obtain ⟨y', hy', rfl⟩ := mem_radF.1 hy
  obtain ⟨v, hv⟩ := isUnit_one_add_mul_of_mem_jacobson hy' 1
  refine ⟨Units.map (FAlg B).val.toMonoidHom v, ?_, ?_⟩
  · simp [hv]
  · rw [← map_inv]; exact (↑v⁻¹ : FAlg B).2

/-! ### Powers `J^i`, `i ≥ 1` -/

/-- A subspace of `E` contained in `F` and closed under multiplication by `F` on both sides. -/
structure IsFIdeal (B : ι → Matrix (Fin n) (Fin n) K) (X : Submodule K (E n K)) : Prop where
  le : ∀ z ∈ X, z ∈ FAlg B
  mul_left : ∀ a ∈ FAlg B, ∀ z ∈ X, a * z ∈ X
  mul_right : ∀ a ∈ FAlg B, ∀ z ∈ X, z * a ∈ X

theorem isFIdeal_radF : IsFIdeal B (radF B) :=
  ⟨fun _ => radF_le_FAlg, fun _ ha _ => radF_mul_left ha, fun _ ha _ => radF_mul_right ha⟩

theorem IsFIdeal.mul {X Y : Submodule K (E n K)} (hX : IsFIdeal B X) (hY : IsFIdeal B Y) :
    IsFIdeal B (X * Y) := by
  refine ⟨fun z hz => ?_, fun a ha z hz => ?_, fun a ha z hz => ?_⟩
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy => exact (FAlg B).mul_mem (hX.le x hx) (hY.le y hy)
    | add x _ y _ hx hy => exact (FAlg B).add_mem hx hy
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [← mul_assoc]; exact Submodule.mul_mem_mul (hX.mul_left a ha x hx) hy
    | add x _ y _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [mul_assoc]; exact Submodule.mul_mem_mul hx (hY.mul_right a ha y hy)
    | add x _ y _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy

theorem isFIdeal_radF_pow (i : ℕ) (hi : 1 ≤ i) : IsFIdeal B (radF B ^ i) := by
  induction i, hi using Nat.le_induction with
  | base => rw [pow_one]; exact isFIdeal_radF
  | succ k _ ih => rw [pow_succ]; exact ih.mul isFIdeal_radF

/-- `J^{k+1} ≤ J^k` for `k ≥ 1`. -/
theorem radF_pow_succ_le (k : ℕ) (hk : 1 ≤ k) : radF B ^ (k + 1) ≤ radF B ^ k := by
  rw [pow_succ]
  intro z hz
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy => exact (isFIdeal_radF_pow k hk).mul_right y (radF_le_FAlg hy) x hx
  | add x _ y _ hx hy => exact Submodule.add_mem _ hx hy

theorem radF_pow_le_pow (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : radF B ^ (k + j) ≤ radF B ^ k := by
  induction j with
  | zero => rfl
  | succ j ih => exact (radF_pow_succ_le (k + j) (by omega)).trans ih

theorem radF_pow_le_radF (k : ℕ) (hk : 1 ≤ k) : radF B ^ k ≤ radF B := by
  have := radF_pow_le_pow (B := B) 1 le_rfl (k - 1)
  rwa [pow_one, show 1 + (k - 1) = k by omega] at this

/-- `(J^k)^* = J^k`. -/
theorem estar_mem_radF_pow (k : ℕ) {z : E n K} (hz : z ∈ radF B ^ k) (hk : 1 ≤ k) :
    estar n K z ∈ radF B ^ k := by
  induction k, hk using Nat.le_induction generalizing z with
  | base => rw [pow_one] at hz ⊢; exact estar_mem_radF hz
  | succ k hk ih =>
    rw [pow_succ] at hz
    rw [pow_succ']
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [(estar n K).map_mul]
      exact Submodule.mul_mem_mul (estar_mem_radF hy) (ih hx)
    | add x _ y _ hx hy => rw [(estar n K).map_add]; exact Submodule.add_mem _ hx hy

end RadF

/-- **Non-vacuity of `lem:obstruction-space-structure`.** For `char K = 2` and `i ≥ 1`, the data
`(estar, F, J^i, J^{i+1})` of `subsec:lifting`, with `J = rad F`, form a `Layer`. -/
theorem exists_radLayer {K : Type*} [Field K] [CharP K 2] {m n : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) K) (i : ℕ) (hi : 1 ≤ i) :
    ∃ Λ : Layer K (E n K), Λ.σ = estar n K ∧ Λ.F = FAlg B ∧ Λ.I = radF B ^ i ∧
      Λ.I' = radF B ^ (i + 1) := by
  have hI := isFIdeal_radF_pow (B := B) i hi
  have hI' := isFIdeal_radF_pow (B := B) (i + 1) (by omega)
  refine ⟨{
    σ := estar n K
    F := FAlg B
    I := radF B ^ i
    I' := radF B ^ (i + 1)
    two := by
      have h : ((2 : ℕ) : E n K) = 0 := by
        rw [← map_natCast (algebraMap K (E n K)), CharP.cast_eq_zero, map_zero]
      exact_mod_cast h
    F_star := fun _ ha => estar_mem_FAlg ha
    I_le_F := hI.le
    I'_le_I := radF_pow_succ_le i hi
    I_star := fun _ hz => estar_mem_radF_pow i hz hi
    I'_star := fun _ hz => estar_mem_radF_pow (i + 1) hz (by omega)
    I_mul_left := hI.mul_left
    I_mul_right := hI.mul_right
    I'_mul_left := hI'.mul_left
    I'_mul_right := hI'.mul_right
    sq := fun y hy z hz => by
      have : y * z ∈ radF B ^ (i + i) := by rw [pow_add]; exact Submodule.mul_mem_mul hy hz
      have hle := radF_pow_le_pow (B := B) (i + 1) (by omega) (i - 1)
      rw [show i + 1 + (i - 1) = i + i by omega] at hle
      exact hle this
    unit := fun y hy => radF_unit (radF_pow_le_radF i hi hy) }, rfl, rfl, rfl, rfl⟩

end GroupIso.MTC
