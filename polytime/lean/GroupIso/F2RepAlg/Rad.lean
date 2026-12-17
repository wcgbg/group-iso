import GroupIso.MTC.RadLayer
import GroupIso.MTC.Alg.W6.Nil
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The radical layers of an arbitrary `*`-stable subalgebra of `E = M(n) × M(n)`

`linear:represented-algebra-outputs` ("The represented-algebra outputs"): the lifting construction of the proof of
`thm:matrix-tuple-now` uses "only the represented algebra, its involution, its radical filtration,
and this faithful dimension bound". This file states the facts about the radical filtration that
the construction uses for an arbitrary unital subalgebra `F ≤ E = M(n, K) × M(n, K)` that is stable
under the exchange-transpose involution `estar` (`StarStable F`), instead of the algebra `FAlg B`
of eq. (4.2). The statements and proofs are those of `MTC/RadLayer.lean`, `MTC/Alg/W6/Nil.lean`
and `mem_radF_iff`, with `FAlg B` replaced by `F`; `radF B = radS (FAlg B)` holds by definition.

* `radS F`: `J = rad F`, the Jacobson radical of `F` as a subspace of `E`.
* `radS_*`: `J` is a `*`-stable two-sided ideal of `F` with `1 + J ⊆ F^×`; its powers.
* `radS_pow_eq_bot`: `J^{2n² + 1} = 0`.
* `mem_radS_iff`: `rad F` is the set of `z ∈ F` with `z y` nilpotent for every `y ∈ F`.
* `inv_mem_S`: the inverse of a unit of `E` lying in `F` lies in `F`.
* `unitaryS F`: the unitary group `U(F) = {u ∈ F^× : u^* u = 1}`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC Matrix

section Defs

variable {K : Type*} [CommRing K] {n : ℕ}

/-- `F` is stable under the exchange-transpose involution `(U, V)^* = (Vᵗ, Uᵗ)`. -/
def StarStable (F : Subalgebra K (E n K)) : Prop := ∀ a ∈ F, estar n K a ∈ F

/-- The radical `J = rad F` of a subalgebra `F ≤ E`, as a subspace of `E`. -/
def radS (F : Subalgebra K (E n K)) : Submodule K (E n K) :=
  ((Ring.jacobson F).restrictScalars K).map F.val.toLinearMap

end Defs

section RadS

variable {K : Type*} [CommRing K] {n : ℕ} {F : Subalgebra K (E n K)}

theorem mem_radS {z : E n K} : z ∈ radS F ↔ ∃ y ∈ Ring.jacobson F, (y : E n K) = z := by
  simp [radS]

theorem radS_le {z : E n K} (hz : z ∈ radS F) : z ∈ F := by
  obtain ⟨y, -, rfl⟩ := mem_radS.1 hz
  exact y.2

theorem radS_mul_left {a z : E n K} (ha : a ∈ F) (hz : z ∈ radS F) : a * z ∈ radS F := by
  obtain ⟨y, hy, rfl⟩ := mem_radS.1 hz
  exact mem_radS.2 ⟨⟨a, ha⟩ * y, Ideal.mul_mem_left _ _ hy, rfl⟩

theorem radS_mul_right {a z : E n K} (ha : a ∈ F) (hz : z ∈ radS F) : z * a ∈ radS F := by
  obtain ⟨y, hy, rfl⟩ := mem_radS.1 hz
  exact mem_radS.2 ⟨y * ⟨a, ha⟩, Ideal.mul_mem_right _ _ hy, rfl⟩

/-- `J^* = J`. -/
theorem estar_mem_radS (hS : StarStable F) {z : E n K} (hz : z ∈ radS F) :
    estar n K z ∈ radS F := by
  obtain ⟨y, hy, rfl⟩ := mem_radS.1 hz
  let σ : F → F := fun a => ⟨estar n K a, hS _ a.2⟩
  refine mem_radS.2 ⟨σ y, star_mem_jacobson σ (fun a b => Subtype.ext ((estar n K).map_add _ _))
    (fun a b => Subtype.ext ((estar n K).map_mul _ _)) (Subtype.ext (estar n K).map_one)
    (fun a => Subtype.ext ((estar n K).invol _)) hy, rfl⟩

/-- `1 + y` is a unit of `F` for `y ∈ J`. -/
theorem radS_unit {y : E n K} (hy : y ∈ radS F) :
    ∃ u : (E n K)ˣ, (u : E n K) = 1 + y ∧ ((u⁻¹ : (E n K)ˣ) : E n K) ∈ F := by
  obtain ⟨y', hy', rfl⟩ := mem_radS.1 hy
  obtain ⟨v, hv⟩ := isUnit_one_add_mul_of_mem_jacobson hy' 1
  refine ⟨Units.map F.val.toMonoidHom v, ?_, ?_⟩
  · simp [hv]
  · rw [← map_inv]; exact (↑v⁻¹ : F).2

/-- A subspace of `E` contained in `F` and closed under multiplication by `F` on both sides. -/
structure IsSIdeal (F : Subalgebra K (E n K)) (X : Submodule K (E n K)) : Prop where
  le : ∀ z ∈ X, z ∈ F
  mul_left : ∀ a ∈ F, ∀ z ∈ X, a * z ∈ X
  mul_right : ∀ a ∈ F, ∀ z ∈ X, z * a ∈ X

theorem isSIdeal_radS : IsSIdeal F (radS F) :=
  ⟨fun _ => radS_le, fun _ ha _ => radS_mul_left ha, fun _ ha _ => radS_mul_right ha⟩

theorem IsSIdeal.mul {X Y : Submodule K (E n K)} (hX : IsSIdeal F X) (hY : IsSIdeal F Y) :
    IsSIdeal F (X * Y) := by
  refine ⟨fun z hz => ?_, fun a ha z hz => ?_, fun a ha z hz => ?_⟩
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy => exact F.mul_mem (hX.le x hx) (hY.le y hy)
    | add x _ y _ hx hy => exact F.add_mem hx hy
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [← mul_assoc]; exact Submodule.mul_mem_mul (hX.mul_left a ha x hx) hy
    | add x _ y _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  · induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [mul_assoc]; exact Submodule.mul_mem_mul hx (hY.mul_right a ha y hy)
    | add x _ y _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy

theorem isSIdeal_radS_pow (i : ℕ) (hi : 1 ≤ i) : IsSIdeal F (radS F ^ i) := by
  induction i, hi using Nat.le_induction with
  | base => rw [pow_one]; exact isSIdeal_radS
  | succ k _ ih => rw [pow_succ]; exact ih.mul isSIdeal_radS

/-- `J^{k+1} ≤ J^k` for `k ≥ 1`. -/
theorem radS_pow_succ_le (k : ℕ) (hk : 1 ≤ k) : radS F ^ (k + 1) ≤ radS F ^ k := by
  rw [pow_succ]
  intro z hz
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy => exact (isSIdeal_radS_pow k hk).mul_right y (radS_le hy) x hx
  | add x _ y _ hx hy => exact Submodule.add_mem _ hx hy

theorem radS_pow_le_pow (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : radS F ^ (k + j) ≤ radS F ^ k := by
  induction j with
  | zero => rfl
  | succ j ih => exact (radS_pow_succ_le (k + j) (by omega)).trans ih

theorem radS_pow_le_radS (k : ℕ) (hk : 1 ≤ k) : radS F ^ k ≤ radS F := by
  have := radS_pow_le_pow (F := F) 1 le_rfl (k - 1)
  rwa [pow_one, show 1 + (k - 1) = k by omega] at this

/-- `(J^k)^* = J^k`. -/
theorem estar_mem_radS_pow (hS : StarStable F) (k : ℕ) {z : E n K} (hz : z ∈ radS F ^ k)
    (hk : 1 ≤ k) : estar n K z ∈ radS F ^ k := by
  induction k, hk using Nat.le_induction generalizing z with
  | base => rw [pow_one] at hz ⊢; exact estar_mem_radS hS hz
  | succ k hk ih =>
    rw [pow_succ] at hz
    rw [pow_succ']
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [(estar n K).map_mul]
      exact Submodule.mul_mem_mul (estar_mem_radS hS hy) (ih hx)
    | add x _ y _ hx hy => rw [(estar n K).map_add]; exact Submodule.add_mem _ hx hy

/-- The unitary group `U(F) = {u ∈ F^× : u^* u = 1}` (inside `E^×`). -/
def unitaryS (hS : StarStable F) : Subgroup (E n K)ˣ where
  carrier := {u | (u : E n K) ∈ F ∧ estar n K u * u = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨F.mul_mem ha.1 hb.1, ?_⟩
    simp only [Units.val_mul, (estar n K).map_mul]
    rw [mul_assoc, ← mul_assoc (estar n K (a : E n K)), ha.2, one_mul, hb.2]
  one_mem' := ⟨F.one_mem, by simp⟩
  inv_mem' {a} ha := by
    have hinv : ((a⁻¹ : (E n K)ˣ) : E n K) = estar n K a := by
      calc ((a⁻¹ : (E n K)ˣ) : E n K) = estar n K a * a * ((a⁻¹ : (E n K)ˣ) : E n K) := by
            rw [ha.2, one_mul]
        _ = estar n K a := by rw [mul_assoc, a.mul_inv, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hinv]; exact hS _ ha.1
    · rw [hinv, (estar n K).invol, ← hinv]; exact a.mul_inv

end RadS

section Field

variable {K : Type*} [Field K] {n : ℕ} {F : Subalgebra K (E n K)}

/-- The inverse of a unit of `E` lying in `F` lies in `F` (`F` is finite-dimensional). -/
theorem inv_mem_S {u : (E n K)ˣ} (hu : (u : E n K) ∈ F) : ((u⁻¹ : (E n K)ˣ) : E n K) ∈ F := by
  let φ : F →ₗ[K] F := LinearMap.mulLeft K ⟨u, hu⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h := congrArg (fun c : F => ((u⁻¹ : (E n K)ˣ) : E n K) * (c : E n K)) hab
    simp only [φ, LinearMap.mulLeft_apply, Subalgebra.coe_mul, ← mul_assoc, Units.inv_mul,
      one_mul] at h
    exact Subtype.ext h
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  have h1 : (u : E n K) * a = 1 := congrArg Subtype.val ha
  have : ((u⁻¹ : (E n K)ˣ) : E n K) = a := by
    calc ((u⁻¹ : (E n K)ˣ) : E n K) = ((u⁻¹ : (E n K)ˣ) : E n K) * (u * a) := by rw [h1, mul_one]
      _ = a := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact a.2

/-- In the finite-dimensional algebra `F`, `rad F` consists of the `z ∈ F` with `z y` nilpotent
for every `y ∈ F`. -/
theorem mem_radS_iff (z : E n K) :
    z ∈ radS F ↔ z ∈ F ∧ ∀ y ∈ F, IsNilpotent (z * y) := by
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_radS.1 hz
    refine ⟨w.2, fun y hy => ?_⟩
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson F
    have h := Ideal.pow_mem_pow (Ideal.mul_mem_right ⟨y, hy⟩ _ hw) N
    rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at h
    exact ⟨N, by simpa using congrArg Subtype.val h⟩
  · rintro ⟨hz, h⟩
    refine mem_radS.2 ⟨⟨z, hz⟩, mem_jacobson_of_forall_isUnit fun y => ?_, rfl⟩
    refine isUnit_one_add_mul_swap (IsNilpotent.isUnit_one_add ?_)
    obtain ⟨N, hN⟩ := h y y.2
    exact ⟨N, Subtype.ext (by simpa using hN)⟩

/-- Elements of `J^k`, `k ≥ 1`, are images of elements of the `k`-th power of the Jacobson
radical of `F`. -/
theorem radS_pow_le_jac (k : ℕ) (hk : 1 ≤ k) {z : E n K} (hz : z ∈ radS F ^ k) :
    ∃ y ∈ Ring.jacobson F ^ k, (y : E n K) = z := by
  induction k, hk using Nat.le_induction generalizing z with
  | base => rw [pow_one] at hz; rw [Submodule.pow_one]; exact mem_radS.1 hz
  | succ k hk ih =>
    rw [pow_succ] at hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨a', ha', rfl⟩ := ih ha
      obtain ⟨b', hb', rfl⟩ := mem_radS.1 hb
      refine ⟨a' * b', ?_, rfl⟩
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul ha' hb'
    | add a _ b _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', rfl⟩

/-- `J` is nilpotent. -/
theorem exists_radS_pow_eq_bot : ∃ N, 1 ≤ N ∧ radS F ^ N = ⊥ := by
  have : IsArtinianRing F := IsArtinianRing.of_finite K F
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson F
  refine ⟨N + 1, by omega, (Submodule.eq_bot_iff _).2 fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := radS_pow_le_jac (N + 1) (by omega) hz
  have hle : Ring.jacobson F ^ (N + 1) ≤ Ring.jacobson F ^ N := by
    rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_le_right
  have := hle hy
  rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  rw [this]; rfl

/-- **`J^{2n² + 1} = 0`** (`thm:matrix-tuple-now`, for any subalgebra `F ≤ E`). -/
theorem radS_pow_eq_bot : radS F ^ (2 * n * n + 1) = ⊥ := by
  obtain ⟨N, hN1, hN⟩ := exists_radS_pow_eq_bot (F := F)
  have hstable : ∀ j, 1 ≤ j → radS F ^ (j + 1) = radS F ^ j → radS F ^ j = ⊥ := by
    intro j hj h
    have hall : ∀ m, radS F ^ (j + m) = radS F ^ j := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]
    rw [← hall N]
    have hle := radS_pow_le_pow (F := F) N hN1 j
    rw [Nat.add_comm, hN] at hle
    exact le_bot_iff.1 hle
  have key : ∀ j, radS F ^ (j + 1) = ⊥ ∨
      j + Module.finrank K ↥(radS F ^ (j + 1)) ≤ 2 * n * n := by
    intro j
    induction j with
    | zero =>
      right
      rw [zero_add, ← W6MTC.finrank_E (K := K) (n := n)]
      exact Submodule.finrank_le _
    | succ j ih =>
      rcases ih with h | h
      · left
        exact le_bot_iff.1 (h ▸ radS_pow_succ_le (j + 1) (by omega))
      · by_cases hbot : radS F ^ (j + 1 + 1) = ⊥
        · left; exact hbot
        · right
          have hne : radS F ^ (j + 1 + 1) ≠ radS F ^ (j + 1) := fun heq =>
            hbot (heq.trans (hstable (j + 1) (by omega) heq))
          have hlt : radS F ^ (j + 1 + 1) < radS F ^ (j + 1) :=
            lt_of_le_of_ne (radS_pow_succ_le (j + 1) (by omega)) hne
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases key (2 * n * n) with h | h
  · exact h
  · have h0 : Module.finrank K ↥(radS F ^ (2 * n * n + 1)) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 h0

end Field

end GroupIso.F2RepAlg
