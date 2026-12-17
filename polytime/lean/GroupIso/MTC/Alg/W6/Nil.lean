import GroupIso.MTC.RadLayer
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The radical of `F` is nilpotent of index at most `2n² + 1`

`thm:matrix-tuple-now`: "At `J^t = 0` we have `x_t^* x_t = h` and `H_t = U(F)`", and `thm:matrix-tuple-now`: "Each of
the at most `dim_{F_q} F ≤ 2n²` layers". The powers `J ⊋ J² ⊋ ⋯` of `J = rad F` strictly
decrease until they vanish, since `J` is nilpotent (`F` is a finite-dimensional algebra), so
`J^{2n² + 1} = 0`, where `2n² = dim E`.

* `radF_pow_le_jac`: elements of `J^k` come from the `k`-th power of the Jacobson radical of `F`.
* `radF_pow_eq_bot`: `J^{2n² + 1} = 0`.
-/

namespace GroupIso.W6MTC

open GroupIso.MTC

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} {B : ι → Matrix (Fin n) (Fin n) K}

/-- Elements of `J^k`, `k ≥ 1`, are images of elements of the `k`-th power of the Jacobson
radical of `F`. -/
theorem radF_pow_le_jac (k : ℕ) (hk : 1 ≤ k) {z : E n K} (hz : z ∈ radF B ^ k) :
    ∃ y ∈ Ring.jacobson (FAlg B) ^ k, (y : E n K) = z := by
  induction k, hk using Nat.le_induction generalizing z with
  | base => rw [pow_one] at hz; rw [Submodule.pow_one]; exact mem_radF.1 hz
  | succ k hk ih =>
    rw [pow_succ] at hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨a', ha', rfl⟩ := ih ha
      obtain ⟨b', hb', rfl⟩ := mem_radF.1 hb
      refine ⟨a' * b', ?_, rfl⟩
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
      exact Ideal.mul_mem_mul ha' hb'
    | add a _ b _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', rfl⟩

/-- `J` is nilpotent. -/
theorem exists_radF_pow_eq_bot : ∃ N, 1 ≤ N ∧ radF B ^ N = ⊥ := by
  have : IsArtinianRing (FAlg B) := IsArtinianRing.of_finite K (FAlg B)
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (FAlg B)
  refine ⟨N + 1, by omega, (Submodule.eq_bot_iff _).2 fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := radF_pow_le_jac (N + 1) (by omega) hz
  have hle : Ring.jacobson (FAlg B) ^ (N + 1) ≤ Ring.jacobson (FAlg B) ^ N := by
    rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_le_right
  have := hle hy
  rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  rw [this]; rfl

theorem finrank_E : Module.finrank K (E n K) = 2 * n * n := by
  rw [Module.finrank_prod, Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self]
  ring

/-- **`J^{2n² + 1} = 0`** (`thm:matrix-tuple-now`). -/
theorem radF_pow_eq_bot : radF B ^ (2 * n * n + 1) = ⊥ := by
  obtain ⟨N, hN1, hN⟩ := exists_radF_pow_eq_bot (B := B)
  -- once two consecutive powers agree, they vanish
  have hstable : ∀ j, 1 ≤ j → radF B ^ (j + 1) = radF B ^ j → radF B ^ j = ⊥ := by
    intro j hj h
    have hall : ∀ m, radF B ^ (j + m) = radF B ^ j := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]
    rw [← hall N]
    have hle := radF_pow_le_pow (B := B) N hN1 j
    rw [Nat.add_comm, hN] at hle
    exact le_bot_iff.1 hle
  have key : ∀ j, radF B ^ (j + 1) = ⊥ ∨
      j + Module.finrank K ↥(radF B ^ (j + 1)) ≤ 2 * n * n := by
    intro j
    induction j with
    | zero =>
      right
      rw [zero_add, ← finrank_E (K := K) (n := n)]
      exact Submodule.finrank_le _
    | succ j ih =>
      rcases ih with h | h
      · left
        exact le_bot_iff.1 (h ▸ radF_pow_succ_le (j + 1) (by omega))
      · by_cases hbot : radF B ^ (j + 1 + 1) = ⊥
        · left; exact hbot
        · right
          have hne : radF B ^ (j + 1 + 1) ≠ radF B ^ (j + 1) := fun heq =>
            hbot (heq.trans (hstable (j + 1) (by omega) heq))
          have hlt : radF B ^ (j + 1 + 1) < radF B ^ (j + 1) :=
            lt_of_le_of_ne (radF_pow_succ_le (j + 1) (by omega)) hne
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases key (2 * n * n) with h | h
  · exact h
  · have h0 : Module.finrank K ↥(radF B ^ (2 * n * n + 1)) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 h0

end GroupIso.W6MTC
