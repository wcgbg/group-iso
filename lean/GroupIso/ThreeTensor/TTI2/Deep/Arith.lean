import GroupIso.ThreeTensor.TTI2.Deep.Defs

/-!
# Arithmetic for the running time of the recursion

`tensor:algorithm-running-time` (the proof of `tensor:algorithm-running-time`): a reset multiplies the product
of the positive reference dimensions by at most `127/128`, so a path has `R = O(log(d + 2))`
resets (`resetDepth_bound`), and `(1 + P)^{R+1}` is polynomial in the input length when
`P = poly(d, log p)` and `p^d ≤ L⁴` (`prune_pow_le`). Here everything is measured by
`ℓ = log₂ L`: `d ≤ 4 ℓ`, `P ≤ c (ℓ + 1)^k`, and `(c (ℓ + 1)^k)^{O(log ℓ)} ≤ (L + 1)^{O(1)}`.
-/

namespace GroupIso.ThreeTensor.W3Deep

/-- `(128/127)^89 ≥ 2`. -/
theorem two_mul_127_pow_le : 2 * 127 ^ 89 ≤ 128 ^ 89 := by norm_num

theorem two_pow_mul_127_pow_le (m : ℕ) : 2 ^ m * 127 ^ (89 * m) ≤ 128 ^ (89 * m) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left two_mul_127_pow_le m

/-- **The number of resets on a path** (`tensor:algorithm-running-time`): a product of reference dimensions
`Π ≤ ℓ³` satisfies `Π · 127^n ≤ 128^n` for `n = 89 (3 log₂ ℓ + 3)`; each reset decreases `n` by
one. -/
theorem resetDepth_bound {P ℓ : ℕ} (hP : P ≤ ℓ ^ 3) :
    P * 127 ^ (89 * (3 * Nat.log 2 ℓ + 3)) ≤ 128 ^ (89 * (3 * Nat.log 2 ℓ + 3)) := by
  have hℓ : ℓ ≤ 2 ^ (Nat.log 2 ℓ + 1) := (Nat.lt_pow_succ_log_self (by norm_num) ℓ).le
  have h3 : P ≤ 2 ^ (3 * Nat.log 2 ℓ + 3) := by
    calc P ≤ ℓ ^ 3 := hP
      _ ≤ (2 ^ (Nat.log 2 ℓ + 1)) ^ 3 := Nat.pow_le_pow_left hℓ 3
      _ = 2 ^ (3 * Nat.log 2 ℓ + 3) := by rw [← pow_mul]; ring_nf
  calc P * 127 ^ (89 * (3 * Nat.log 2 ℓ + 3))
      ≤ 2 ^ (3 * Nat.log 2 ℓ + 3) * 127 ^ (89 * (3 * Nat.log 2 ℓ + 3)) :=
        Nat.mul_le_mul_right _ h3
    _ ≤ 128 ^ (89 * (3 * Nat.log 2 ℓ + 3)) := two_pow_mul_127_pow_le _

theorem succ_sq_le_two_pow (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 2) := by
  have aux : ∀ n : ℕ, 2 * n + 3 ≤ 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  induction n with
  | zero => norm_num
  | succ n ih =>
    have := aux n
    calc (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
      _ ≤ 2 ^ (n + 2) + 2 ^ (n + 2) := Nat.add_le_add ih this
      _ = 2 ^ (n + 1 + 2) := by ring

/-- `(log₂ ℓ + 1)² ≤ 4 (ℓ + 1)`. -/
theorem log_succ_sq_le (ℓ : ℕ) : (Nat.log 2 ℓ + 1) ^ 2 ≤ 4 * (ℓ + 1) := by
  have h1 := succ_sq_le_two_pow (Nat.log 2 ℓ)
  have h2 : 2 ^ Nat.log 2 ℓ ≤ ℓ + 1 := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · simp
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ ℓ)
  calc (Nat.log 2 ℓ + 1) ^ 2 ≤ 2 ^ (Nat.log 2 ℓ + 2) := h1
    _ = 4 * 2 ^ Nat.log 2 ℓ := by ring
    _ ≤ 4 * (ℓ + 1) := Nat.mul_le_mul_left 4 h2

/-- **The pruning bound over all segments of a path** (`tensor:algorithm-running-time`: `M ≤ (1 + P)^{R+1}`),
with `P = c (ℓ + 1)^k`, `ℓ = log₂ L` and `R + 1 = 89 (3 log₂ ℓ + 3) + 1`: at most
`(L + 1)^{2 (268 c + 1072 k)}`. -/
theorem prune_pow_le (c k L : ℕ) (hL : 1 ≤ L) :
    (c * (Nat.log 2 L + 1) ^ k) ^ (89 * (3 * Nat.log 2 (Nat.log 2 L) + 3) + 1) ≤
      (L + 1) ^ (2 * (268 * c + 1072 * k)) := by
  set ℓ := Nat.log 2 L with hℓdef
  set t := Nat.log 2 ℓ with ht
  have hℓ1 : ℓ + 1 ≤ 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have htℓ : t ≤ ℓ := Nat.log_le_self 2 ℓ
  have hc : c ≤ 2 ^ c := (Nat.lt_two_pow_self).le
  have hP : c * (ℓ + 1) ^ k ≤ 2 ^ (c + k * (t + 1)) := by
    rw [pow_add, pow_mul']
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hℓ1 k)
  have hn : 89 * (3 * t + 3) + 1 ≤ 268 * (t + 1) := by omega
  have hsq := log_succ_sq_le ℓ
  rw [← ht] at hsq
  have hexp : (c + k * (t + 1)) * (268 * (t + 1)) ≤ (268 * c + 1072 * k) * (ℓ + 1) := by
    have e : (c + k * (t + 1)) * (268 * (t + 1)) =
        268 * c * (t + 1) + 268 * k * (t + 1) ^ 2 := by ring
    rw [e]
    have h1 : 268 * c * (t + 1) ≤ 268 * c * (ℓ + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 268 * k * (t + 1) ^ 2 ≤ 268 * k * (4 * (ℓ + 1)) := Nat.mul_le_mul_left _ hsq
    nlinarith
  have h2L : 2 ^ (ℓ + 1) ≤ (L + 1) ^ 2 := by
    have : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ]
    nlinarith
  rcases Nat.eq_zero_or_pos (c * (ℓ + 1) ^ k) with h0 | hpos
  · rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  calc (c * (ℓ + 1) ^ k) ^ (89 * (3 * t + 3) + 1)
      ≤ (c * (ℓ + 1) ^ k) ^ (268 * (t + 1)) := Nat.pow_le_pow_right hpos hn
    _ ≤ (2 ^ (c + k * (t + 1))) ^ (268 * (t + 1)) := Nat.pow_le_pow_left hP _
    _ = 2 ^ ((c + k * (t + 1)) * (268 * (t + 1))) := by rw [← pow_mul]
    _ ≤ 2 ^ ((268 * c + 1072 * k) * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 ^ (ℓ + 1)) ^ (268 * c + 1072 * k) := by rw [← pow_mul, mul_comm]
    _ ≤ ((L + 1) ^ 2) ^ (268 * c + 1072 * k) := Nat.pow_le_pow_left h2L _
    _ = (L + 1) ^ (2 * (268 * c + 1072 * k)) := by rw [← pow_mul]

end GroupIso.ThreeTensor.W3Deep
