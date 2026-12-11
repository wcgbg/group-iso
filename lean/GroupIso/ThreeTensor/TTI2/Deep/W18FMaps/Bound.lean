import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.FieldSpec
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Degree bounds for the field `𝕂`

* `finrank_dvd_of_ringHom`: a ring map between finite fields of characteristic `p` makes the degree
  of the source divide the degree of the target.
* `finrank_le_of_pow`: if every element of a finite field satisfies `x^(p^l) = x`, its degree is at
  most `l` (it lies in the splitting field of `X^(p^l) - X`).
* `lcmUpto_le`: `lcm(1, …, n) ≤ 2^{8n}` (Chebyshev's bound `ψ(n) ≤ (log 4 + 4) n`), so
  `lcm(1, …, n) ≤ (p^n)^8` (`tensor:compatible-field-quotients`: `log lcm(1, …, a) = O(a)`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Module

section Fields

variable {p : ℕ} [Fact p.Prime]

/-- **The degree of a finite field divides the degree of every field it maps to.** -/
theorem finrank_dvd_of_ringHom {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Finite F₂]
    [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂] (φ : F₁ →+* F₂) :
    finrank (ZMod p) F₁ ∣ finrank (ZMod p) F₂ := by
  have : Finite F₁ := Finite.of_injective _ φ.injective
  have : Fintype F₁ := Fintype.ofFinite F₁
  have : Fintype F₂ := Fintype.ofFinite F₂
  let _ : Algebra F₁ F₂ := φ.toAlgebra
  have : Module.Finite F₁ F₂ := Module.Finite.of_finite
  have h1 := Module.card_eq_pow_finrank (K := F₁) (V := F₂)
  rw [← FiniteField.pow_finrank_eq_card p F₂, ← FiniteField.pow_finrank_eq_card p F₁, ← pow_mul]
    at h1
  exact ⟨_, Nat.pow_right_injective (Fact.out : p.Prime).two_le h1⟩

/-- **A finite field fixed by `x ↦ x^(p^l)` has degree at most `l`.** -/
theorem finrank_le_of_pow {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F] {l : ℕ}
    (hl : 0 < l) (h : ∀ x : F, x ^ (p ^ l) = x) : finrank (ZMod p) F ≤ l := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hp1 : 1 < p ^ l := Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt
  have hpoly : (Polynomial.X ^ (p ^ l) - Polynomial.X : Polynomial F) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hp1
  have hsub : (Finset.univ : Finset F) ⊆
      (Polynomial.X ^ (p ^ l) - Polynomial.X : Polynomial F).roots.toFinset := by
    intro z _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly]
    simp [Polynomial.IsRoot, h z]
  have hc : Fintype.card F ≤ p ^ l := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_X_pow_sub_X hp1).le))
  rw [← FiniteField.pow_finrank_eq_card p F] at hc
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hc

end Fields

/-! ### `lcm(1, …, n) = exp(O(n))` -/

/-- **`lcm(1, …, n) ≤ 2^{8n}`**, from Chebyshev's bound `ψ(n) ≤ (log 4 + 4) n`. -/
theorem lcmUpto_le (n : ℕ) : Nat.lcmUpto n ≤ 2 ^ (8 * n) := by
  have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hlog2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hle : Real.log (Nat.lcmUpto n) ≤ Real.log ((2 : ℝ) ^ (8 * n)) := by
    rw [Real.log_pow]
    rw [h4] at h
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have := (Real.log_le_log_iff hpos (by positivity)).1 hle
  exact_mod_cast this

/-- `lcm(1, …, n) ≤ b^8` when `p^n ≤ b` for a prime `p`. -/
theorem lcmUpto_le_budget {p n b : ℕ} (hp : p.Prime) (hb : p ^ n ≤ b) :
    Nat.lcmUpto n ≤ b ^ 8 := by
  refine (lcmUpto_le n).trans ?_
  calc 2 ^ (8 * n) = (2 ^ n) ^ 8 := by rw [← pow_mul, mul_comm]
    _ ≤ (p ^ n) ^ 8 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp.two_le n) 8
    _ ≤ b ^ 8 := Nat.pow_le_pow_left hb 8

/-- A positive integer at most `n` divides `lcm(1, …, n)`. -/
theorem dvd_lcmUpto {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.2 ⟨hk, hkn⟩)

end GroupIso.W18FMaps
