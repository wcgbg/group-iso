import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card

/-!
# The `p`-rank of a symmetric group

An abelian `p`-group `A` acting faithfully on a finite set `X` has `|A|^p ≤ p^{|X|}`; that is,
`p · log_p |A| ≤ |X|`. Used by `classical_nonalternating` (`transport:structural-guarantees-recursive-data`): a large
elementary abelian unipotent subgroup of a classical group cannot embed in a small alternating
group.

Proof: induction on `|X|`. Pick a point `x` with a nontrivial orbit `O`, of order `p^e`, `e ≥ 1`.
As `A` is abelian, the stabiliser `A_x` fixes `O` pointwise, so it acts faithfully on `X \ O`, and
`|A| = p^e |A_x|`, `|A_x|^p ≤ p^{|X| - p^e}`, `p^{e p} ≤ p^{p^e}`.
-/

namespace GroupIso.Deg2.R2b

open MulAction

theorem mul_le_pow_self {p : ℕ} (hp : 2 ≤ p) : ∀ e : ℕ, e * p ≤ p ^ e
  | 0 => by simp
  | 1 => by simp
  | e + 2 => by
    have ih := mul_le_pow_self hp (e + 1)
    have h1 : p ≤ p ^ (e + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (e + 2) * p = (e + 1) * p + p := by ring
      _ ≤ p ^ (e + 1) + p ^ (e + 1) := Nat.add_le_add ih h1
      _ = 2 * p ^ (e + 1) := by ring
      _ ≤ p * p ^ (e + 1) := Nat.mul_le_mul_right _ hp
      _ = p ^ (e + 2) := by ring

section Restrict

variable {A X : Type*} [Group A] [MulAction A X] (x : X)

/-- The stabiliser of `x` acting on the complement of the orbit of `x`. -/
instance stabComplAction :
    MulAction (stabilizer A x) {y : X // y ∉ orbit A x} where
  smul s y := ⟨(s : A) • y.1, fun h => y.2 (by
    have : (s : A)⁻¹ • ((s : A) • y.1) ∈ orbit A x := mem_orbit_of_mem_orbit _ h
    rwa [inv_smul_smul] at this)⟩
  one_smul y := Subtype.ext (one_smul A y.1)
  mul_smul s t y := Subtype.ext (mul_smul (s : A) (t : A) y.1)

theorem stabCompl_smul_val (s : stabilizer A x) (y : {y : X // y ∉ orbit A x}) :
    (s • y).1 = (s : A) • y.1 := rfl

end Restrict

/-- **The `p`-rank bound for faithful actions of abelian `p`-groups**: an abelian `p`-group
acting faithfully on a finite set `X` has order at most `p^{|X|/p}`, i.e. `|A|^p ≤ p^{|X|}`. -/
theorem card_pow_le_of_faithful {p : ℕ} [hp : Fact p.Prime] :
    ∀ (n : ℕ) (X : Type*) [Finite X], Nat.card X = n →
      ∀ (A : Type*) [CommGroup A] [Finite A] [MulAction A X] [FaithfulSMul A X],
        IsPGroup p A → Nat.card A ^ p ≤ p ^ Nat.card X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ hXn A _ _ _ _ hA
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases htriv : ∀ (a : A) (y : X), a • y = y
  · have hA1 : ∀ a : A, a = 1 := fun a =>
      FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => by rw [htriv a y, one_smul]
    have : Nat.card A = 1 := Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => by rw [hA1 a, hA1 b]⟩,
      ⟨1⟩⟩
    rw [this, one_pow]
    exact Nat.one_le_pow _ _ (by omega)
  push Not at htriv
  obtain ⟨a, x, hax⟩ := htriv
  set O := orbit A x with hO
  set S := stabilizer A x with hS
  -- the stabiliser fixes the orbit pointwise
  have hfixO : ∀ s ∈ S, ∀ z ∈ O, s • z = z := by
    intro s hs z hz
    obtain ⟨g, rfl⟩ := hz
    show s • (g • x) = g • x
    rw [smul_smul, mul_comm, mul_smul, mem_stabilizer_iff.1 hs]
  -- the faithful action of `S` on the complement of the orbit
  have : FaithfulSMul S {y : X // y ∉ O} := ⟨fun {s t} h => by
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    by_cases hy : y ∈ O
    · rw [hfixO _ s.2 y hy, hfixO _ t.2 y hy]
    · have := congrArg Subtype.val (h ⟨y, hy⟩)
      exact this⟩
  -- cardinalities
  have hOfin : O.Finite := Set.toFinite O
  have hXO : Nat.card {y : X // y ∉ O} + O.ncard = Nat.card X := by
    have h1 := Set.ncard_add_ncard_compl O
    have h2 : Nat.card {y : X // y ∉ O} = Oᶜ.ncard := by
      rw [← Nat.card_coe_set_eq]; rfl
    omega
  obtain ⟨e, he⟩ := hA.card_orbit x
  have hOe : O.ncard = p ^ e := by rw [← Nat.card_coe_set_eq]; exact he
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have hcard1 : O.ncard = 1 := by rw [hOe, he0, pow_zero]
    have hxO : x ∈ O := mem_orbit_self x
    have haxO : a • x ∈ O := mem_orbit x a
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 hcard1
    have h1 : x = z := by rw [hz] at hxO; exact hxO
    have h2 : a • x = z := by rw [hz] at haxO; exact haxO
    exact hax (h2.trans h1.symm)
  have hlt : Nat.card {y : X // y ∉ O} < n := by
    have : 1 ≤ O.ncard := by rw [hOe]; exact Nat.one_le_pow _ _ (by omega)
    omega
  have hSp : IsPGroup p S := hA.to_subgroup S
  have ih' := ih _ hlt {y : X // y ∉ O} rfl S hSp
  -- orbit–stabiliser
  have hAS : Nat.card A = p ^ e * Nat.card S := by
    rw [← he, Nat.card_congr (orbitEquivQuotientStabilizer A x), mul_comm,
      ← Subgroup.card_mul_index S]
    rfl
  rw [hAS, mul_pow, ← pow_mul, ← hXO, hOe, pow_add, mul_comm (p ^ _)]
  exact Nat.mul_le_mul ih' (Nat.pow_le_pow_right (by omega) (mul_le_pow_self hp2 e))

/-- **The factorial lower bound used for alternating groups.** If `p ≥ 2`, `f ≥ 1`,
`k ≥ 324`, `10 k ≥ a² + 2` and `n ≥ p f k`, then `2 p^{f a²} < n!`. -/
theorem factorial_gt {p f k a n : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) (hk : 324 ≤ k)
    (hka : a ^ 2 + 2 ≤ 10 * k) (hn : p * f * k ≤ n) : 2 * p ^ (f * a ^ 2) < n.factorial := by
  -- `c = ⌈14/p⌉`, so `c p ≥ 14` and `p^c ≤ 81 p`
  set c := 13 / p + 1 with hc
  have hcp : 14 ≤ c * p := by
    have := Nat.lt_div_mul_add (a := 13) (b := p) (by omega)
    rw [hc, add_mul, one_mul]
    omega
  have hpc : p ^ c ≤ 81 * p := by
    have h81 : p ^ (13 / p) ≤ 81 := by
      rcases Nat.lt_or_ge p 14 with h | h
      · interval_cases p <;> norm_num
      · rw [Nat.div_eq_of_lt (by omega), pow_zero]; norm_num
    rw [hc, pow_succ]
    exact Nat.mul_le_mul_right _ h81
  -- `m = n / 4`, `(m + 1)^(n - m) ≤ n!`
  set m := n / 4 with hm
  have hmn : m ≤ n := Nat.div_le_self _ _
  have hfac : (m + 1) ^ (n - m) ≤ n.factorial := by
    have := Nat.factorial_mul_pow_le_factorial (m := m) (n := n - m)
    rw [Nat.add_sub_cancel' hmn] at this
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)) this
  have hpk : 324 * p ≤ n := by
    calc 324 * p ≤ p * f * k := by
          rw [mul_assoc, mul_comm 324 p]
          exact Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ n := hn
  have hbase : p ^ c ≤ m + 1 := by
    have : 81 * p ≤ m := by rw [hm]; omega
    omega
  have hexp : f * a ^ 2 + 2 ≤ c * (n - m) := by
    have h4 : 3 * n ≤ 4 * (n - m) := by rw [hm]; omega
    have h1 : 14 * (f * k) ≤ c * p * (f * k) := Nat.mul_le_mul_right _ hcp
    have h2 : p * (f * k) ≤ n := by rw [← mul_assoc]; exact hn
    have h3 : c * p * (f * k) ≤ c * n := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have h5 : f * (a ^ 2 + 2) ≤ f * (10 * k) := Nat.mul_le_mul_left _ hka
    have h6 : f * a ^ 2 + 2 ≤ f * (a ^ 2 + 2) := by nlinarith
    nlinarith
  calc 2 * p ^ (f * a ^ 2) < p ^ 2 * p ^ (f * a ^ 2) := by
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by omega))
        nlinarith
    _ = p ^ (f * a ^ 2 + 2) := by rw [← pow_add, add_comm]
    _ ≤ p ^ (c * (n - m)) := Nat.pow_le_pow_right (by omega) hexp
    _ = (p ^ c) ^ (n - m) := by rw [pow_mul]
    _ ≤ (m + 1) ^ (n - m) := Nat.pow_le_pow_left hbase _
    _ ≤ n.factorial := hfac

end GroupIso.Deg2.R2b
