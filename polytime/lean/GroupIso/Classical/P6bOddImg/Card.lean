import GroupIso.Classical.P6bOddImg.Centralizer
import Mathlib.Data.Sym.Card

/-!
# Cardinalities of matrix spaces (helper for `family:odd-image`)

`family:odd-image` (the dimensions of `H`). Over a finite field `K`:

* `card_mat`: `|Mat(n, K)| = |K|^{n n}`;
* `card_sym`: the symmetric matrices number `|K|^{n(n+1)/2}` (functions on `Sym2 (Fin n)`);
* `card_alt`: in characteristic `≠ 2` the skew-symmetric matrices number `|K|^{n(n-1)/2}`
  (`Mat = Sym ⊕ Skew`);
* `card_fixed_sq`: the fixed points of a `σ`-semilinear additive involution, `σ θ = -θ`, have
  square cardinality the whole space (`x = (x + x*)/2 + θ (x - x*)/(2θ)`); in particular
  `|K| = |K₀|²` and `|Mat| = |Herm|²`.

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open Matrix

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}

omit [Field K] [Fintype K] in
theorem card_mat : Nat.card (Matrix (Fin n) (Fin n) K) = Nat.card K ^ (n * n) := by
  change Nat.card (Fin n → Fin n → K) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    ← pow_mul]

omit [Field K] [Fintype K] in
/-- The symmetric matrices number `|K|^{n(n+1)/2}`. -/
theorem card_sym :
    Nat.card {X : Matrix (Fin n) (Fin n) K // Xᵀ = X} = Nat.card K ^ (n * (n + 1) / 2) := by
  have e1 : {X : Matrix (Fin n) (Fin n) K // Xᵀ = X} ≃
      {f : Fin n → Fin n → K // ∀ a b, f a b = f b a} :=
    Equiv.subtypeEquivRight fun X => by
      constructor
      · intro h a b
        have := congrFun (congrFun h b) a
        simpa [transpose_apply] using this
      · intro h
        ext a b
        simp [transpose_apply, h b a]
  rw [Nat.card_congr (e1.trans Sym2.lift), Nat.card_fun, Nat.card_eq_fintype_card (α := Sym2 _),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

omit [Fintype K] in
/-- `Mat = Sym ⊕ Skew` in characteristic `≠ 2`. -/
theorem card_sym_mul_skew (h2 : (2 : K) ≠ 0) :
    Nat.card {X : Matrix (Fin n) (Fin n) K // Xᵀ = X} *
      Nat.card {X : Matrix (Fin n) (Fin n) K // Xᵀ = -X} =
      Nat.card (Matrix (Fin n) (Fin n) K) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => p.1.1 + p.2.1
      invFun := fun X => (⟨(2 : K)⁻¹ • (X + Xᵀ), by
          rw [transpose_smul, transpose_add, transpose_transpose, add_comm]⟩,
        ⟨(2 : K)⁻¹ • (X - Xᵀ), by
          rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]⟩)
      left_inv := fun p => ?_
      right_inv := fun X => ?_ }
  · obtain ⟨⟨S, hS⟩, ⟨A, hA⟩⟩ := p
    simp only [transpose_add, hS, hA, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul K S, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    · rw [add_sub_add_comm, sub_self, zero_add, sub_neg_eq_add, ← two_smul K A, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
  · simp only
    rw [← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- The skew-symmetric matrices number `|K|^{n(n-1)/2}` in characteristic `≠ 2`. -/
theorem card_skew (h2 : (2 : K) ≠ 0) :
    Nat.card {X : Matrix (Fin n) (Fin n) K // Xᵀ = -X} = Nat.card K ^ (n * (n - 1) / 2) := by
  have h := card_sym_mul_skew (n := n) h2
  rw [card_sym, card_mat] at h
  have hpos : 0 < Nat.card K ^ (n * (n + 1) / 2) := pow_pos Nat.card_pos _
  have hsum : n * n = n * (n + 1) / 2 + n * (n - 1) / 2 := by
    rcases n with _ | m
    · rfl
    · obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self (m + 1)).two_dvd
      simp only [Nat.add_sub_cancel] at hk ⊢
      have h1 : (m + 1) * (m + 1 + 1) = 2 * (k + m + 1) := by nlinarith [hk]
      rw [h1, hk, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      nlinarith [hk]
  rw [hsum, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_left hpos h

omit [Fintype K] in
/-- **Fixed points of a semilinear involution**: if `adj` is a `σ`-semilinear additive involution
of a finite `K`-vector space `A` and `σ θ = -θ ≠ 0`, then `|A| = |Fix(adj)|²`. -/
theorem card_fixed_sq {A : Type*} [AddCommGroup A] [Module K A] (σ : K ≃+* K)
    (θ : K) (hθ : θ ≠ 0) (hσθ : σ θ = -θ) (h2 : (2 : K) ≠ 0) (adj : A →+ A)
    (hadj_smul : ∀ (c : K) x, adj (c • x) = σ c • adj x) (hinv : ∀ x, adj (adj x) = x) :
    Nat.card {x : A // adj x = x} ^ 2 = Nat.card A := by
  have h2θ : (2 : K) * θ ≠ 0 := mul_ne_zero h2 hθ
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  rw [sq, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => p.1.1 + θ • p.2.1
      invFun := fun x => (⟨(2 : K)⁻¹ • (x + adj x), by
          rw [hadj_smul, map_add, hinv, map_inv₀, hσ2, add_comm]⟩,
        ⟨((2 : K) * θ)⁻¹ • (x - adj x), by
          rw [hadj_smul, map_sub, hinv, map_inv₀, map_mul, hσ2, hσθ, ← neg_sub, smul_neg,
            ← neg_smul, ← inv_neg, neg_mul_eq_mul_neg, neg_neg]⟩)
      left_inv := fun p => ?_
      right_inv := fun x => ?_ }
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    simp only [map_add, hadj_smul, ha, hb, hσθ, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rw [show a + θ • b + (a + -θ • b) = (2 : K) • a by rw [neg_smul]; module, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    · rw [show a + θ • b - (a + -θ • b) = ((2 : K) * θ) • b by rw [neg_smul]; module, smul_smul,
        inv_mul_cancel₀ h2θ, one_smul]
  · simp only
    rw [smul_smul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul, ← smul_add,
      add_add_sub_cancel, ← two_smul K x, smul_smul, inv_mul_cancel₀ h2, one_smul]

end GroupIso.Classical.P6bOddImg
