import GroupIso.Deg2.W10Shifts.USpecA

/-!
# The affine target of the `ℓ`-values: the three conditions on one copy

* `CondC S code Y`: the condition on one copy `Y` of a summand checked by `condF S code`: `Y = 0`
  (`code ∉ {1, 2}`), `Y ∈ A` (`code = 1`), `Y ∈ Kω` (`code = 2`);
* `condF_iff`: the kernel of `condF S code` is `CondC` (characteristic `2`, `J` invertible for
  `code = 2`);
* `mem_condS_iff`: membership in `condS` is `CondC` of `code1` on the first copy and of `code2` on
  the second.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms GroupIso.W6Cl Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### Square matrices in characteristic `2` -/

section Char2

variable {K : Type*} [Field K] [CharP K 2] {n : ℕ}

theorem alt_iff (Y : Matrix (Fin n) (Fin n) K) :
    (∀ x y, (if x = y then Y x x else Y x y + Y y x) = 0) ↔ Y ∈ altSub (K := K) (n := n) := by
  constructor
  · intro h
    refine ⟨W9Forms.upperPart Y, (W9Forms.eq_upper_add_transpose (fun i => by
      simpa using h i i) (fun i j => ?_)).symm⟩
    by_cases hij : i = j
    · subst hij
      have := h i i
      simp only [ite_true] at this
      rw [this, add_zero]
    · simpa [hij] using h i j
  · rintro ⟨X, rfl⟩ x y
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have e : ∀ i j, sqX X i j = X i j + X j i := fun i j => rfl
    simp only [e]
    split_ifs with hxy
    · subst hxy
      rw [← two_mul, h2, zero_mul]
    · rw [show X x y + X y x + (X y x + X x y) = 2 * (X x y + X y x) by ring, h2, zero_mul]

theorem scal_iff (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    (∀ x y : Fin n, (if x = y then (if (x : ℕ) = 0 then 0 else N x x + N ⟨0, hn⟩ ⟨0, hn⟩)
      else N x y) = 0) ↔ ∃ μ : K, N = μ • 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h
    refine ⟨N ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
    ext x y
    have hxy := h x y
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs at hxy ⊢ with e e0
    · subst e
      have : x = ⟨0, hn⟩ := Fin.ext e0
      subst this
      rw [mul_one]
    · subst e
      rw [mul_one]
      have := eq_neg_of_add_eq_zero_left hxy
      rwa [CharTwo.neg_eq] at this
    · rw [mul_zero]; exact hxy
  · rintro ⟨μ, rfl⟩ x y
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with e e0
    · rfl
    · rw [mul_one, ← two_mul, h2, zero_mul]
    · rw [mul_zero]

end Char2

/-! ### The entries of the condition matrices -/

section Entries

variable (F : FieldPres)

theorem sum_code0 {code : ℕ} (hc1 : code ≠ 1) (hc2 : code ≠ 2) (J : FMat) {a b : ℕ}
    (Y : Matrix (Fin a) (Fin b) F.K) (x : Fin a) (y : Fin b) :
    ∑ x' : Fin a, ∑ y' : Fin b, F.dec (condEnt b code J (x * b + y) (x' * b + y')) * Y x' y' =
      Y x y := by
  have hent : ∀ (x' : Fin a) (y' : Fin b), F.dec (condEnt b code J (x * b + y) (x' * b + y')) =
      if x' = x ∧ y' = y then 1 else 0 := by
    intro x' y'
    have h1 : (code == 1) = false := by simpa using hc1
    have h2 : (code == 2) = false := by simpa using hc2
    simp only [condEnt, h1, h2, Bool.false_eq_true, ite_false]
    by_cases e : x' = x ∧ y' = y
    · obtain ⟨rfl, rfl⟩ := e
      simp [dec_one]
    · have : ((x : ℕ) * b + y == (x' : ℕ) * b + y') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have hx := congrArg (· / b) h
        have hy := congrArg (· % b) h
        simp only [div_fpf, mod_fpf] at hx hy
        exact e ⟨(Fin.ext hx).symm, (Fin.ext hy).symm⟩
      simp [this, e]
  simp only [hent, ite_mul, one_mul, zero_mul, ite_and]
  simp

theorem sum_code1 (J : FMat) {a : ℕ} (Y : Matrix (Fin a) (Fin a) F.K) (x y : Fin a) :
    ∑ x' : Fin a, ∑ y' : Fin a, F.dec (condEnt a 1 J (x * a + y) (x' * a + y')) * Y x' y' =
      if x = y then Y x x else Y x y + Y y x := by
  have hent : ∀ x' y' : Fin a, F.dec (condEnt a 1 J (x * a + y) (x' * a + y')) =
      if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then 1 else 0 := by
    intro x' y'
    simp only [condEnt, beq_self_eq_true, ite_true, div_fpf, mod_fpf]
    by_cases e : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)
    · rw [ite_eq_left e, ite_eq_left, dec_one]
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [ite_eq_right e, ite_eq_right, FqLA.dec_nil]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.val_inj]
      exact e
  simp only [hent, ite_mul, one_mul, zero_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [or_self, ite_true, ite_and]
    simp
  · rw [ite_eq_right hxy]
    have hsplit : ∀ x' y' : Fin a, (if (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) then Y x' y' else 0) =
        (if x' = x ∧ y' = y then Y x' y' else 0) + (if x' = y ∧ y' = x then Y x' y' else 0) := by
      intro x' y'
      by_cases h1 : x' = x ∧ y' = y
      · obtain ⟨rfl, rfl⟩ := h1
        rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hxy h.1), add_zero]
      · by_cases h2 : x' = y ∧ y' = x
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
        · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2, add_zero]
    simp only [hsplit, Finset.sum_add_distrib, ite_and]
    simp

theorem sum_code2 (J : FMat) {a : ℕ} (hn : 0 < a) (Y : Matrix (Fin a) (Fin a) F.K) (x y : Fin a) :
    ∑ x' : Fin a, ∑ y' : Fin a, F.dec (condEnt a 2 J (x * a + y) (x' * a + y')) * Y x' y' =
      if x = y then (if (x : ℕ) = 0 then 0 else
        (Y * decMat F.dec a a J) x x + (Y * decMat F.dec a a J) ⟨0, hn⟩ ⟨0, hn⟩)
      else (Y * decMat F.dec a a J) x y := by
  have h21 : ((2 : ℕ) == 1) = false := rfl
  have hdecJ : ∀ z w : Fin a, F.dec (ent J z w) = decMat F.dec a a J z w := fun _ _ => rfl
  simp only [condEnt, h21, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, div_fpf,
    mod_fpf, beq_iff_eq, Fin.val_inj, Matrix.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    by_cases h0 : (x : ℕ) = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hx0 : x ≠ ⟨0, hn⟩ := fun h => h0 (by rw [h])
      have e : ∀ x' y' : Fin a, F.dec (if x' = x then ent J y' x else
          if (x' : ℕ) = 0 then ent J y' 0 else []) * Y x' y' =
          (if x' = x then Y x' y' * decMat F.dec a a J y' x else 0) +
            (if x' = ⟨0, hn⟩ then Y x' y' * decMat F.dec a a J y' ⟨0, hn⟩ else 0) := by
        intro x' y'
        by_cases e1 : x' = x
        · subst e1
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hx0 ∘ Eq.symm), add_zero, hdecJ, mul_comm]
        · rw [ite_eq_right e1, ite_eq_right e1, zero_add]
          by_cases e2 : x' = ⟨0, hn⟩
          · subst e2
            rw [ite_eq_left rfl, ite_eq_left rfl]
            exact (mul_comm _ _).trans (by rw [← hdecJ])
          · have : (x' : ℕ) ≠ 0 := fun h => e2 (Fin.ext h)
            rw [ite_eq_right this, ite_eq_right e2, FqLA.dec_nil, zero_mul]
      simp only [e, Finset.sum_add_distrib]
      simp
  · simp only [hxy, ite_false]
    have e : ∀ x' y' : Fin a, F.dec (if x' = x then ent J y' y else []) * Y x' y' =
        if x' = x then Y x' y' * decMat F.dec a a J y' y else 0 := by
      intro x' y'
      by_cases e1 : x' = x
      · rw [ite_eq_left e1, ite_eq_left e1, hdecJ, mul_comm]
      · rw [ite_eq_right e1, ite_eq_right e1, FqLA.dec_nil, zero_mul]
    simp only [e]
    simp

end Entries

end

end GroupIso.W10Shifts
