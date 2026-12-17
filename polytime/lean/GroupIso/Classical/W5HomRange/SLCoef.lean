import GroupIso.Classical.W5HomRange.SLMats

/-!
# The coordinate equations of an `SL_n`-map from a basic module into a cubic module

Helpers for the special linear case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

Let `F a i j l` be the coordinate of `φ(e_a)` at `e_i ⊗ e_j ⊗ e_l`, for a map `φ` from the basic
module `V_{d₀}^{[r₀]}` to `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]} ⊗ V_{d₃}^{[r₃]}` intertwining the actions of
`g` (`CoefEq`).

* `CoefEq.swap12`, `CoefEq.swap13`: the equations are symmetric under permuting the three target
  positions; `CoefEq.sub_smul`: they are linear.
* `support_of_sign` (sign elements, characteristic not two): `F a i j l = 0` unless the indices
  pair up: `i = a, j = l`, or `j = a, i = l`, or `l = a, i = j`.
* `const_of_swap` (signed swaps): the coefficients `F a a b b`, `F a b a b`, `F a b b a`
  (`a ≠ b`) and `F a a a a` do not depend on `a, b`.
* `closed_form`: hence `F = α F_A + β F_B + γ F_C + δ' F_Δ` (`model`).
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The coordinate equations of an intertwiner, at the group element `g`. -/
def CoefEq (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool) (F : Fin n → Fin n → Fin n → Fin n → K)
    (g : GL (Fin n) K) : Prop :=
  ∀ a i j l, ∑ a', tw p r₀ d₀ g a' a * F a' i j l =
    ∑ i', tw p r₁ d₁ g i i' * ∑ j', tw p r₂ d₂ g j j' * ∑ l', tw p r₃ d₃ g l l' * F a i' j' l'

variable {p} {r₀ r₁ r₂ r₃ : ℕ} {d₀ d₁ d₂ d₃ : Bool}

omit [Fact p.Prime] [CharP K p] in
theorem sum3_rev (f : Fin n → Fin n → Fin n → K) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z :=
  calc _ = ∑ y, ∑ x, ∑ z, f x y z := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, f x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem CoefEq.swap12 {F : Fin n → Fin n → Fin n → Fin n → K} {g : GL (Fin n) K}
    (h : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F g) :
    CoefEq p r₀ r₂ r₁ r₃ d₀ d₂ d₁ d₃ (fun a i j l => F a j i l) g := by
  intro a i j l
  simp only
  rw [h a j i l]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem CoefEq.swap13 {F : Fin n → Fin n → Fin n → Fin n → K} {g : GL (Fin n) K}
    (h : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F g) :
    CoefEq p r₀ r₃ r₂ r₁ d₀ d₃ d₂ d₁ (fun a i j l => F a l j i) g := by
  intro a i j l
  simp only
  rw [h a l j i]
  simp only [Finset.mul_sum]
  conv_lhs => rw [sum3_rev]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem CoefEq.sub_smul {F F' : Fin n → Fin n → Fin n → Fin n → K} {g : GL (Fin n) K} (c : K)
    (h : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F g) (h' : c ≠ 0 → CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F' g) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (fun a i j l => F a i j l - c * F' a i j l) g := by
  by_cases hc : c = 0
  · subst hc
    intro a i j l
    simp only [zero_mul, sub_zero]
    exact h a i j l
  intro a i j l
  have e1 := h a i j l
  have e2 := h' hc a i j l
  simp only [mul_sub, Finset.sum_sub_distrib, e1, sub_right_inj]
  have : ∀ (M : Matrix (Fin n) (Fin n) K) (f : Fin n → K) (b : Fin n),
      ∑ x, M b x * (c * f x) = c * ∑ x, M b x * f x := fun M f b => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hl : ∑ a', tw p r₀ d₀ g a' a * (c * F' a' i j l) = c * ∑ a', tw p r₀ d₀ g a' a * F' a' i j l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, e2]
  simp only [this]

/-! ## Signs: the support -/

/-- The indices of a coordinate pair up. -/
def Paired (a i j l : Fin n) : Prop := (i = a ∧ j = l) ∨ (j = a ∧ i = l) ∨ (l = a ∧ i = j)

omit [Fact p.Prime] [CharP K p] in
/-- A non-paired index tuple has an index occurring exactly once. -/
theorem exists_single {a i j l : Fin n} (h : ¬Paired a i j l) :
    ∃ x, (x = a ∧ x ≠ i ∧ x ≠ j ∧ x ≠ l) ∨ (x ≠ a ∧ x = i ∧ x ≠ j ∧ x ≠ l) ∨
      (x ≠ a ∧ x ≠ i ∧ x = j ∧ x ≠ l) ∨ (x ≠ a ∧ x ≠ i ∧ x ≠ j ∧ x = l) := by
  unfold Paired at h
  by_cases h1 : a = i
  · subst h1
    by_cases hjl : j = l
    · exact absurd (Or.inl ⟨rfl, hjl⟩) h
    · by_cases hja : j = a
      · subst hja
        exact ⟨l, Or.inr (Or.inr (Or.inr ⟨fun e => hjl e.symm, fun e => hjl e.symm,
          fun e => hjl e.symm, rfl⟩))⟩
      · exact ⟨j, Or.inr (Or.inr (Or.inl ⟨hja, hja, rfl, hjl⟩))⟩
  · by_cases h2 : a = j
    · subst h2
      by_cases hil : i = l
      · exact absurd (Or.inr (Or.inl ⟨rfl, hil⟩)) h
      · exact ⟨i, Or.inr (Or.inl ⟨Ne.symm h1, rfl, Ne.symm h1, hil⟩)⟩
    · by_cases h3 : a = l
      · subst h3
        by_cases hij : i = j
        · exact absurd (Or.inr (Or.inr ⟨rfl, hij⟩)) h
        · exact ⟨i, Or.inr (Or.inl ⟨Ne.symm h1, rfl, hij, Ne.symm h1⟩)⟩
      · exact ⟨a, Or.inl ⟨rfl, h1, h2, h3⟩⟩

theorem support_of_sign (h2 : (2 : K) ≠ 0) (hn : 5 ≤ n) {F : Fin n → Fin n → Fin n → Fin n → K}
    (hE : ∀ x y : Fin n, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (sGL x y)) {a i j l : Fin n}
    (h : ¬Paired a i j l) : F a i j l = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_single h
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a, i, j, l}) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨hya, hyi, hyj, hyl⟩ := hy
  have e := hE x y a i j l
  simp only [tw_sGL, sum_diagonal_row, sum_diagonal_col, sgn, Ne.symm hya,
    Ne.symm hyi, Ne.symm hyj, Ne.symm hyl, ↓reduceIte, mul_one] at e
  have hFF : F a i j l = -F a i j l := by
    rcases hx with ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ <;>
      split_ifs at e <;>
      first | (exfalso; subst_vars; tauto) | linear_combination e | linear_combination -e
  have : (2 : K) * F a i j l = 0 := by linear_combination hFF
  exact (mul_eq_zero.1 this).resolve_left h2

/-! ## Signed swaps: the coefficients are constant -/

omit [Field K] [Fact p.Prime] [CharP K p] in
/-- A function of two distinct indices that is unchanged by moving either index is constant. -/
theorem const_two (hn : 3 ≤ n) (f : Fin n → Fin n → K)
    (hsnd : ∀ a b b', a ≠ b → a ≠ b' → f a b' = f a b)
    (hfst : ∀ a a' b, b ≠ a → b ≠ a' → f a' b = f a b) {a b a' b' : Fin n} (hab : a ≠ b)
    (hab' : a' ≠ b') : f a b = f a' b' := by
  by_cases h : b' = a
  · subst h
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {b', a'}) (t := Finset.univ) (by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_le_two) (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [← hsnd b' b c hab (Ne.symm hc.1), ← hfst b' a' c hc.1 hc.2]
    exact hsnd a' b' c hab' (Ne.symm hc.2)
  · rw [← hsnd a b b' hab (Ne.symm h), hfst a a' b' h (Ne.symm hab')]

section Swap

variable {F : Fin n → Fin n → Fin n → Fin n → K}
  (hE : ∀ (x y : Fin n) (hxy : x ≠ y), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (wGL hxy))
include hE

theorem swap_alpha_snd {a b b' : Fin n} (hab : a ≠ b) (hab' : a ≠ b') :
    F a a b' b' = F a a b b := by
  by_cases hbb : b = b'
  · rw [hbb]
  have e := hE b b' hbb a a b' b'
  simpa [tw_wGL, sum_wMat_row hbb, sum_wMat_col hbb, hab, hab', Ne.symm hbb] using e

theorem swap_alpha_fst {a a' b : Fin n} (hba : b ≠ a) (hba' : b ≠ a') :
    F a' a' b b = F a a b b := by
  by_cases haa : a = a'
  · rw [haa]
  have e := hE a a' haa a a' b b
  simpa [tw_wGL, sum_wMat_row haa, sum_wMat_col haa, hba, hba', Ne.symm haa] using e

theorem swap_beta_snd {a b b' : Fin n} (hab : a ≠ b) (hab' : a ≠ b') :
    F a b' a b' = F a b a b := by
  by_cases hbb : b = b'
  · rw [hbb]
  have e := hE b b' hbb a b' a b'
  simpa [tw_wGL, sum_wMat_row hbb, sum_wMat_col hbb, hab, hab', Ne.symm hbb] using e

theorem swap_beta_fst {a a' b : Fin n} (hba : b ≠ a) (hba' : b ≠ a') :
    F a' b a' b = F a b a b := by
  by_cases haa : a = a'
  · rw [haa]
  have e := hE a a' haa a b a' b
  simpa [tw_wGL, sum_wMat_row haa, sum_wMat_col haa, hba, hba', Ne.symm haa] using e

theorem swap_gamma_snd {a b b' : Fin n} (hab : a ≠ b) (hab' : a ≠ b') :
    F a b' b' a = F a b b a := by
  by_cases hbb : b = b'
  · rw [hbb]
  have e := hE b b' hbb a b' b' a
  simpa [tw_wGL, sum_wMat_row hbb, sum_wMat_col hbb, hab, hab', Ne.symm hbb] using e

theorem swap_gamma_fst {a a' b : Fin n} (hba : b ≠ a) (hba' : b ≠ a') :
    F a' b b a' = F a b b a := by
  by_cases haa : a = a'
  · rw [haa]
  have e := hE a a' haa a b b a'
  simpa [tw_wGL, sum_wMat_row haa, sum_wMat_col haa, hba, hba', Ne.symm haa] using e

theorem swap_delta {a b : Fin n} : F b b b b = F a a a a := by
  by_cases hab : a = b
  · rw [hab]
  have e := hE a b hab a b b b
  simpa [tw_wGL, sum_wMat_row hab, sum_wMat_col hab, Ne.symm hab] using e

end Swap

/-! ## The closed form -/

/-- The closed form `α F_A + β F_B + γ F_C + δ' F_Δ` of the coordinates. -/
def model (α β γ δ' : K) (a i j l : Fin n) : K :=
  (if i = a ∧ j = l then α else 0) + (if j = a ∧ i = l then β else 0) +
    (if l = a ∧ i = j then γ else 0) + (if i = a ∧ j = a ∧ l = a then δ' else 0)

/-- **The coordinates of an intertwiner are of the closed form**, with `α, β, γ, δ` read off at
two fixed distinct indices. -/
theorem closed_form (h2 : (2 : K) ≠ 0) (hn : 5 ≤ n) {F : Fin n → Fin n → Fin n → Fin n → K}
    (hS : ∀ x y : Fin n, CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (sGL x y))
    (hW : ∀ (x y : Fin n) (hxy : x ≠ y), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (wGL hxy))
    {x₀ y₀ : Fin n} (h0 : x₀ ≠ y₀) (a i j l : Fin n) :
    F a i j l = model (F x₀ x₀ y₀ y₀) (F x₀ y₀ x₀ y₀) (F x₀ y₀ y₀ x₀)
      (F x₀ x₀ x₀ x₀ - F x₀ x₀ y₀ y₀ - F x₀ y₀ x₀ y₀ - F x₀ y₀ y₀ x₀) a i j l := by
  have hn3 : 3 ≤ n := by omega
  have cα : ∀ {a b}, a ≠ b → F a a b b = F x₀ x₀ y₀ y₀ := fun h =>
    const_two hn3 (fun a b => F a a b b) (fun _ _ _ => swap_alpha_snd hW)
      (fun _ _ _ => swap_alpha_fst hW) h h0
  have cβ : ∀ {a b}, a ≠ b → F a b a b = F x₀ y₀ x₀ y₀ := fun h =>
    const_two hn3 (fun a b => F a b a b) (fun _ _ _ => swap_beta_snd hW)
      (fun _ _ _ => swap_beta_fst hW) h h0
  have cγ : ∀ {a b}, a ≠ b → F a b b a = F x₀ y₀ y₀ x₀ := fun h =>
    const_two hn3 (fun a b => F a b b a) (fun _ _ _ => swap_gamma_snd hW)
      (fun _ _ _ => swap_gamma_fst hW) h h0
  have cδ : ∀ a, F a a a a = F x₀ x₀ x₀ x₀ := fun a => swap_delta hW
  by_cases hP : Paired a i j l
  · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hja : j = i
      · subst hja; simp [model, cδ]
      · simp [model, hja, Ne.symm hja, cα (Ne.symm hja)]
    · by_cases hia : i = j
      · subst hia; simp [model, cδ]
      · simp [model, hia, Ne.symm hia, cβ (Ne.symm hia)]
    · by_cases hia : i = l
      · subst hia; simp [model, cδ]
      · simp [model, hia, cγ (Ne.symm hia)]
  · rw [support_of_sign h2 hn hS hP]
    unfold Paired at hP
    have e1 : ¬(i = a ∧ j = l) := fun h => hP (Or.inl h)
    have e2 : ¬(j = a ∧ i = l) := fun h => hP (Or.inr (Or.inl h))
    have e3 : ¬(l = a ∧ i = j) := fun h => hP (Or.inr (Or.inr h))
    have e4 : ¬(i = a ∧ j = a ∧ l = a) := fun h => hP (Or.inl ⟨h.1, h.2.1.trans h.2.2.symm⟩)
    simp only [model, e1, e2, e3, e4, ↓reduceIte, add_zero]

end GroupIso.W5HomRange
