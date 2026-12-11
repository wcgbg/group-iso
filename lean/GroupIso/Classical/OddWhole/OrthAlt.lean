import GroupIso.Classical.OddWhole.OrthHom

/-!
# Orthogonal factors: additive equivariant maps on alternating matrices

Helpers for the radical step `std_radical_pair` (`family:odd-whole-hom`: "Its first radical grade is
an additive equivariant map from the parameter module"). The parameter module of the centre
`{u(0, B)}` of the radical is the space of alternating `m × m` matrices `B`, on which `SL_m(K)`
acts by `B ↦ g B gᵀ`. All proved.

* `altE a b = E_ab - E_ba`, the elementary alternating matrices; `alt_zero_of_elem`: an additive
  function of alternating matrices vanishing on the multiples of every `altE a b` vanishes;
  `alt_elem_of_one`: if moreover its zero set is closed under congruence by the transvections
  `1 + E_ij`, it suffices that it vanishes on the multiples of one `altE i₀ j₀`.
* `stab_EE`, `stab_EF`, `stab_FF`: a matrix fixed by the transvections of the stabilizer of
  `c • altE i₀ j₀`, acting on `E ⊗ E` (`M ↦ T M Tᵀ`), `E ⊗ E^*` (`M ↦ T M T⁻¹`) and `E^* ⊗ E^*`
  (`M ↦ T⁻ᵀ M T⁻¹`), is a multiple of `altE i₀ j₀`, scalar, and zero, respectively.
* `altE_mul_eq_zero`: a matrix killed on the left by every `altE a b` vanishes.
-/

namespace GroupIso.Classical.P6Orth

open Matrix

section Alt

variable {K : Type} [Field K] {m : ℕ}

/-- The elementary alternating matrix `E_ab - E_ba`. -/
def altE (a b : Fin m) : Matrix (Fin m) (Fin m) K := single a b 1 - single b a 1

theorem altE_apply (a b p q : Fin m) :
    (altE a b : Matrix (Fin m) (Fin m) K) p q =
      (if p = a ∧ q = b then 1 else 0) - (if p = b ∧ q = a then 1 else 0) := by
  simp only [altE, Matrix.sub_apply, Matrix.single_apply]
  congr 1 <;> split_ifs <;> simp_all

theorem altE_transpose (a b : Fin m) : (altE a b : Matrix (Fin m) (Fin m) K)ᵀ = -altE a b := by
  simp only [altE, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem smul_altE_transpose (c : K) (a b : Fin m) :
    (c • altE a b : Matrix (Fin m) (Fin m) K)ᵀ = -(c • altE a b) := by
  rw [Matrix.transpose_smul, altE_transpose, smul_neg]

theorem altE_swap (a b : Fin m) : (altE b a : Matrix (Fin m) (Fin m) K) = -altE a b := by
  simp only [altE, neg_sub]

theorem altE_self (a : Fin m) : (altE a a : Matrix (Fin m) (Fin m) K) = 0 := by
  simp only [altE, sub_self]

theorem altE_map (f : K →+* K) (a b : Fin m) :
    (altE a b : Matrix (Fin m) (Fin m) K).map f = altE a b := by
  ext p q
  simp only [Matrix.map_apply, altE_apply]
  split_ifs <;> simp

theorem smul_altE_map (f : K →+* K) (c : K) (a b : Fin m) :
    (c • altE a b : Matrix (Fin m) (Fin m) K).map f = f c • altE a b := by
  ext p q
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, altE_apply]
  split_ifs <;> simp

/-- An additive function of alternating matrices vanishing on the multiples of every elementary
alternating matrix vanishes (characteristic not two). -/
theorem alt_zero_of_elem {W : Type*} [AddCommGroup W] (h2 : (2 : K) ≠ 0)
    (α : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → α (A + A') = α A + α A')
    (helem : ∀ a b (c : K), α (c • altE a b) = 0) : ∀ A, Aᵀ = -A → α A = 0 := by
  have h0 : α 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp); simp only [add_zero] at this
    exact left_eq_add.mp this
  intro A hA
  have hdecomp : A = ∑ a, ∑ b, ((2 : K)⁻¹ * A a b) • (altE a b : Matrix (Fin m) (Fin m) K) := by
    ext p q
    have hqp : A q p = -A p q := by
      have := congrFun (congrFun hA p) q; simpa using this
    simp only [altE, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp [ite_and, Finset.sum_ite_eq', hqp]
    rw [← mul_two, mul_comm, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hP : ∀ s t : Finset (Fin m),
      (∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) • (altE a b : Matrix (Fin m) (Fin m) K))ᵀ =
        -(∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) • (altE a b : Matrix (Fin m) (Fin m) K)) ∧
      α (∑ a ∈ s, ∑ b ∈ t, ((2 : K)⁻¹ * A a b) • (altE a b : Matrix (Fin m) (Fin m) K)) = 0 := by
    intro s t
    refine Finset.sum_induction _ (fun B => Bᵀ = -B ∧ α B = 0)
      (fun B B' hB hB' => ⟨by rw [Matrix.transpose_add, hB.1, hB'.1, neg_add],
        by rw [hadd B B' hB.1 hB'.1, hB.2, hB'.2, add_zero]⟩) ⟨by simp, h0⟩ fun a _ => ?_
    refine Finset.sum_induction _ (fun B => Bᵀ = -B ∧ α B = 0)
      (fun B B' hB hB' => ⟨by rw [Matrix.transpose_add, hB.1, hB'.1, neg_add],
        by rw [hadd B B' hB.1 hB'.1, hB.2, hB'.2, add_zero]⟩) ⟨by simp, h0⟩ fun b _ => ?_
    exact ⟨smul_altE_transpose _ a b, helem a b _⟩
  rw [hdecomp]
  exact (hP _ _).2

theorem transvection_transpose' (i j : Fin m) (c : K) :
    (transvection i j c)ᵀ = transvection j i c := by
  simp [transvection, Matrix.transpose_add, Matrix.transpose_single]

/-- Entry formula for `T M Tᵀ`, `T = 1 + E_ij`. -/
theorem transvection_congr_apply {i j : Fin m} (hij : i ≠ j) (M : Matrix (Fin m) (Fin m) K)
    (p q : Fin m) :
    (transvection i j (1 : K) * M * (transvection i j (1 : K))ᵀ) p q =
      M p q + (if p = i then M j q else 0) + (if q = i then M p j else 0) +
        (if p = i ∧ q = i then M j j else 0) := by
  rw [transvection_transpose']
  by_cases hq : q = i
  · subst hq
    rw [mul_transvection_apply_same]
    by_cases hp : p = q
    · subst hp
      rw [transvection_mul_apply_same, transvection_mul_apply_same]
      simp; ring
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp, transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hq]
    by_cases hp : p = i
    · subst hp
      rw [transvection_mul_apply_same]
      simp [hq]
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp, hq]

/-- `(1 + E_ib) (c (E_ab - E_ba)) (1 + E_ib)ᵀ = c (E_ab - E_ba) + c (E_ai - E_ia)`. -/
theorem transvection_altE (a b i : Fin m) (hab : a ≠ b) (hib : i ≠ b) (c : K) :
    transvection i b (1 : K) * (c • altE a b) * (transvection i b (1 : K))ᵀ =
      c • altE a b + c • altE a i := by
  ext p q
  rw [transvection_congr_apply hib]
  simp only [Matrix.add_apply, Matrix.smul_apply, altE_apply, smul_eq_mul]
  by_cases hpa : p = a <;> by_cases hpb : p = b <;> by_cases hpi : p = i <;>
    by_cases hqa : q = a <;> by_cases hqb : q = b <;> by_cases hqi : q = i <;>
    simp_all

/-- If `j ∉ {i₀, j₀}`, then `1 + E_ij` fixes `c • altE i₀ j₀` under congruence. -/
theorem transvection_fix_altE {i₀ j₀ i j : Fin m} (hij : i ≠ j) (hj₀ : j ≠ i₀) (hj₁ : j ≠ j₀)
    (c : K) :
    transvection i j (1 : K) * (c • altE i₀ j₀) * (transvection i j (1 : K))ᵀ = c • altE i₀ j₀ := by
  ext p q
  rw [transvection_congr_apply hij]
  simp only [Matrix.smul_apply, altE_apply, smul_eq_mul]
  simp [hj₀, hj₁]

/-- `1 + E_{i₀ j₀}` fixes `c • altE i₀ j₀` under congruence. -/
theorem transvection_fix_altE' {i₀ j₀ : Fin m} (h : i₀ ≠ j₀) (c : K) :
    transvection i₀ j₀ (1 : K) * (c • altE i₀ j₀) * (transvection i₀ j₀ (1 : K))ᵀ =
      c • altE i₀ j₀ := by
  ext p q
  rw [transvection_congr_apply h]
  simp only [Matrix.smul_apply, altE_apply, smul_eq_mul]
  by_cases hp0 : p = i₀ <;> by_cases hp1 : p = j₀ <;> by_cases hq0 : q = i₀ <;>
    by_cases hq1 : q = j₀ <;> simp_all

/-- **Orbit reduction.** An additive function of alternating matrices whose zero set is closed
under congruence by the transvections `1 + E_ij`, and which vanishes on the multiples of one
elementary alternating matrix, vanishes on the multiples of all of them. -/
theorem alt_elem_of_one {W : Type*} [AddCommGroup W] (α : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → α (A + A') = α A + α A')
    (hT : ∀ i j : Fin m, i ≠ j → ∀ A, Aᵀ = -A → α A = 0 →
      α (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) = 0)
    {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀) (h01 : ∀ c : K, α (c • altE i₀ j₀) = 0) :
    ∀ a b (c : K), α (c • altE a b) = 0 := by
  have h0 : α 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp); simp only [add_zero] at this
    exact left_eq_add.mp this
  have hneg : ∀ A, Aᵀ = -A → α (-A) = -α A := by
    intro A hA
    have := hadd A (-A) hA (by rw [Matrix.transpose_neg, hA])
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  -- symmetry
  have hsym : ∀ a b (c : K), α (c • altE a b) = 0 → α (c • altE b a) = 0 := by
    intro a b c h
    rw [altE_swap, smul_neg, hneg _ (smul_altE_transpose c a b), h, neg_zero]
  -- moving the second index
  have hmove : ∀ a b i (c : K), a ≠ b → α (c • altE a b) = 0 → α (c • altE a i) = 0 := by
    intro a b i c hab h
    by_cases hib : i = b
    · rw [hib]; exact h
    have h1 := hT i b hib _ (smul_altE_transpose c a b) h
    rw [transvection_altE a b i hab hib c, hadd _ _ (smul_altE_transpose c a b)
      (smul_altE_transpose c a i), h, zero_add] at h1
    exact h1
  intro a b c
  -- `(i₀, x)` for every `x`
  have hrow : ∀ x, α (c • altE i₀ x) = 0 := fun x => hmove i₀ j₀ x c hij₀ (h01 c)
  by_cases ha : a = i₀
  · rw [ha]; exact hrow b
  · exact hmove a i₀ b c ha (hsym i₀ a c (hrow a))

/-- Entry formula for `T M T⁻¹`, `T = 1 + E_ij`. -/
theorem transvection_conj_apply {i j : Fin m} (hij : i ≠ j) (M : Matrix (Fin m) (Fin m) K)
    (p q : Fin m) :
    (transvection i j (1 : K) * M * transvection i j (-1 : K)) p q =
      M p q + (if p = i then M j q else 0) - (if q = j then M p i else 0) -
        (if p = i ∧ q = j then M j i else 0) := by
  by_cases hq : q = j
  · subst hq
    rw [mul_transvection_apply_same]
    by_cases hp : p = i
    · subst hp
      rw [transvection_mul_apply_same, transvection_mul_apply_same]
      simp; ring
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp, transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp]; ring
  · rw [mul_transvection_apply_of_ne _ _ _ _ hq]
    by_cases hp : p = i
    · subst hp
      rw [transvection_mul_apply_same]
      simp [hq]
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp, hq]

/-- Entry formula for `T⁻ᵀ M T⁻¹`, `T = 1 + E_ij`. -/
theorem transvection_dual_apply {i j : Fin m} (hij : i ≠ j) (M : Matrix (Fin m) (Fin m) K)
    (p q : Fin m) :
    ((transvection i j (-1 : K))ᵀ * M * transvection i j (-1 : K)) p q =
      M p q - (if p = j then M i q else 0) - (if q = j then M p i else 0) +
        (if p = j ∧ q = j then M i i else 0) := by
  rw [transvection_transpose']
  by_cases hq : q = j
  · subst hq
    rw [mul_transvection_apply_same]
    by_cases hp : p = q
    · subst hp
      rw [transvection_mul_apply_same, transvection_mul_apply_same]
      simp; ring
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp, transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp]; ring
  · rw [mul_transvection_apply_of_ne _ _ _ _ hq]
    by_cases hp : p = j
    · subst hp
      rw [transvection_mul_apply_same]
      simp [hq]; ring
    · rw [transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [hp, hq]

/-- Two indices outside a set of four, for `m ≥ 5`. -/
theorem exists_fifth (hm : 5 ≤ m) (a b c d : Fin m) :
    ∃ x : Fin m, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin m)) ⊆ {a, b, c, d} := fun x _ => by
    by_cases h1 : x = a
    · simp [h1]
    by_cases h2 : x = b
    · simp [h2]
    by_cases h3 : x = c
    · simp [h3]
    simp [h x h1 h2 h3]
  have h1 := Finset.card_le_card this
  have h2 : ({a, b, c, d} : Finset (Fin m)).card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  simp at h1
  omega

/-- **Stabilizer on `E ⊗ E`.** A matrix fixed under `M ↦ T M Tᵀ` by the transvections `T` of the
stabilizer of `altE i₀ j₀` is a multiple of `altE i₀ j₀`. -/
theorem stab_EE (hm : 3 ≤ m) {i₀ j₀ : Fin m} (h : i₀ ≠ j₀) (M : Matrix (Fin m) (Fin m) K)
    (hT : ∀ i j : Fin m, i ≠ j → j ≠ i₀ → j ≠ j₀ →
      transvection i j (1 : K) * M * (transvection i j (1 : K))ᵀ = M)
    (h1 : transvection i₀ j₀ (1 : K) * M * (transvection i₀ j₀ (1 : K))ᵀ = M)
    (h2 : transvection j₀ i₀ (1 : K) * M * (transvection j₀ i₀ (1 : K))ᵀ = M) :
    M = M i₀ j₀ • altE i₀ j₀ := by
  -- rows and columns outside `{i₀, j₀}` vanish
  have hrow : ∀ j q, j ≠ i₀ → j ≠ j₀ → M j q = 0 := by
    intro j q hj₀ hj₁
    obtain ⟨i, hij, hiq⟩ := exists_third hm j q
    have := congrFun (congrFun (hT i j hij hj₀ hj₁) i) q
    rw [transvection_congr_apply hij] at this
    simp only [ite_true, Ne.symm hiq, ite_false, and_false, add_zero] at this
    linear_combination this
  have hcol : ∀ p j, j ≠ i₀ → j ≠ j₀ → M p j = 0 := by
    intro p j hj₀ hj₁
    obtain ⟨i, hij, hip⟩ := exists_third hm j p
    have := congrFun (congrFun (hT i j hij hj₀ hj₁) p) i
    rw [transvection_congr_apply hij] at this
    simp only [Ne.symm hip, ite_false, ite_true, false_and, add_zero] at this
    linear_combination this
  have e1 := congrFun (congrFun h1 i₀) j₀
  rw [transvection_congr_apply h] at e1
  simp only [ite_true, h.symm, ite_false, and_false, add_zero] at e1
  have e2 := congrFun (congrFun h1 i₀) i₀
  rw [transvection_congr_apply h] at e2
  simp only [ite_true, and_self] at e2
  have e3 := congrFun (congrFun h2 j₀) i₀
  rw [transvection_congr_apply h.symm] at e3
  simp only [ite_true, h, ite_false, and_false, add_zero] at e3
  have hjj : M j₀ j₀ = 0 := by linear_combination e1
  have hii : M i₀ i₀ = 0 := by linear_combination e3
  have hji : M j₀ i₀ = -M i₀ j₀ := by linear_combination e2 - hjj
  ext p q
  rw [Matrix.smul_apply, altE_apply, smul_eq_mul]
  by_cases hp : p = i₀ ∨ p = j₀
  · by_cases hq : q = i₀ ∨ q = j₀
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [h, h.symm, hii, hjj, hji]
    · push Not at hq
      rw [hcol p q hq.1 hq.2]
      simp [hq.1, hq.2]
  · push Not at hp
    rw [hrow p q hp.1 hp.2]
    simp [hp.1, hp.2]

/-- **Stabilizer on `E ⊗ E^*`.** A matrix fixed under `M ↦ T M T⁻¹` by the transvections `T` of
the stabilizer of `altE i₀ j₀` is scalar. -/
theorem stab_EF (hm : 5 ≤ m) {i₀ j₀ : Fin m} (M : Matrix (Fin m) (Fin m) K)
    (hT : ∀ i j : Fin m, i ≠ j → j ≠ i₀ → j ≠ j₀ →
      transvection i j (1 : K) * M * transvection i j (-1 : K) = M) :
    (∀ p q, p ≠ q → M p q = 0) ∧ ∀ p q, M p p = M q q := by
  have hoff : ∀ p q, p ≠ q → M p q = 0 := by
    intro p q hpq
    obtain ⟨j, hj₀, hj₁, hjq, -⟩ := exists_fifth hm i₀ j₀ q q
    have := congrFun (congrFun (hT q j (Ne.symm hjq) hj₀ hj₁) p) j
    rw [transvection_conj_apply (Ne.symm hjq)] at this
    simp only [hpq, ite_false, ite_true, false_and, sub_zero, add_zero] at this
    linear_combination -this
  refine ⟨hoff, fun p q => ?_⟩
  obtain ⟨j, hj₀, hj₁, hjp, hjq⟩ := exists_fifth hm i₀ j₀ p q
  have key : ∀ i, i ≠ j → M j j = M i i := by
    intro i hij
    have := congrFun (congrFun (hT i j hij hj₀ hj₁) i) j
    rw [transvection_conj_apply hij] at this
    simp only [ite_true, and_self] at this
    rw [hoff j i (Ne.symm hij)] at this
    linear_combination this
  rw [← key p (Ne.symm hjp), key q (Ne.symm hjq)]

/-- **Stabilizer on `E^* ⊗ E^*`.** A matrix fixed under `M ↦ T⁻ᵀ M T⁻¹` by the transvections `T`
of the stabilizer of `altE i₀ j₀` vanishes. -/
theorem stab_FF (hm : 5 ≤ m) {i₀ j₀ : Fin m} (M : Matrix (Fin m) (Fin m) K)
    (hT : ∀ i j : Fin m, i ≠ j → j ≠ i₀ → j ≠ j₀ →
      (transvection i j (-1 : K))ᵀ * M * transvection i j (-1 : K) = M) : M = 0 := by
  ext p q
  obtain ⟨j, hj₀, hj₁, hjp, hjq⟩ := exists_fifth hm i₀ j₀ p q
  have := congrFun (congrFun (hT p j (Ne.symm hjp) hj₀ hj₁) j) q
  rw [transvection_dual_apply (Ne.symm hjp)] at this
  simp only [ite_true, Ne.symm hjq, ite_false, and_false, add_zero, sub_zero] at this
  simp only [Matrix.zero_apply]
  linear_combination -this

/-- `D (c • altE a b) Dᵀ = (d_a d_b c) • altE a b` for a diagonal `D`. -/
theorem diagonal_altE (d : Fin m → K) (a b : Fin m) (c : K) :
    Matrix.diagonal d * (c • altE a b) * (Matrix.diagonal d)ᵀ = (d a * d b * c) • altE a b := by
  ext p q
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.smul_apply, altE_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨h3, -⟩ := h2; subst h3; simp
  · obtain ⟨rfl, rfl⟩ := h1; ring
  · obtain ⟨rfl, rfl⟩ := h2; ring
  · ring

/-- A matrix killed on the left by every `altE a b` vanishes. -/
theorem altE_mul_eq_zero {l : ℕ} (hm : 2 ≤ m) (M : Matrix (Fin m) (Fin l) K)
    (h : ∀ a b : Fin m, a ≠ b → (altE a b : Matrix (Fin m) (Fin m) K) * M = 0) : M = 0 := by
  ext a q
  obtain ⟨b, hba, -⟩ : ∃ b : Fin m, b ≠ a ∧ b ≠ a := by
    by_cases ha : a.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega, fun h' => by
        simp [Fin.ext_iff] at h'; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega, fun h' => by
        simp [Fin.ext_iff] at h'; omega⟩
  have := congrFun (congrFun (h a b (Ne.symm hba)) b) q
  simp only [altE, Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ hba, Matrix.single_mul_apply_same, one_mul,
    zero_sub, neg_eq_zero] at this
  simpa using this

/-- The transvections `1 + E_ij` have entries `0` and `1`, so ring endomorphisms fix them. -/
theorem transvection_map (f : K →+* K) (i j : Fin m) :
    (transvection i j (1 : K)).map f = transvection i j 1 := by
  ext p q
  simp only [Matrix.map_apply, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

/-- **Additive equivariant maps to `E^* ⊗ E^*`.** An additive function `f` of alternating
matrices with `f(T A Tᵀ) = T⁻ᵀ f(A) T⁻¹` for the transvections `T = 1 + E_ij` vanishes
(`m ≥ 5`, characteristic not two). -/
theorem alt_hom_FF (hm : 5 ≤ m) (h2 : (2 : K) ≠ 0)
    (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, Aᵀ = -A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        (transvection i j (-1 : K))ᵀ * f A * transvection i j (-1 : K)) :
    ∀ A, Aᵀ = -A → f A = 0 := by
  have hij₀ : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine alt_zero_of_elem h2 f hadd (alt_elem_of_one f hadd ?_ hij₀ fun c => ?_)
  · intro i j hij A hA h0
    rw [heq i j hij A hA, h0]
    simp
  · refine stab_FF hm (i₀ := ⟨0, by omega⟩) (j₀ := ⟨1, by omega⟩) _ fun i j hij hj₀ hj₁ => ?_
    rw [← heq i j hij _ (smul_altE_transpose c _ _), transvection_fix_altE hij hj₀ hj₁]

/-- **Additive equivariant maps to `E ⊗ E^*`.** An additive function `f` of alternating matrices
with `f(T A Tᵀ) = T f(A) T⁻¹` for the transvections `T = 1 + E_ij`, whose `(j₀, j₀)` entry on the
multiples of `altE i₀ j₀` is invariant under the scalings `c ↦ s c` (from the torus), vanishes
(`m ≥ 5`, characteristic not two). -/
theorem alt_hom_EF (hm : 5 ≤ m) (h2 : (2 : K) ≠ 0) {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀)
    (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, Aᵀ = -A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) * f A * transvection i j (-1 : K))
    (htorus : ∀ s c : K, s ≠ 0 → f ((s * c) • altE i₀ j₀) j₀ j₀ = f (c • altE i₀ j₀) j₀ j₀) :
    ∀ A, Aᵀ = -A → f A = 0 := by
  refine alt_zero_of_elem h2 f hadd (alt_elem_of_one f hadd ?_ hij₀ fun c => ?_)
  · intro i j hij A hA h0
    rw [heq i j hij A hA, h0]
    simp
  · obtain ⟨hoff, hdiag⟩ := stab_EF hm (i₀ := i₀) (j₀ := j₀) (f (c • altE i₀ j₀))
      fun i j hij hj₀ hj₁ => by
        rw [← heq i j hij _ (smul_altE_transpose c _ _), transvection_fix_altE hij hj₀ hj₁]
    have hν : f (c • altE i₀ j₀) j₀ j₀ = 0 := by
      have e1 := htorus 2 c h2
      have e2 : f ((2 * c) • altE i₀ j₀) = f (c • altE i₀ j₀) + f (c • altE i₀ j₀) := by
        rw [← hadd _ _ (smul_altE_transpose c _ _) (smul_altE_transpose c _ _), ← add_smul,
          two_mul]
      rw [e2, Matrix.add_apply] at e1
      linear_combination e1
    ext p q
    by_cases hpq : p = q
    · subst hpq; rw [hdiag p j₀, hν]; rfl
    · exact hoff p q hpq

/-- **Additive equivariant maps to `E ⊗ E`.** An additive function `f` of alternating matrices
with `f(T A Tᵀ) = T f(A) Tᵀ` for the transvections `T = 1 + E_ij`, with the torus relations
`hmis` (the stabilizer `diag(s, s⁻¹)` of `altE i₀ j₀`) and `hscale` (`diag(s, …, s⁻¹)`), is
`A ↦ κ A^{[φ₁]}`, and `κ = 0` unless `φ₁ = φ₂` (`m ≥ 5`, characteristic not two). -/
theorem alt_hom_EE (hm : 5 ≤ m) (h2 : (2 : K) ≠ 0) {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀)
    (φ₁ φ₂ : K →+* K) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, Aᵀ = -A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) * f A * (transvection i j (1 : K))ᵀ)
    (hmis : ∀ s c : K, s ≠ 0 →
      f (c • altE i₀ j₀) i₀ j₀ = φ₁ s * f (c • altE i₀ j₀) i₀ j₀ * φ₂ s⁻¹)
    (hscale : ∀ s c : K, s ≠ 0 →
      f ((s * c) • altE i₀ j₀) i₀ j₀ = φ₁ s * f (c • altE i₀ j₀) i₀ j₀) :
    ∃ κ : K, (κ ≠ 0 → ∀ s, φ₁ s = φ₂ s) ∧ ∀ A, Aᵀ = -A → f A = κ • A.map φ₁ := by
  have hm3 : 3 ≤ m := by omega
  have h0 : f 0 = 0 := by
    have := hadd 0 0 (by simp) (by simp); simp only [add_zero] at this
    exact left_eq_add.mp this
  -- the shape on the multiples of `altE i₀ j₀`
  have hshape : ∀ c : K, f (c • altE i₀ j₀) = f (c • altE i₀ j₀) i₀ j₀ • altE i₀ j₀ := by
    intro c
    refine stab_EE hm3 hij₀ _ (fun i j hij hj₀ hj₁ => ?_) ?_ ?_
    · rw [← heq i j hij _ (smul_altE_transpose c _ _), transvection_fix_altE hij hj₀ hj₁]
    · rw [← heq i₀ j₀ hij₀ _ (smul_altE_transpose c _ _), transvection_fix_altE' hij₀]
    · have e : (c • altE i₀ j₀ : Matrix (Fin m) (Fin m) K) = (-c) • altE j₀ i₀ := by
        rw [altE_swap i₀ j₀, smul_neg, neg_smul, neg_neg]
      rw [← heq j₀ i₀ hij₀.symm _ (smul_altE_transpose c _ _), e,
        transvection_fix_altE' hij₀.symm]
  set κ := f ((1 : K) • altE i₀ j₀) i₀ j₀ with hκ
  have hval : ∀ c : K, f (c • altE i₀ j₀) i₀ j₀ = φ₁ c * κ := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [h0]
    · have := hscale c 1 hc
      rw [mul_one] at this
      exact this
  refine ⟨κ, fun hκ0 s => ?_, ?_⟩
  · by_cases hs : s = 0
    · subst hs; simp
    · have e := hmis s 1 hs
      rw [← hκ, map_inv₀] at e
      have hφ2 : φ₂ s ≠ 0 := (map_ne_zero φ₂).2 hs
      have e' : κ * φ₂ s = φ₁ s * κ := by
        calc κ * φ₂ s = φ₁ s * κ * (φ₂ s)⁻¹ * φ₂ s := by rw [← e]
          _ = φ₁ s * κ := by rw [mul_assoc _ (φ₂ s)⁻¹, inv_mul_cancel₀ hφ2, mul_one]
      have : κ * (φ₂ s - φ₁ s) = 0 := by linear_combination e'
      rcases mul_eq_zero.1 this with h | h
      · exact (hκ0 h).elim
      · exact (sub_eq_zero.1 h).symm
  · -- `G(A) = f(A) - κ A^{[φ₁]}` vanishes
    set G : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K := fun A => f A - κ • A.map φ₁
    have hGadd : ∀ A A', Aᵀ = -A → A'ᵀ = -A' → G (A + A') = G A + G A' := by
      intro A A' hA hA'
      simp only [G, hadd A A' hA hA', Matrix.map_add _ (map_add φ₁), smul_add]
      abel
    have hG := alt_zero_of_elem h2 G hGadd (alt_elem_of_one G hGadd (fun i j hij A hA hGA => ?_)
      hij₀ fun c => ?_)
    · intro A hA
      have := hG A hA
      simp only [G, sub_eq_zero] at this
      exact this
    · have hfA : f A = κ • A.map φ₁ := sub_eq_zero.1 hGA
      simp only [G]
      rw [heq i j hij A hA, hfA, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        transvection_map, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    · simp only [G]
      rw [hshape c, hval c, smul_altE_map, smul_smul, mul_comm, sub_self]

end Alt

end GroupIso.Classical.P6Orth
