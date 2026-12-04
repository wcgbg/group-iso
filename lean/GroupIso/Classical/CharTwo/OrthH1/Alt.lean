import GroupIso.Classical.CharTwo.QuadCoords

/-!
# `family:orthogonal-h1` in characteristic two: additive equivariant maps

Helpers for `GroupIso.Classical.omegaStab_h1_split` and `omegaStab_h1_nonsplit` (`family:first-cohomology-characteristic-two`). The radical of the parabolic has centre the alternating matrices `B` (zero diagonal,
`Bᵀ = -B`, the parameter module `Λ² E` of `family:orthogonal-h1`) and quotient parametrized by
`Y ∈ Hom(E, Z)` (`family:orthogonal-h1`). The first radical grades of a cocycle normalized on the Levi
are additive maps of these parameters which are equivariant for the transvections of `SL_m(K)`
(`family:orthogonal-h1`: "Lemma family:parabolic-hom permits no radical map to a natural coefficient;
for a tensor coefficient it permits only `Z ↦ a Z` in the top block"). This file computes them
directly from stabilizers of transvections, without dividing by two (the odd-characteristic
versions are in `OddWhole/OrthAlt.lean`, `OrthHom.lean`).

* `IsAlt`: alternating matrices; `alt_decomp`, `alt_zero_of_elem'`, `alt_elem_of_one'`: an
  additive function of alternating matrices is determined by the multiples of the elementary
  matrices `altE a b`, and by one of them if its zero set is closed under transvection congruence.
* Maps of alternating matrices: `alt_inv_zero` (invariant), `alt_hom_Ecols`, `alt_hom_Fcols` (to
  copies of `E`, `E^*`), `alt_hom_EF'` (to `E ⊗ E^*`), `alt_hom_FF'` (to `E^* ⊗ E^*`),
  `alt_hom_EE'` (to `E ⊗ E`: `A ↦ κ A^{[φ₁]}`, `κ = 0` unless the twists agree).
* Maps of `Y ∈ Mat(k × m)` (`Y ↦ Y Tᵀ`): `y_inv_zero` (invariant), `y_hom_EF` (to `E ⊗ E^*`),
  `y_hom_EE` (to `E ⊗ E`); all vanish.

All proved.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth

section Alt

variable {K : Type} [Field K] {m : ℕ}

/-- An alternating matrix: `Aᵀ = -A` and zero diagonal. -/
def IsAlt (A : Matrix (Fin m) (Fin m) K) : Prop := Aᵀ = -A ∧ ∀ i, A i i = 0

theorem isAlt_zero : IsAlt (0 : Matrix (Fin m) (Fin m) K) := ⟨by simp, fun _ => rfl⟩

theorem IsAlt.add {A B : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) (hB : IsAlt B) :
    IsAlt (A + B) :=
  ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], fun i => by simp [hA.2 i, hB.2 i]⟩

theorem IsAlt.neg {A : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) : IsAlt (-A) :=
  ⟨by rw [Matrix.transpose_neg, hA.1], fun i => by simp [hA.2 i]⟩

theorem IsAlt.sub {A B : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) (hB : IsAlt B) :
    IsAlt (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem IsAlt.smul {A : Matrix (Fin m) (Fin m) K} (c : K) (hA : IsAlt A) : IsAlt (c • A) :=
  ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], fun i => by simp [hA.2 i]⟩

theorem isAlt_altE (a b : Fin m) : IsAlt (altE a b : Matrix (Fin m) (Fin m) K) :=
  ⟨altE_transpose a b, fun i => by rw [altE_apply]; split_ifs <;> aesop⟩

theorem isAlt_smul_altE (c : K) (a b : Fin m) : IsAlt (c • altE a b : Matrix (Fin m) (Fin m) K) :=
  (isAlt_altE a b).smul c

theorem isAlt_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) K)
    (h : ∀ i ∈ s, IsAlt (f i)) : IsAlt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlt_zero : IsAlt (0 : Matrix (Fin m) (Fin m) K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An alternating matrix is the sum of `A_ab • altE a b` over `a < b`. -/
theorem alt_decomp {A : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) :
    A = ∑ a, ∑ b, (if a < b then A a b else 0) • (altE a b : Matrix (Fin m) (Fin m) K) := by
  ext p q
  have hqp : A q p = -A p q := by have := congrFun (congrFun hA.1 p) q; simpa using this
  simp only [Matrix.sum_apply, Matrix.smul_apply, altE_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rcases lt_trichotomy p q with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp [hA.2]
  · simp [h, not_lt.2 h.le, hqp]

theorem congr_altE_diag {l : ℕ} (M : Matrix (Fin l) (Fin m) K) (a b : Fin m) (i : Fin l) :
    (M * (altE a b : Matrix (Fin m) (Fin m) K) * Mᵀ) i i = 0 := by
  simp only [Matrix.mul_apply, altE_apply, Matrix.transpose_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Congruence preserves alternating matrices. -/
theorem IsAlt.congr {l : ℕ} {A : Matrix (Fin m) (Fin m) K} (hA : IsAlt A)
    (M : Matrix (Fin l) (Fin m) K) : IsAlt (M * A * Mᵀ) := by
  rw [alt_decomp hA, Matrix.mul_sum, Matrix.sum_mul]
  refine isAlt_sum _ _ fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine isAlt_sum _ _ fun b _ => ⟨?_, fun i => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, smul_altE_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, congr_altE_diag, smul_zero]

theorem IsAlt.map {A : Matrix (Fin m) (Fin m) K} (hA : IsAlt A) (φ : K →+* K) :
    IsAlt (A.map φ) :=
  ⟨by rw [← Matrix.transpose_map, hA.1, Matrix.map_neg _ (map_neg φ)], fun i => by
    simp [hA.2 i]⟩

/-- An additive function of alternating matrices vanishing on the multiples of every elementary
alternating matrix vanishes. -/
theorem alt_zero_of_elem' {W : Type*} [AddCommGroup W] (α : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → α (A + A') = α A + α A')
    (helem : ∀ a b (c : K), α (c • altE a b) = 0) : ∀ A, IsAlt A → α A = 0 := by
  have h0 : α 0 = 0 := by
    have := hadd 0 0 isAlt_zero isAlt_zero; simp only [add_zero] at this
    exact left_eq_add.mp this
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) K),
      (∀ i ∈ s, IsAlt (f i) ∧ α (f i) = 0) → IsAlt (∑ i ∈ s, f i) ∧ α (∑ i ∈ s, f i) = 0 := by
    intro ι s f h
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (⟨isAlt_zero, h0⟩ : IsAlt (0 : Matrix (Fin m) (Fin m) K) ∧ α 0 = 0)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      exact ⟨h1.1.add h2.1, by rw [hadd _ _ h1.1 h2.1, h1.2, h2.2, add_zero]⟩
  intro A hA
  rw [alt_decomp hA]
  exact (hsum _ _ fun a _ => hsum _ _ fun b _ => ⟨isAlt_smul_altE _ a b, helem a b _⟩).2

/-- **Orbit reduction.** An additive function of alternating matrices whose zero set is closed
under congruence by the transvections `1 + E_ij`, and which vanishes on the multiples of one
elementary alternating matrix, vanishes on the multiples of all of them. -/
theorem alt_elem_of_one' {W : Type*} [AddCommGroup W] (α : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → α (A + A') = α A + α A')
    (hT : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A → α A = 0 →
      α (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) = 0)
    {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀) (h01 : ∀ c : K, α (c • altE i₀ j₀) = 0) :
    ∀ a b (c : K), α (c • altE a b) = 0 := by
  have h0 : α 0 = 0 := by
    have := hadd 0 0 isAlt_zero isAlt_zero; simp only [add_zero] at this
    exact left_eq_add.mp this
  have hneg : ∀ A, IsAlt A → α (-A) = -α A := by
    intro A hA
    have := hadd A (-A) hA hA.neg
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hsym : ∀ a b (c : K), α (c • altE a b) = 0 → α (c • altE b a) = 0 := by
    intro a b c h
    rw [altE_swap, smul_neg, hneg _ (isAlt_smul_altE c a b), h, neg_zero]
  have hmove : ∀ a b i (c : K), a ≠ b → α (c • altE a b) = 0 → α (c • altE a i) = 0 := by
    intro a b i c hab h
    by_cases hib : i = b
    · rw [hib]; exact h
    have h1 := hT i b hib _ (isAlt_smul_altE c a b) h
    rw [transvection_altE a b i hab hib c, hadd _ _ (isAlt_smul_altE c a b)
      (isAlt_smul_altE c a i), h, zero_add] at h1
    exact h1
  intro a b c
  have hrow : ∀ x, α (c • altE i₀ x) = 0 := fun x => hmove i₀ j₀ x c hij₀ (h01 c)
  by_cases ha : a = i₀
  · rw [ha]; exact hrow b
  · exact hmove a i₀ b c ha (hsym i₀ a c (hrow a))

/-- `c • altE i₀ j₀ = (-c) • altE j₀ i₀`. -/
theorem smul_altE_swap (c : K) (i₀ j₀ : Fin m) :
    (c • altE i₀ j₀ : Matrix (Fin m) (Fin m) K) = (-c) • altE j₀ i₀ := by
  rw [altE_swap i₀ j₀, smul_neg, neg_smul, neg_neg]

/-- `1 + E_{j₀ i₀}` fixes `c • altE i₀ j₀` under congruence. -/
theorem transvection_fix_altE'' {i₀ j₀ : Fin m} (h : i₀ ≠ j₀) (c : K) :
    transvection j₀ i₀ (1 : K) * (c • altE i₀ j₀) * (transvection j₀ i₀ (1 : K))ᵀ =
      c • altE i₀ j₀ := by
  rw [smul_altE_swap, transvection_fix_altE' h.symm]

theorem fin_i₀_ne_j₀ (hm : 2 ≤ m) : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
  simp [Fin.ext_iff]

/-- An additive function of alternating matrices invariant under transvection congruence vanishes
(`m ≥ 3`). -/
theorem alt_inv_zero {W : Type*} [AddCommGroup W] (hm : 3 ≤ m)
    (α : Matrix (Fin m) (Fin m) K → W)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → α (A + A') = α A + α A')
    (hinv : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      α (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) = α A) :
    ∀ A, IsAlt A → α A = 0 := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  set x : Fin m := ⟨2, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hxj : x ≠ j₀ := by simp [x, j₀, Fin.ext_iff]
  have hix : i₀ ≠ x := by simp [x, i₀, Fin.ext_iff]
  refine alt_zero_of_elem' α hadd (alt_elem_of_one' α hadd
    (fun i j hij A hA h0 => by rw [hinv i j hij A hA, h0]) hix fun c => ?_)
  have h := hinv x j₀ hxj _ (isAlt_smul_altE c i₀ j₀)
  rw [transvection_altE i₀ j₀ x hij hxj c,
    hadd _ _ (isAlt_smul_altE c _ _) (isAlt_smul_altE c _ _)] at h
  exact add_eq_left.mp h

/-- **Additive equivariant maps to copies of `E`.** An additive function `f` of alternating
matrices with values in `m × l` matrices and `f(T A Tᵀ) = T f(A)` for the transvections
`T = 1 + E_ij` vanishes (`m ≥ 2`). -/
theorem alt_hom_Ecols {l : ℕ} (hm : 2 ≤ m) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin l) K)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) * f A) :
    ∀ A, IsAlt A → f A = 0 := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := fin_i₀_ne_j₀ hm
  refine alt_zero_of_elem' f hadd (alt_elem_of_one' f hadd
    (fun i j hij A hA h0 => by rw [heq i j hij A hA, h0, Matrix.mul_zero]) hij fun c => ?_)
  set M := f (c • altE i₀ j₀)
  have hfix : ∀ i j, i ≠ j →
      transvection i j (1 : K) * (c • altE i₀ j₀) * (transvection i j (1 : K))ᵀ =
        c • altE i₀ j₀ → transvection i j (1 : K) * M = M := by
    intro i j hij h
    rw [← heq i j hij _ (isAlt_smul_altE c _ _), h]
  have hrow : ∀ i j, i ≠ j → transvection i j (1 : K) * M = M → ∀ q, M j q = 0 := by
    intro i j hij h q
    have := congrFun (congrFun h i) q
    rw [transvection_mul_apply_same] at this
    simpa using this
  ext p q
  rw [Matrix.zero_apply]
  by_cases hp0 : p = i₀
  · rw [hp0]; exact hrow j₀ i₀ hij.symm (hfix _ _ hij.symm (transvection_fix_altE'' hij c)) q
  · by_cases hp1 : p = j₀
    · rw [hp1]; exact hrow i₀ j₀ hij (hfix _ _ hij (transvection_fix_altE' hij c)) q
    · exact hrow i₀ p (Ne.symm hp0)
        (hfix _ _ (Ne.symm hp0) (transvection_fix_altE (Ne.symm hp0) hp0 hp1 c)) q

/-- **Additive equivariant maps to copies of `E^*`.** An additive function `f` of alternating
matrices with values in `m × l` matrices and `f(T A Tᵀ) = T⁻ᵀ f(A)` for the transvections
`T = 1 + E_ij` vanishes (`m ≥ 5`). -/
theorem alt_hom_Fcols {l : ℕ} (hm : 5 ≤ m) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin l) K)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        (transvection i j (-1 : K))ᵀ * f A) :
    ∀ A, IsAlt A → f A = 0 := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := fin_i₀_ne_j₀ (by omega)
  refine alt_zero_of_elem' f hadd (alt_elem_of_one' f hadd
    (fun i j hij A hA h0 => by rw [heq i j hij A hA, h0, Matrix.mul_zero]) hij fun c => ?_)
  set M := f (c • altE i₀ j₀)
  have hfix : ∀ i j, i ≠ j →
      transvection i j (1 : K) * (c • altE i₀ j₀) * (transvection i j (1 : K))ᵀ =
        c • altE i₀ j₀ → (transvection i j (-1 : K))ᵀ * M = M := by
    intro i j hij h
    rw [← heq i j hij _ (isAlt_smul_altE c _ _), h]
  have hrow : ∀ i j, i ≠ j → (transvection i j (-1 : K))ᵀ * M = M → ∀ q, M i q = 0 := by
    intro i j hij h q
    have := congrFun (congrFun h j) q
    rw [transvection_transpose', transvection_mul_apply_same] at this
    simpa using this
  ext p q
  rw [Matrix.zero_apply]
  by_cases hp0 : p = i₀
  · rw [hp0]; exact hrow i₀ j₀ hij (hfix _ _ hij (transvection_fix_altE' hij c)) q
  · by_cases hp1 : p = j₀
    · rw [hp1]; exact hrow j₀ i₀ hij.symm (hfix _ _ hij.symm (transvection_fix_altE'' hij c)) q
    · obtain ⟨j, hj₀, hj₁, hjp, -⟩ := exists_fifth hm i₀ j₀ p p
      exact hrow p j (Ne.symm hjp) (hfix _ _ (Ne.symm hjp) (transvection_fix_altE (Ne.symm hjp)
        hj₀ hj₁ c)) q

/-- `T (μ • 1) T⁻¹ = μ • 1` for `T = 1 + E_ij`. -/
theorem transvection_conj_scalar {i j : Fin m} (hij : i ≠ j) (μ : K) :
    transvection i j (1 : K) * (μ • (1 : Matrix (Fin m) (Fin m) K)) * transvection i j (-1 : K) =
      μ • 1 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel, Matrix.transvection_zero]

/-- A matrix with zero off-diagonal entries and constant diagonal is scalar. -/
theorem eq_scalar_of_stab {M : Matrix (Fin m) (Fin m) K} (hoff : ∀ p q, p ≠ q → M p q = 0)
    (hdiag : ∀ p q, M p p = M q q) (j : Fin m) : M = M j j • (1 : Matrix (Fin m) (Fin m) K) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [hdiag p j]
  · simp [hoff p q hpq, hpq]

/-- **Additive equivariant maps to `E ⊗ E^*`.** An additive function `f` of alternating matrices
with `f(T A Tᵀ) = T f(A) T⁻¹` for the transvections `T = 1 + E_ij` vanishes (`m ≥ 5`). -/
theorem alt_hom_EF' (hm : 5 ≤ m) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) * f A * transvection i j (-1 : K)) :
    ∀ A, IsAlt A → f A = 0 := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set j₀ : Fin m := ⟨1, by omega⟩
  set x : Fin m := ⟨2, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hxj : x ≠ j₀ := by simp [x, j₀, Fin.ext_iff]
  have hix : i₀ ≠ x := by simp [x, i₀, Fin.ext_iff]
  refine alt_zero_of_elem' f hadd (alt_elem_of_one' f hadd
    (fun i j hij A hA h0 => by rw [heq i j hij A hA, h0]; simp) hix fun c => ?_)
  obtain ⟨hoff, hdiag⟩ := stab_EF hm (i₀ := i₀) (j₀ := j₀) (f (c • altE i₀ j₀))
    fun i j hij hj₀ hj₁ => by
      rw [← heq i j hij _ (isAlt_smul_altE c _ _), transvection_fix_altE hij hj₀ hj₁]
  set μ := f (c • altE i₀ j₀) j₀ j₀
  have hsc : f (c • altE i₀ j₀) = μ • 1 := eq_scalar_of_stab hoff hdiag j₀
  have h := heq x j₀ hxj _ (isAlt_smul_altE c i₀ j₀)
  rw [transvection_altE i₀ j₀ x hij hxj c,
    hadd _ _ (isAlt_smul_altE c _ _) (isAlt_smul_altE c _ _), hsc,
    transvection_conj_scalar hxj] at h
  exact add_eq_left.mp h

/-- **Additive equivariant maps to `E^* ⊗ E^*`.** An additive function `f` of alternating
matrices with `f(T A Tᵀ) = T⁻ᵀ f(A) T⁻¹` for the transvections `T = 1 + E_ij` vanishes
(`m ≥ 5`). -/
theorem alt_hom_FF' (hm : 5 ≤ m) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        (transvection i j (-1 : K))ᵀ * f A * transvection i j (-1 : K)) :
    ∀ A, IsAlt A → f A = 0 := by
  have hij₀ : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine alt_zero_of_elem' f hadd (alt_elem_of_one' f hadd ?_ hij₀ fun c => ?_)
  · intro i j hij A hA h0
    rw [heq i j hij A hA, h0]
    simp
  · refine stab_FF hm (i₀ := ⟨0, by omega⟩) (j₀ := ⟨1, by omega⟩) _ fun i j hij hj₀ hj₁ => ?_
    rw [← heq i j hij _ (isAlt_smul_altE c _ _), transvection_fix_altE hij hj₀ hj₁]

/-- **Additive equivariant maps to `E ⊗ E`.** An additive function `f` of alternating matrices
with `f(T A Tᵀ) = T f(A) Tᵀ` for the transvections `T = 1 + E_ij`, with the torus relations
`hmis` (the stabilizer `diag(s, s⁻¹)` of `altE i₀ j₀`) and `hscale` (`diag(s, …, s⁻¹)`), is
`A ↦ κ A^{[φ₁]}`, and `κ = 0` unless `φ₁ = φ₂` (`m ≥ 5`; any characteristic). -/
theorem alt_hom_EE' (hm : 5 ≤ m) {i₀ j₀ : Fin m} (hij₀ : i₀ ≠ j₀)
    (φ₁ φ₂ : K →+* K) (f : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ A A', IsAlt A → IsAlt A' → f (A + A') = f A + f A')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ A, IsAlt A →
      f (transvection i j (1 : K) * A * (transvection i j (1 : K))ᵀ) =
        transvection i j (1 : K) * f A * (transvection i j (1 : K))ᵀ)
    (hmis : ∀ s c : K, s ≠ 0 →
      f (c • altE i₀ j₀) i₀ j₀ = φ₁ s * f (c • altE i₀ j₀) i₀ j₀ * φ₂ s⁻¹)
    (hscale : ∀ s c : K, s ≠ 0 →
      f ((s * c) • altE i₀ j₀) i₀ j₀ = φ₁ s * f (c • altE i₀ j₀) i₀ j₀) :
    ∃ κ : K, (κ ≠ 0 → ∀ s, φ₁ s = φ₂ s) ∧ ∀ A, IsAlt A → f A = κ • A.map φ₁ := by
  have hm3 : 3 ≤ m := by omega
  have h0 : f 0 = 0 := by
    have := hadd 0 0 isAlt_zero isAlt_zero; simp only [add_zero] at this
    exact left_eq_add.mp this
  have hshape : ∀ c : K, f (c • altE i₀ j₀) = f (c • altE i₀ j₀) i₀ j₀ • altE i₀ j₀ := by
    intro c
    refine stab_EE hm3 hij₀ _ (fun i j hij hj₀ hj₁ => ?_) ?_ ?_
    · rw [← heq i j hij _ (isAlt_smul_altE c _ _), transvection_fix_altE hij hj₀ hj₁]
    · rw [← heq i₀ j₀ hij₀ _ (isAlt_smul_altE c _ _), transvection_fix_altE' hij₀]
    · rw [← heq j₀ i₀ hij₀.symm _ (isAlt_smul_altE c _ _), transvection_fix_altE'' hij₀]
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
  · set G : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K := fun A => f A - κ • A.map φ₁
    have hGadd : ∀ A A', IsAlt A → IsAlt A' → G (A + A') = G A + G A' := by
      intro A A' hA hA'
      simp only [G, hadd A A' hA hA', Matrix.map_add _ (map_add φ₁), smul_add]
      abel
    have hG := alt_zero_of_elem' G hGadd (alt_elem_of_one' G hGadd (fun i j hij A hA hGA => ?_)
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

/-! ## Maps of `Y ∈ Mat(k × m)` -/

section YMaps

variable {K : Type} [Field K] {m k : ℕ}

theorem single_mul_transvection_transpose_of_ne (l : Fin k) {a i j : Fin m} (c : K) (haj : a ≠ j) :
    single l a c * (transvection i j (1 : K))ᵀ = single l a c := by
  rw [transvection_transpose', transvection, Matrix.mul_add, Matrix.mul_one]
  have : single l a c * single j i (1 : K) = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2 <;> first | exact (haj (h1.2.trans h2.1.symm)).elim | simp
  rw [this, add_zero]

theorem single_mul_transvection_transpose_same (l : Fin k) {a i : Fin m} (c : K) :
    single l a c * (transvection i a (1 : K))ᵀ = single l a c + single l i c := by
  rw [transvection_transpose', transvection, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_same, mul_one]

theorem exists_ne_fin (hm : 2 ≤ m) (i : Fin m) : ∃ a : Fin m, a ≠ i := by
  by_cases hi : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩

/-- An additive function vanishing on all single-entry matrices vanishes. -/
theorem y_zero_of_single {W : Type*} [AddCommGroup W] (s : Matrix (Fin k) (Fin m) K → W)
    (hadd : ∀ Y Y', s (Y + Y') = s Y + s Y') (hs : ∀ l a (c : K), s (single l a c) = 0) :
    ∀ Y, s Y = 0 := by
  have h0 : s 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this
    exact left_eq_add.mp this
  have hsum : ∀ {ι : Type} (t : Finset ι) (f : ι → Matrix (Fin k) (Fin m) K),
      (∀ i ∈ t, s (f i) = 0) → s (∑ i ∈ t, f i) = 0 := by
    intro ι t f h
    classical
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, hadd, h a (Finset.mem_insert_self a t),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi), add_zero]
  intro Y
  rw [Matrix.matrix_eq_sum_single Y]
  exact hsum _ _ fun l _ => hsum _ _ fun a _ => hs l a _

/-- An additive function of `Y` invariant under `Y ↦ Y Tᵀ` for the transvections `T = 1 + E_ij`
vanishes (`m ≥ 2`). -/
theorem y_inv_zero {W : Type*} [AddCommGroup W] (hm : 2 ≤ m)
    (s : Matrix (Fin k) (Fin m) K → W) (hadd : ∀ Y Y', s (Y + Y') = s Y + s Y')
    (hinv : ∀ i j : Fin m, i ≠ j → ∀ Y, s (Y * (transvection i j (1 : K))ᵀ) = s Y) :
    ∀ Y, s Y = 0 := by
  refine y_zero_of_single s hadd fun l i c => ?_
  obtain ⟨a, hai⟩ := exists_ne_fin hm i
  have h := hinv i a (Ne.symm hai) (single l a c)
  rw [single_mul_transvection_transpose_same, hadd] at h
  exact add_eq_left.mp h

/-- **Maps of `Y` to `E ⊗ E^*`.** An additive function `χ` of `Y` with
`χ(Y Tᵀ) = T χ(Y) T⁻¹` for the transvections `T = 1 + E_ij` vanishes (`m ≥ 5`). -/
theorem y_hom_EF (hm : 5 ≤ m) (χ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ Y Y', χ (Y + Y') = χ Y + χ Y')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ Y, χ (Y * (transvection i j (1 : K))ᵀ) =
      transvection i j (1 : K) * χ Y * transvection i j (-1 : K)) :
    ∀ Y, χ Y = 0 := by
  -- `χ(c E_la)` is scalar
  have hsc : ∀ l a (c : K), χ (single l a c) = χ (single l a c) a a • 1 := by
    intro l a c
    obtain ⟨hoff, hdiag⟩ := stab_EF hm (i₀ := a) (j₀ := a) (χ (single l a c))
      fun i j hij hja _ => by
        rw [← heq i j hij, single_mul_transvection_transpose_of_ne l c (Ne.symm hja)]
    exact eq_scalar_of_stab hoff hdiag a
  refine y_zero_of_single χ hadd fun l i c => ?_
  obtain ⟨a, hai⟩ := exists_ne_fin (by omega) i
  have h := heq i a (Ne.symm hai) (single l a c)
  rw [single_mul_transvection_transpose_same, hadd, hsc l a c,
    transvection_conj_scalar (Ne.symm hai)] at h
  exact add_eq_left.mp h

/-- **Maps of `Y` to `E ⊗ E`.** An additive function `χ` of `Y` with `χ(Y Tᵀ) = T χ(Y) Tᵀ` for
the transvections `T = 1 + E_ij` vanishes (`m ≥ 3`). -/
theorem y_hom_EE (hm : 3 ≤ m) (χ : Matrix (Fin k) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ Y Y', χ (Y + Y') = χ Y + χ Y')
    (heq : ∀ i j : Fin m, i ≠ j → ∀ Y, χ (Y * (transvection i j (1 : K))ᵀ) =
      transvection i j (1 : K) * χ Y * (transvection i j (1 : K))ᵀ) :
    ∀ Y, χ Y = 0 := by
  -- `χ(c E_la)` is supported on `(a, a)`
  have hsupp : ∀ l a (c : K) p q, (p ≠ a ∨ q ≠ a) → χ (single l a c) p q = 0 := by
    intro l a c p q hpq
    have hfix : ∀ i j, i ≠ j → j ≠ a → transvection i j (1 : K) * χ (single l a c) *
        (transvection i j (1 : K))ᵀ = χ (single l a c) := by
      intro i j hij hja
      rw [← heq i j hij, single_mul_transvection_transpose_of_ne l c (Ne.symm hja)]
    rcases hpq with hp | hq
    · obtain ⟨i, hip, hiq⟩ := exists_third hm p q
      have := congrFun (congrFun (hfix i p hip hp) i) q
      rw [transvection_congr_apply hip] at this
      simp only [ite_true, Ne.symm hiq, ite_false, and_false, add_zero] at this
      linear_combination this
    · obtain ⟨i, hip, hiq⟩ := exists_third hm p q
      have := congrFun (congrFun (hfix i q hiq hq) p) i
      rw [transvection_congr_apply hiq] at this
      simp only [Ne.symm hip, ite_false, ite_true, false_and, add_zero] at this
      linear_combination this
  refine y_zero_of_single χ hadd fun l a c => ?_
  ext p q
  rw [Matrix.zero_apply]
  by_cases hpa : p = a ∧ q = a
  · obtain ⟨hp, hq⟩ := hpa
    rw [hp, hq]
    obtain ⟨i, hip⟩ := exists_ne_fin (by omega) a
    have h := congrFun (congrFun (heq i a hip (single l a c)) i) a
    rw [single_mul_transvection_transpose_same, hadd, Matrix.add_apply,
      transvection_congr_apply hip] at h
    simp only [ite_true, Ne.symm hip, ite_false, and_false, add_zero] at h
    rw [hsupp l a c i a (Or.inl hip), hsupp l i c i a (Or.inr (Ne.symm hip))] at h
    linear_combination -h
  · rw [not_and_or] at hpa
    exact hsupp l a c p q hpa

end YMaps

end GroupIso.Classical.P6bC2OrthH1
