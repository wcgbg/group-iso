import GroupIso.Classical.P6bDerTr.Reflections
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Module

/-!
# An orthogonal basis with both square classes occurring often

Helper for `GroupIso.Classical.orthogonal_frame` (`family:derived-transfer`), step P6 (key `DerTr`).
In odd characteristic a quadratic form with nondegenerate polar form has an orthogonal basis
(Mathlib's `LinearMap.BilinForm.exists_orthogonal_basis`). Two basis vectors whose values `a`,
`μ² a` lie in one square class are replaced by `x v_i + y μ⁻¹ v_j` and `-y v_i + x μ⁻¹ v_j`, with
`x² + y² = t` a non-square (`flip_pair`): both new values are `t a`, in the other class
("every nonzero element is a sum of two squares, so replacing two equal diagonal entries by
entries in the other square class is possible"). This moves the number of square values by `2`,
and the interval `[2r + 1, n - 2r - 1]` contains two consecutive integers (`exists_good`).
-/

namespace GroupIso.Classical.P6bDerTr

open Matrix QuadraticMap Module
open scoped _root_.Classical

variable {K : Type} [Field K] [Fintype K] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}

/-- A spanning family of `n` vectors, orthogonal for the polar form, with nonzero values. -/
structure OrthFam (Q : QuadraticForm K (Fin n → K)) (v : Fin n → Fin n → K) : Prop where
  orth : ∀ i j, i ≠ j → polar Q (v i) (v j) = 0
  span : ⊤ ≤ Submodule.span K (Set.range v)
  ne : ∀ i, Q (v i) ≠ 0

/-- The number of square values `Q(v_i)`. -/
noncomputable def sqCount (Q : QuadraticForm K (Fin n → K)) (v : Fin n → Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => IsSquare (Q (v i))).card

theorem sqCount_add_nsq (v : Fin n → Fin n → K) :
    sqCount Q v + (Finset.univ.filter fun i => ¬IsSquare (Q (v i))).card = n := by
  rw [sqCount, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

omit [Fintype K] in
/-- `Q(α e + β f) = α² Q(e) + β² Q(f) + α β β_Q(e, f)`. -/
theorem map_lin2 (α β : K) (e f : Fin n → K) :
    Q (α • e + β • f) = α * α * Q e + β * β * Q f + α * β * polar Q e f := by
  rw [QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
    polar_smul_right]
  simp only [smul_eq_mul]
  ring

/-- Multiplying by a non-square changes the square class. -/
theorem isSquare_mul_nonsq (hK : ringChar K ≠ 2) {t a : K} (ht : ¬IsSquare t) (ha : a ≠ 0) :
    IsSquare (t * a) ↔ ¬IsSquare a := by
  classical
  have _ := hK
  have ht0 : t ≠ 0 := fun h => ht (h ▸ IsSquare.zero)
  have hχt : quadraticChar K t = -1 := quadraticChar_neg_one_iff_not_isSquare.2 ht
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ht0 ha), map_mul, hχt]
  rcases quadraticChar_dichotomy ha with h | h
  · rw [h]
    exact ⟨fun h' => by norm_num at h',
      fun h' => absurd ((quadraticChar_one_iff_isSquare ha).1 h) h'⟩
  · rw [h]
    exact ⟨fun _ => quadraticChar_neg_one_iff_not_isSquare.1 h, fun _ => by norm_num⟩

/-- Every element of a finite field of odd characteristic is a sum of two squares. -/
theorem exists_sq_add_sq (hK : ringChar K ≠ 2) (t : K) : ∃ x y : K, x * x + y * y = t := by
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C t)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C two_pos t)
    (FiniteField.odd_card_of_char_ne_two hK)
  refine ⟨x, y, ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at h
  linear_combination h

/-- **Flipping a pair** (`family:derived-transfer`). Two vectors `v_i, v_j` of an orthogonal family with
values in one square class are replaced by two vectors with values in the other class, keeping
the family orthogonal and spanning. -/
theorem flip_pair (hK : ringChar K ≠ 2) {v : Fin n → Fin n → K} (hv : OrthFam Q v) {i j : Fin n}
    (hij : i ≠ j) (hcl : IsSquare (Q (v i)) ↔ IsSquare (Q (v j))) :
    ∃ v', OrthFam Q v' ∧ (∀ k, k ≠ i → k ≠ j → v' k = v k) ∧
      (IsSquare (Q (v' i)) ↔ ¬IsSquare (Q (v i))) ∧
      (IsSquare (Q (v' j)) ↔ ¬IsSquare (Q (v i))) := by
  classical
  obtain ⟨μ, hμ, hμv⟩ := exists_mul_self_mul_eq hK (hv.ne i) (hv.ne j) hcl
  set a := Q (v i) with ha_def
  have ha : a ≠ 0 := hv.ne i
  set u := μ⁻¹ • v j with hu_def
  have hQu : Q u = a := by
    rw [hu_def, QuadraticMap.map_smul, smul_eq_mul, ← hμv]
    field_simp
  have hpiu : polar Q (v i) u = 0 := by
    rw [hu_def, polar_smul_right, hv.orth i j hij, smul_zero]
  have hpui : polar Q u (v i) = 0 := by rw [polar_comm]; exact hpiu
  have hpk : ∀ k, k ≠ i → k ≠ j → polar Q (v i) (v k) = 0 ∧ polar Q u (v k) = 0 :=
    fun k hki hkj => ⟨hv.orth i k (Ne.symm hki), by
      rw [hu_def, polar_smul_left, hv.orth j k (Ne.symm hkj), smul_zero]⟩
  obtain ⟨t, ht⟩ := FiniteField.exists_nonsquare hK
  have ht0 : t ≠ 0 := fun h => ht (h ▸ IsSquare.zero)
  obtain ⟨x, y, hxy⟩ := exists_sq_add_sq hK t
  set w1 := x • v i + y • u with hw1
  set w2 := (-y) • v i + x • u with hw2
  have hQw1 : Q w1 = t * a := by
    rw [hw1, map_lin2, hQu, hpiu, ← hxy]; ring
  have hQw2 : Q w2 = t * a := by
    rw [hw2, map_lin2, hQu, hpiu, ← hxy]; ring
  have hp12 : polar Q w1 w2 = 0 := by
    rw [hw1, hw2]
    simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, smul_eq_mul,
      polar_self', hQu, hpiu, hpui]
    ring
  have hpw : ∀ k, k ≠ i → k ≠ j → polar Q w1 (v k) = 0 ∧ polar Q w2 (v k) = 0 :=
    fun k hki hkj => by
      obtain ⟨h1, h2⟩ := hpk k hki hkj
      constructor <;>
      · simp only [hw1, hw2, polar_add_left, polar_smul_left, h1, h2, smul_zero, add_zero]
  set v' := Function.update (Function.update v i w1) j w2 with hv'
  have hv'i : v' i = w1 := by rw [hv', Function.update_of_ne hij, Function.update_self]
  have hv'j : v' j = w2 := by rw [hv', Function.update_self]
  have hv'k : ∀ k, k ≠ i → k ≠ j → v' k = v k := fun k hki hkj => by
    rw [hv', Function.update_of_ne hkj, Function.update_of_ne hki]
  have hcls : IsSquare (t * a) ↔ ¬IsSquare a := isSquare_mul_nonsq hK ht ha
  refine ⟨v', ⟨fun k l hkl => ?_, ?_, fun k => ?_⟩, hv'k, by rw [hv'i, hQw1]; exact hcls,
    by rw [hv'j, hQw2]; exact hcls⟩
  · -- orthogonality
    have key : ∀ k l, k ≠ l → (k = i ∨ k = j) → polar Q (v' k) (v' l) = 0 := by
      intro k l hkl hk
      rcases hk with rfl | rfl
      · by_cases hlj : l = j
        · rw [hlj, hv'i, hv'j]; exact hp12
        · rw [hv'i, hv'k l (Ne.symm hkl) hlj]; exact (hpw l (Ne.symm hkl) hlj).1
      · by_cases hli : l = i
        · rw [hli, hv'i, hv'j, polar_comm]; exact hp12
        · rw [hv'j, hv'k l hli (Ne.symm hkl)]; exact (hpw l hli (Ne.symm hkl)).2
    by_cases hk : k = i ∨ k = j
    · exact key k l hkl hk
    by_cases hl : l = i ∨ l = j
    · rw [polar_comm]; exact key l k (Ne.symm hkl) hl
    push Not at hk hl
    rw [hv'k k hk.1 hk.2, hv'k l hl.1 hl.2]
    exact hv.orth k l hkl
  · -- spanning
    refine le_trans hv.span (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    have hw : ∀ l, v' l ∈ Submodule.span K (Set.range v') := fun l =>
      Submodule.subset_span ⟨l, rfl⟩
    by_cases hki : k = i
    · subst hki
      have e : v k = t⁻¹ • (x • v' k - y • v' j) := by
        rw [hv'i, hv'j, hw1, hw2, ← hxy]
        have : x * x + y * y ≠ 0 := by rw [hxy]; exact ht0
        apply smul_right_injective _ this
        simp only [smul_smul]
        rw [mul_inv_cancel₀ this, one_smul]
        module
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hw k))
        (Submodule.smul_mem _ _ (hw j)))
    by_cases hkj : k = j
    · subst hkj
      have e : v k = μ • t⁻¹ • (y • v' i + x • v' k) := by
        rw [hv'i, hv'j, hw1, hw2, hu_def, ← hxy]
        have : x * x + y * y ≠ 0 := by rw [hxy]; exact ht0
        have hvk : v k = μ • μ⁻¹ • v k := by rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
        conv_lhs => rw [hvk]
        congr 1
        apply smul_right_injective _ this
        simp only [smul_smul]
        rw [mul_inv_cancel₀ this, one_smul]
        module
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hw i)) (Submodule.smul_mem _ _ (hw k))))
    · rw [← hv'k k hki hkj]; exact hw k
  · -- nonzero values
    by_cases hki : k = i
    · rw [hki, hv'i, hQw1]; exact mul_ne_zero ht0 ha
    by_cases hkj : k = j
    · rw [hkj, hv'j, hQw2]; exact mul_ne_zero ht0 ha
    rw [hv'k k hki hkj]; exact hv.ne k

/-- Counting after a flip: two square values become non-squares, or conversely. -/
theorem sqCount_flip {v v' : Fin n → Fin n → K} {i j : Fin n} (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → k ≠ j → v' k = v k) (b : Prop)
    (hi : IsSquare (Q (v i)) ↔ b) (hj : IsSquare (Q (v j)) ↔ b)
    (hi' : IsSquare (Q (v' i)) ↔ ¬b) (hj' : IsSquare (Q (v' j)) ↔ ¬b) :
    (b → sqCount Q v' + 2 = sqCount Q v) ∧ (¬b → sqCount Q v + 2 = sqCount Q v') := by
  classical
  have key : ∀ (w w' : Fin n → Fin n → K), (∀ k, k ≠ i → k ≠ j → w' k = w k) →
      IsSquare (Q (w i)) → IsSquare (Q (w j)) → ¬IsSquare (Q (w' i)) → ¬IsSquare (Q (w' j)) →
      sqCount Q w' + 2 = sqCount Q w := by
    intro w w' hww hwi hwj hwi' hwj'
    have hS : (Finset.univ.filter fun k => IsSquare (Q (w k))) =
        insert i (insert j (Finset.univ.filter fun k => IsSquare (Q (w' k)))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hki : k = i
      · subst hki; simp [hwi]
      by_cases hkj : k = j
      · subst hkj; simp [hwj]
      simp [hki, hkj, hww k hki hkj]
    rw [sqCount, sqCount, hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · simp [hwj']
    · simp [hij, hwi']
  refine ⟨fun hb => key v v' hk (hi.2 hb) (hj.2 hb) (fun h => hi'.1 h hb)
    (fun h => hj'.1 h hb), fun hb => key v' v (fun k hki hkj => (hk k hki hkj).symm)
    (hi'.2 hb) (hj'.2 hb) (fun h => hb (hi.1 h)) (fun h => hb (hj.1 h))⟩

/-- **Both square classes occur more than `2r` times** (`family:derived-transfer`), for `n ≥ 4r + 3`. -/
theorem exists_good (hK : ringChar K ≠ 2) {r : ℕ} (hn : 4 * r + 3 ≤ n)
    {v : Fin n → Fin n → K} (hv : OrthFam Q v) :
    ∃ v', OrthFam Q v' ∧ 2 * r < sqCount Q v' ∧ 2 * r + sqCount Q v' < n := by
  classical
  -- too few squares
  have low : ∀ m, ∀ w, OrthFam Q w → 2 * r + 1 ≤ sqCount Q w + m →
      sqCount Q w + 2 * r + 1 ≤ n →
      ∃ v', OrthFam Q v' ∧ 2 * r < sqCount Q v' ∧ 2 * r + sqCount Q v' < n := by
    intro m
    induction m with
    | zero => intro w hw h1 h2; exact ⟨w, hw, by omega, by omega⟩
    | succ m ih =>
      intro w hw h1 h2
      by_cases hs : 2 * r + 1 ≤ sqCount Q w
      · exact ⟨w, hw, by omega, by omega⟩
      have hN := sqCount_add_nsq (Q := Q) w
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1
        (show 1 < (Finset.univ.filter fun k => ¬IsSquare (Q (w k))).card by omega)
      have hi : IsSquare (Q (w i)) ↔ False := iff_false_intro (Finset.mem_filter.1 hi).2
      have hj : IsSquare (Q (w j)) ↔ False := iff_false_intro (Finset.mem_filter.1 hj).2
      obtain ⟨w', hw', hk, hi', hj'⟩ := flip_pair hK hw hij (by rw [hi, hj])
      have hc := (sqCount_flip hij hk False hi hj (by rw [hi', hi]) (by rw [hj', hi])).2 id
      exact ih w' hw' (by omega) (by omega)
  -- too many squares
  have high : ∀ m, ∀ w, OrthFam Q w → 2 * r + sqCount Q w + 1 ≤ n + m →
      2 * r + 1 ≤ sqCount Q w →
      ∃ v', OrthFam Q v' ∧ 2 * r < sqCount Q v' ∧ 2 * r + sqCount Q v' < n := by
    intro m
    induction m with
    | zero => intro w hw h1 h2; exact ⟨w, hw, by omega, by omega⟩
    | succ m ih =>
      intro w hw h1 h2
      by_cases hs : 2 * r + sqCount Q w < n
      · exact ⟨w, hw, by omega, hs⟩
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1
        (show 1 < (Finset.univ.filter fun k => IsSquare (Q (w k))).card by rw [← sqCount]; omega)
      have hi : IsSquare (Q (w i)) ↔ True := iff_true_intro (Finset.mem_filter.1 hi).2
      have hj : IsSquare (Q (w j)) ↔ True := iff_true_intro (Finset.mem_filter.1 hj).2
      obtain ⟨w', hw', hk, hi', hj'⟩ := flip_pair hK hw hij (by rw [hi, hj])
      have hc := (sqCount_flip hij hk True hi hj (by rw [hi', hi]) (by rw [hj', hi])).1 trivial
      exact ih w' hw' (by omega) (by omega)
  by_cases h : sqCount Q v + 2 * r + 1 ≤ n
  · exact low (2 * r + 1) v hv (by omega) h
  · exact high (sqCount Q v) v hv (by omega) (by omega)

/-- The statement of `GroupIso.Classical.orthogonal_frame` (`family:derived-transfer`). -/
theorem orth_frame {p : ℕ} [CharP K p] (hp : p ≠ 2) {r : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hQ : (polarBilin Q).Nondegenerate) (hn : 4 * r + 3 ≤ n) :
    ∃ P : GL (Fin n) K,
      (∀ i j, i ≠ j → polar Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1)
        ((P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1) = 0) ∧
      2 * r < (Finset.univ.filter fun i =>
        IsSquare (Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1))).card ∧
      2 * r < (Finset.univ.filter fun i =>
        ¬IsSquare (Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1))).card := by
  classical
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  let _ := invertibleOfNonzero h2
  -- an orthogonal basis
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := K) (V := Fin n → K)
    (B := polarBilin Q) ⟨fun x y => polar_comm Q x y⟩
  have hfr : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  set e : Fin n ≃ Fin (finrank K (Fin n → K)) := finCongr hfr.symm
  set v : Fin n → Fin n → K := fun i => w (e i)
  have horth : ∀ i j, i ≠ j → polar Q (v i) (v j) = 0 := fun i j hij =>
    hw (fun h => hij (e.injective h))
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    have : Set.range v = Set.range w := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp [v]⟩
    rw [this, w.span_eq]
  have hne : ∀ k, Q (v k) ≠ 0 := by
    intro k h0
    have hb : ∀ j, polar Q (v k) (v j) = 0 := fun j => by
      by_cases hj : k = j
      · subst hj; rw [polar_self', h0, mul_zero]
      · exact horth k j hj
    have hz : v k = 0 := hQ.1 (v k) fun x => by
      have hx : x ∈ Submodule.span K (Set.range v) := hspan trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hb j
      | zero => exact map_zero _
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [map_smul, hy, smul_zero]
    exact w.ne_zero (e k) hz
  obtain ⟨v', hv', hs1, hs2⟩ := exists_good hK hn ⟨horth, hspan, hne⟩
  -- the matrix with columns `v'`
  have hli : LinearIndependent K v' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hv'.span (by simp)
  set b := Module.Basis.mk hli hv'.span
  set E := Pi.basisFun K (Fin n)
  let P : GL (Fin n) K := ⟨E.toMatrix b, b.toMatrix E, E.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip E⟩
  have hcol : ∀ i, (P : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 = v' i := fun i => by
    ext k
    show (E.toMatrix b *ᵥ Pi.single i 1) k = v' i k
    rw [Matrix.mulVec_single_one]
    simp [E, b, Module.Basis.toMatrix_apply]
  refine ⟨P, fun i j hij => by rw [hcol, hcol]; exact hv'.orth i j hij, ?_, ?_⟩
  · simp only [hcol]; exact hs1
  · simp only [hcol]
    have := sqCount_add_nsq (Q := Q) v'
    rw [sqCount] at hs2 this
    omega

end GroupIso.Classical.P6bDerTr
