import GroupIso.Classical.W5HomRange.OCond

/-!
# Coordinates off the orthonormal block

Helper for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

`o_induct`: let `G` be coordinates vanishing on the tuples in `R`. Suppose that for every index
`z ∉ R` and every set `T` of at most four indices there are `x ≠ y` in `R \ T` and an element
whose four frame actions `N_m` are the identity on the rows (columns, for the source) outside
`{x, y, z}`, have row `x` supported on `{x, y, z}` with `N_m(x, z) ≠ 0`, and have source column `z`
supported on `{x, y}` (the reflection in `e_z - s e_x - t e_y`, `s² + t² = Q(e_z)`, which maps
`e_z` into the plane of `e_x, e_y`). If `G` satisfies the equations of these elements at the
tuples with entries in `T ∪ {x}`, then `G = 0`.

Proof: induction on the number of entries outside `R`. For a tuple with an entry `z ∉ R`, use the
equation at the tuple with `z` replaced by `x` in the three target positions: the source side
involves only tuples with fewer entries outside `R`, and the target side is
`Π N_m(x, z) · G(tuple)` plus such tuples.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

section Ind

variable {K : Type} [Field K] {n : ℕ}

/-- The number of entries outside `R`. -/
def muR (R : Finset (Fin n)) (a i j l : Fin n) : ℕ :=
  (if a ∈ R then 0 else 1) + (if i ∈ R then 0 else 1) + (if j ∈ R then 0 else 1) +
    (if l ∈ R then 0 else 1)

theorem sum3_eq_single (G : Fin n → Fin n → Fin n → K) (c₁ c₂ c₃ : Fin n → K) (i j l : Fin n)
    (h : ∀ i'' j'' l'', (i'' ≠ i ∨ j'' ≠ j ∨ l'' ≠ l) →
      c₁ i'' * (c₂ j'' * (c₃ l'' * G i'' j'' l'')) = 0) :
    ∑ i'', c₁ i'' * ∑ j'', c₂ j'' * ∑ l'', c₃ l'' * G i'' j'' l'' =
      c₁ i * (c₂ j * (c₃ l * G i j l)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single l]
      · intro l'' _ hl; exact h i j l'' (Or.inr (Or.inr hl))
      · simp
    · intro j'' _ hj
      exact Finset.sum_eq_zero fun l'' _ => h i j'' l'' (Or.inr (Or.inl hj))
    · simp
  · intro i'' _ hi
    exact Finset.sum_eq_zero fun j'' _ => Finset.sum_eq_zero fun l'' _ => h i'' j'' l'' (Or.inl hi)
  · simp

/-- The test elements for an index `z ∉ R`: their frame actions. -/
structure TestMats (R : Finset (Fin n)) (z x y : Fin n) (N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K) :
    Prop where
  hx : x ∈ R
  hy : y ∈ R
  hxy : x ≠ y
  row_id : ∀ N ∈ [N₁, N₂, N₃], ∀ b, b ≠ x → b ≠ y → b ≠ z → ∀ i'',
    N b i'' = (1 : Matrix (Fin n) (Fin n) K) b i''
  row_x : ∀ N ∈ [N₁, N₂, N₃], ∀ i'', N x i'' ≠ 0 → i'' = x ∨ i'' = y ∨ i'' = z
  row_xz : ∀ N ∈ [N₁, N₂, N₃], N x z ≠ 0
  col_id : ∀ b, b ≠ x → b ≠ y → b ≠ z → ∀ a', N₀ a' b = (1 : Matrix (Fin n) (Fin n) K) a' b
  col_z : ∀ a', N₀ a' z ≠ 0 → a' = x ∨ a' = y

/-- **Vanishing off the orthonormal block.** -/
theorem o_induct (R : Finset (Fin n)) (G : Fin n → Fin n → Fin n → Fin n → K)
    (hR0 : ∀ a i j l, a ∈ R → i ∈ R → j ∈ R → l ∈ R → G a i j l = 0)
    (hT : ∀ z, z ∉ R → ∀ T : Finset (Fin n), T.card ≤ 4 →
      ∃ x y : Fin n, ∃ N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) K, x ∉ T ∧ y ∉ T ∧
        TestMats R z x y N₀ N₁ N₂ N₃ ∧
        ∀ a i j l, a ∈ insert x T → i ∈ insert x T → j ∈ insert x T → l ∈ insert x T →
          CoefAt N₀ N₁ N₂ N₃ G a i j l) :
    ∀ a i j l, G a i j l = 0 := by
  classical
  intro a i j l
  induction hm : muR R a i j l using Nat.strong_induction_on generalizing a i j l with
  | _ m ih =>
  by_cases h0 : a ∈ R ∧ i ∈ R ∧ j ∈ R ∧ l ∈ R
  · exact hR0 a i j l h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  -- an entry outside `R`
  obtain ⟨z, hzR, hz⟩ : ∃ z, z ∉ R ∧ (z = a ∨ z = i ∨ z = j ∨ z = l) := by
    by_cases ha : a ∈ R
    · by_cases hi : i ∈ R
      · by_cases hj : j ∈ R
        · exact ⟨l, fun hl => h0 ⟨ha, hi, hj, hl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨i, hi, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, ha, Or.inl rfl⟩
  obtain ⟨x, y, N₀, N₁, N₂, N₃, hxT, hyT, hM, hC⟩ := hT z hzR {a, i, j, l}
    Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxT hyT
  -- the replaced tuple
  have hfx : ∀ t, (t = a ∨ t = i ∨ t = j ∨ t = l) → t ≠ x := by
    intro t ht htx
    rcases ht with h | h | h | h
    · exact hxT.1 (htx.symm.trans h)
    · exact hxT.2.1 (htx.symm.trans h)
    · exact hxT.2.2.1 (htx.symm.trans h)
    · exact hxT.2.2.2 (htx.symm.trans h)
  have hfy : ∀ t, (t = a ∨ t = i ∨ t = j ∨ t = l) → t ≠ y := by
    intro t ht hty
    rcases ht with h | h | h | h
    · exact hyT.1 (hty.symm.trans h)
    · exact hyT.2.1 (hty.symm.trans h)
    · exact hyT.2.2.1 (hty.symm.trans h)
    · exact hyT.2.2.2 (hty.symm.trans h)
  obtain ⟨i', hi'⟩ : ∃ i', i' = if i = z then x else i := ⟨_, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', j' = if j = z then x else j := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = if l = z then x else l := ⟨_, rfl⟩
  have mem' : ∀ t : Fin n, t = a ∨ t = i ∨ t = j ∨ t = l →
      (if t = z then x else t) ∈ insert x ({a, i, j, l} : Finset (Fin n)) := by
    intro t ht
    split_ifs
    · exact Finset.mem_insert_self _ _
    · rcases ht with rfl | rfl | rfl | rfl <;> simp
  have e := hC a i' j' l' (by simp) (hi' ▸ mem' i (by simp)) (hj' ▸ mem' j (by simp))
    (hl' ▸ mem' l (by simp))
  have hcnt : ∀ t : Fin n, (if t ∈ R then 0 else 1) ≤ 1 := fun t => by split_ifs <;> simp
  have hxR : (if x ∈ R then 0 else 1) = 0 := by simp [hM.hx]
  have hyR : (if y ∈ R then 0 else 1) = 0 := by simp [hM.hy]
  have hzR' : (if z ∈ R then 0 else 1) = 1 := by simp [hzR]
  -- per-position control
  have pos : ∀ (N : Matrix (Fin n) (Fin n) K), N ∈ [N₁, N₂, N₃] → ∀ t,
      (t = a ∨ t = i ∨ t = j ∨ t = l) →
      ∀ t'', N (if t = z then x else t) t'' ≠ 0 →
        t'' = t ∨ (t = z ∧ (t'' = x ∨ t'' = y)) := by
    intro N hN t ht t'' hne
    by_cases htz : t = z
    · rw [ite_eq_left htz] at hne
      rcases hM.row_x N hN t'' hne with h | h | h
      · exact Or.inr ⟨htz, Or.inl h⟩
      · exact Or.inr ⟨htz, Or.inr h⟩
      · exact Or.inl (h.trans htz.symm)
    · rw [ite_eq_right htz] at hne
      rw [hM.row_id N hN t (hfx t ht) (hfy t ht) htz t''] at hne
      by_contra hc
      exact hne (Matrix.one_apply_ne fun h => hc (Or.inl h.symm))
  have cntle : ∀ t t'' : Fin n, (t'' = t ∨ (t = z ∧ (t'' = x ∨ t'' = y))) →
      (if t'' ∈ R then 0 else 1) ≤ (if t ∈ R then 0 else 1) ∧
        (t'' ≠ t → (if t'' ∈ R then 0 else 1) < (if t ∈ R then 0 else 1)) := by
    intro t t'' h
    rcases h with h | ⟨h1, h2 | h2⟩
    · rw [h]; exact ⟨le_rfl, fun h' => absurd rfl h'⟩
    · rw [h2, h1, hxR, hzR']; exact ⟨by omega, fun _ => by omega⟩
    · rw [h2, h1, hyR, hzR']; exact ⟨by omega, fun _ => by omega⟩
  -- the target side
  have hrhs : ∑ i'', N₁ i' i'' * ∑ j'', N₂ j' j'' * ∑ l'', N₃ l' l'' * G a i'' j'' l'' =
      N₁ i' i * (N₂ j' j * (N₃ l' l * G a i j l)) := by
    refine sum3_eq_single (fun i'' j'' l'' => G a i'' j'' l'') _ _ _ i j l
      fun i'' j'' l'' hne => ?_
    by_cases c1 : N₁ i' i'' = 0
    · rw [c1, zero_mul]
    by_cases c2 : N₂ j' j'' = 0
    · rw [c2, zero_mul, mul_zero]
    by_cases c3 : N₃ l' l'' = 0
    · rw [c3, zero_mul, mul_zero, mul_zero]
    have p1 := pos N₁ (by simp) i (by simp) i'' (hi' ▸ c1)
    have p2 := pos N₂ (by simp) j (by simp) j'' (hj' ▸ c2)
    have p3 := pos N₃ (by simp) l (by simp) l'' (hl' ▸ c3)
    obtain ⟨q1, s1⟩ := cntle i i'' p1
    obtain ⟨q2, s2⟩ := cntle j j'' p2
    obtain ⟨q3, s3⟩ := cntle l l'' p3
    have hlt : muR R a i'' j'' l'' < m := by
      rw [← hm]
      unfold muR
      rcases hne with h | h | h
      · have := s1 h; omega
      · have := s2 h; omega
      · have := s3 h; omega
    rw [ih _ hlt a i'' j'' l'' rfl, mul_zero, mul_zero, mul_zero]
  -- the source side vanishes
  have hlhs : ∑ a', N₀ a' a * G a' i' j' l' = 0 := by
    refine Finset.sum_eq_zero fun a' _ => ?_
    by_cases c0 : N₀ a' a = 0
    · rw [c0, zero_mul]
    have q1 := cntle i i' (by
      by_cases h : i = z
      · exact Or.inr ⟨h, Or.inl (by rw [hi', ite_eq_left h])⟩
      · exact Or.inl (by rw [hi', ite_eq_right h]))
    have q2 := cntle j j' (by
      by_cases h : j = z
      · exact Or.inr ⟨h, Or.inl (by rw [hj', ite_eq_left h])⟩
      · exact Or.inl (by rw [hj', ite_eq_right h]))
    have q3 := cntle l l' (by
      by_cases h : l = z
      · exact Or.inr ⟨h, Or.inl (by rw [hl', ite_eq_left h])⟩
      · exact Or.inl (by rw [hl', ite_eq_right h]))
    have hlt : muR R a' i' j' l' < m := by
      rw [← hm]
      unfold muR
      by_cases haz : a = z
      · rw [haz] at c0
        have hza : (if a ∈ R then 0 else 1) = 1 := by rw [haz]; exact hzR'
        rcases hM.col_z a' c0 with h | h
        · have := q1.1; have := q2.1; have := q3.1; rw [h, hxR, hza]; omega
        · have := q1.1; have := q2.1; have := q3.1; rw [h, hyR, hza]; omega
      · have ha' : a' = a := by
          by_contra hc
          rw [hM.col_id a (hfx a (Or.inl rfl)) (hfy a (Or.inl rfl)) haz a',
            Matrix.one_apply_ne hc] at c0
          exact c0 rfl
        rw [ha']
        rcases hz with h | h | h | h
        · exact absurd h.symm haz
        · have := q1.2 (by rw [hi', ite_eq_left h.symm]; exact hfx i (Or.inr (Or.inl rfl)) ∘ Eq.symm)
          have := q2.1; have := q3.1; omega
        · have := q2.2 (by
            rw [hj', ite_eq_left h.symm]; exact hfx j (Or.inr (Or.inr (Or.inl rfl))) ∘ Eq.symm)
          have := q1.1; have := q3.1; omega
        · have := q3.2 (by
            rw [hl', ite_eq_left h.symm]; exact hfx l (Or.inr (Or.inr (Or.inr rfl))) ∘ Eq.symm)
          have := q1.1; have := q2.1; omega
    rw [ih _ hlt a' i' j' l' rfl, mul_zero]
  unfold CoefAt at e
  rw [hlhs, hrhs] at e
  -- the coefficients are nonzero
  have coef : ∀ (N : Matrix (Fin n) (Fin n) K), N ∈ [N₁, N₂, N₃] → ∀ t,
      (t = a ∨ t = i ∨ t = j ∨ t = l) → N (if t = z then x else t) t ≠ 0 := by
    intro N hN t ht
    by_cases htz : t = z
    · rw [ite_eq_left htz, htz]; exact hM.row_xz N hN
    · rw [ite_eq_right htz]
      rw [hM.row_id N hN t (hfx t ht) (hfy t ht) htz t, Matrix.one_apply_eq]
      exact one_ne_zero
  have k1 := hi' ▸ coef N₁ (by simp) i (by simp)
  have k2 := hj' ▸ coef N₂ (by simp) j (by simp)
  have k3 := hl' ▸ coef N₃ (by simp) l (by simp)
  rcases mul_eq_zero.1 e.symm with h | h
  · exact absurd h k1
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h k2
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h k3
  exact h

end Ind

end GroupIso.W5HomRange
