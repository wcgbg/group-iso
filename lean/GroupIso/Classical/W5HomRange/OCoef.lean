import GroupIso.Classical.W5HomRange.OReflect

/-!
# The coordinate equations of reflections, orthogonal case

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

The coordinates `F` of a map written in the module frames satisfy the equation `RE u` of the
reflection in `u` (twisted by `f_m` on the four modules) at every tuple avoiding two fresh indices
`p, q` of the orthonormal block `R` (`w = 1` on `R`), which carry the correcting reflection
(`OrthEqs`). From this:

* `sign_eq`: the reflection in `e_x`, `x ∈ R`, is the sign at `x`;
* `swap_eq`: the reflection in `e_x - e_y`, `x, y ∈ R`, swaps `x` and `y`;
* `closed_form_R`: hence, on tuples in `R`, `F = model α β γ δ'` (the special linear closed form).
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical

section Defs

variable {K : Type} [Field K] {n : ℕ}

/-- The equation of the reflection in `u`, twisted by `f_m` on the four modules. -/
def RE (w : Fin n → K) (f₀ f₁ f₂ f₃ : K →+* K) (F : Fin n → Fin n → Fin n → Fin n → K)
    (u : Fin n → K) (a i j l : Fin n) : Prop :=
  CoefAt (reflM (fun k => f₀ (w k)) (fun k => f₀ (u k)))
    (reflM (fun k => f₁ (w k)) (fun k => f₁ (u k)))
    (reflM (fun k => f₂ (w k)) (fun k => f₂ (u k)))
    (reflM (fun k => f₃ (w k)) (fun k => f₃ (u k))) F a i j l

/-- The reflection equations at tuples avoiding two fresh indices of `R`. -/
def OrthEqs (w : Fin n → K) (R : Finset (Fin n)) (f₀ f₁ f₂ f₃ : K →+* K)
    (F : Fin n → Fin n → Fin n → Fin n → K) : Prop :=
  ∀ (u : Fin n → K) (p q : Fin n), Qw w u ≠ 0 → p ∈ R → q ∈ R → p ≠ q → u p = 0 → u q = 0 →
    ∀ a i j l, a ≠ p → a ≠ q → i ≠ p → i ≠ q → j ≠ p → j ≠ q → l ≠ p → l ≠ q →
      RE w f₀ f₁ f₂ f₃ F u a i j l

theorem exists_fresh2 (R T : Finset (Fin n)) (h : T.card + 2 ≤ R.card) :
    ∃ p q, p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ p ∉ T ∧ q ∉ T := by
  have h1 : 1 < (R \ T).card := by
    have := Finset.le_card_sdiff T R
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
  simp only [Finset.mem_sdiff] at hp hq
  exact ⟨p, q, hp.1, hq.1, hpq, hp.2, hq.2⟩

theorem comp_single (f : K →+* K) (x : Fin n) (c : K) :
    (fun k => f ((Pi.single x c : Fin n → K) k)) = Pi.single x (f c) := by
  ext k; simp only [Pi.single_apply]; split_ifs <;> simp

end Defs

section Eqs

variable {K : Type} [Field K] {n : ℕ} {w : Fin n → K} {R : Finset (Fin n)}
  {f₀ f₁ f₂ f₃ : K →+* K} {F : Fin n → Fin n → Fin n → Fin n → K}

/-- The sign `-1` at `x`. -/
def sgnAt (x i : Fin n) : K := if i = x then -1 else 1

theorem sum_reflM_single_row (w' : Fin n → K) (x : Fin n) (hx : w' x ≠ 0) (g : Fin n → K)
    (i : Fin n) : ∑ i', reflM w' (Pi.single x 1) i i' * g i' = sgnAt x i * g i := by
  rw [sum_reflM_row]
  have hQ : Qw w' (Pi.single x (1 : K)) = w' x := by
    simp [Qw, Pi.single_apply]
  rw [hQ]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sgnAt]
  split_ifs with h
  · subst h; field_simp; ring
  · ring

theorem sum_reflM_single_col (w' : Fin n → K) (x : Fin n) (hx : w' x ≠ 0) (g : Fin n → K)
    (a : Fin n) : ∑ a', reflM w' (Pi.single x 1) a' a * g a' = sgnAt x a * g a := by
  rw [sum_reflM_col]
  have hQ : Qw w' (Pi.single x (1 : K)) = w' x := by
    simp [Qw, Pi.single_apply]
  rw [hQ]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sgnAt]
  split_ifs with h
  · subst h; field_simp; ring
  · ring

/-- **Signs.** -/
theorem sign_eq (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1) (hR : 7 ≤ R.card)
    {x : Fin n} (hx : x ∈ R) (a i j l : Fin n) :
    sgnAt x a * F a i j l = sgnAt x i * (sgnAt x j * (sgnAt x l * F a i j l)) := by
  classical
  obtain ⟨p, q, hp, hq, hpq, hpT, hqT⟩ := exists_fresh2 R {a, i, j, l, x} (by
    have := Finset.card_le_card (s := {a, i, j, l, x}) (t := {a, i, j, l, x}) le_rfl
    have h5 : ({a, i, j, l, x} : Finset (Fin n)).card ≤ 5 := Finset.card_le_five
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpT hqT
  have hu : Qw w (Pi.single x (1 : K)) ≠ 0 := by
    simp [Qw, Pi.single_apply, hw x hx]
  have e := hE _ p q hu hp hq hpq (by simp [Ne.symm hpT.2.2.2.2])
    (by simp [Ne.symm hqT.2.2.2.2]) a i j l (Ne.symm hpT.1) (Ne.symm hqT.1)
    (Ne.symm hpT.2.1) (Ne.symm hqT.2.1) (Ne.symm hpT.2.2.1) (Ne.symm hqT.2.2.1)
    (Ne.symm hpT.2.2.2.1) (Ne.symm hqT.2.2.2.1)
  have hw' : ∀ f : K →+* K, f (w x) ≠ 0 := fun f => by rw [hw x hx, map_one]; exact one_ne_zero
  unfold RE CoefAt at e
  simp only [comp_single, map_one] at e
  rw [sum_reflM_single_col (fun k => f₀ (w k)) x (hw' f₀)] at e
  simp only [sum_reflM_single_row (fun k => f₁ (w k)) x (hw' f₁),
    sum_reflM_single_row (fun k => f₂ (w k)) x (hw' f₂),
    sum_reflM_single_row (fun k => f₃ (w k)) x (hw' f₃)] at e
  exact e

/-- The swap of `x` and `y`. -/
def swp (x y i : Fin n) : Fin n := if i = x then y else if i = y then x else i

theorem sum_reflM_swap_row (w' : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (hx : w' x = 1)
    (hy : w' y = 1) (h2 : (2 : K) ≠ 0) (g : Fin n → K) (i : Fin n) :
    ∑ i', reflM w' (Pi.single x 1 + Pi.single y (-1)) i i' * g i' = g (swp x y i) := by
  rw [sum_reflM_row]
  have hQ : Qw w' (Pi.single x (1 : K) + Pi.single y (-1)) = 2 := by
    simp only [Qw, Pi.add_apply, Pi.single_apply]
    rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hxy, Ne.symm hxy, hx, hy]; norm_num
  rw [hQ]
  have hs : ∑ i', w' i' * (Pi.single x (1 : K) + Pi.single y (-1) : Fin n → K) i' * g i' =
      g x - g y := by
    simp only [Pi.add_apply, Pi.single_apply]
    rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hxy, Ne.symm hxy, hx, hy]; ring
  rw [hs]
  simp only [swp, Pi.add_apply, Pi.single_apply]
  split_ifs with h1 h2' <;> subst_vars <;> first | (exfalso; tauto) | (field_simp; ring)

theorem sum_reflM_swap_col (w' : Fin n → K) {x y : Fin n} (hxy : x ≠ y) (hx : w' x = 1)
    (hy : w' y = 1) (h2 : (2 : K) ≠ 0) (g : Fin n → K) (a : Fin n) :
    ∑ a', reflM w' (Pi.single x 1 + Pi.single y (-1)) a' a * g a' = g (swp x y a) := by
  rw [sum_reflM_col]
  have hQ : Qw w' (Pi.single x (1 : K) + Pi.single y (-1)) = 2 := by
    simp only [Qw, Pi.add_apply, Pi.single_apply]
    rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hxy, Ne.symm hxy, hx, hy]; norm_num
  rw [hQ]
  have hs : ∑ a', (Pi.single x (1 : K) + Pi.single y (-1) : Fin n → K) a' * g a' = g x - g y := by
    simp only [Pi.add_apply, Pi.single_apply]
    rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hxy, Ne.symm hxy]; ring
  rw [hs]
  simp only [swp, Pi.add_apply, Pi.single_apply]
  by_cases h1 : a = x
  · subst h1; simp [hx, hxy]; field_simp; ring
  · by_cases h3 : a = y
    · subst h3; simp [hy, h1]; field_simp; ring
    · simp [h1, h3]

theorem comp_single2 (f : K →+* K) (x y : Fin n) (c d : K) :
    (fun k => f ((Pi.single x c + Pi.single y d : Fin n → K) k)) =
      Pi.single x (f c) + Pi.single y (f d) := by
  ext k; simp only [Pi.add_apply, Pi.single_apply, map_add]; split_ifs <;> simp

/-- **Swaps.** -/
theorem swap_eq (hE : OrthEqs w R f₀ f₁ f₂ f₃ F) (hw : ∀ i ∈ R, w i = 1) (hR : 8 ≤ R.card)
    (h2 : (2 : K) ≠ 0) {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) (a i j l : Fin n) :
    F (swp x y a) i j l = F a (swp x y i) (swp x y j) (swp x y l) := by
  classical
  obtain ⟨p, q, hp, hq, hpq, hpT, hqT⟩ := exists_fresh2 R {a, i, j, l, x, y} (by
    have h6 : ({a, i, j, l, x, y} : Finset (Fin n)).card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_le_five (a := i) (b := j) (c := l) (d := x) (e := y)
      omega
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpT hqT
  have hu : Qw w (Pi.single x (1 : K) + Pi.single y (-1)) ≠ 0 := by
    simp only [Qw, Pi.add_apply, Pi.single_apply]
    rw [Finset.sum_eq_add x y hxy (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hxy, Ne.symm hxy, hw x hx, hw y hy]
    intro h; apply h2; linear_combination h
  have e := hE _ p q hu hp hq hpq
    (by simp [Ne.symm hpT.2.2.2.2.1, Ne.symm hpT.2.2.2.2.2])
    (by simp [Ne.symm hqT.2.2.2.2.1, Ne.symm hqT.2.2.2.2.2]) a i j l
    (Ne.symm hpT.1) (Ne.symm hqT.1) (Ne.symm hpT.2.1) (Ne.symm hqT.2.1) (Ne.symm hpT.2.2.1)
    (Ne.symm hqT.2.2.1) (Ne.symm hpT.2.2.2.1) (Ne.symm hqT.2.2.2.1)
  have hwx : ∀ f : K →+* K, f (w x) = 1 := fun f => by rw [hw x hx, map_one]
  have hwy : ∀ f : K →+* K, f (w y) = 1 := fun f => by rw [hw y hy, map_one]
  unfold RE CoefAt at e
  simp only [comp_single2, map_one, map_neg] at e
  rw [sum_reflM_swap_col (fun k => f₀ (w k)) hxy (hwx f₀) (hwy f₀) h2] at e
  simp only [sum_reflM_swap_row (fun k => f₁ (w k)) hxy (hwx f₁) (hwy f₁) h2,
    sum_reflM_swap_row (fun k => f₂ (w k)) hxy (hwx f₂) (hwy f₂) h2,
    sum_reflM_swap_row (fun k => f₃ (w k)) hxy (hwx f₃) (hwy f₃) h2] at e
  exact e

end Eqs

section Closed

variable {K : Type} [Field K] {n : ℕ} {R : Finset (Fin n)}
  {F : Fin n → Fin n → Fin n → Fin n → K}

theorem swp_left {x y : Fin n} : swp x y x = y := by simp [swp]
theorem swp_right {x y : Fin n} : swp x y y = x := by
  unfold swp; split_ifs with h <;> simp_all
theorem swp_other {x y i : Fin n} (hx : i ≠ x) (hy : i ≠ y) : swp x y i = i := by
  simp [swp, hx, hy]

/-- Non-paired tuples in `R` vanish (signs at a single index). -/
theorem support_R (h2 : (2 : K) ≠ 0)
    (hS : ∀ x ∈ R, ∀ a i j l,
      sgnAt x a * F a i j l = sgnAt x i * (sgnAt x j * (sgnAt x l * F a i j l)))
    {a i j l : Fin n} (ha : a ∈ R) (hi : i ∈ R) (hj : j ∈ R) (hl : l ∈ R)
    (h : ¬Paired a i j l) : F a i j l = 0 := by
  obtain ⟨x, hx⟩ := exists_single h
  have hxR : x ∈ R := by
    rcases hx with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, rfl⟩ <;> assumption
  have e := hS x hxR a i j l
  have hFF : F a i j l = -F a i j l := by
    simp only [sgnAt] at e
    rcases hx with ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩ <;>
      split_ifs at e <;>
      first | (exfalso; subst_vars; tauto) | linear_combination e | linear_combination -e
  have : (2 : K) * F a i j l = 0 := by linear_combination hFF
  exact (mul_eq_zero.1 this).resolve_left h2

omit [Field K] in
/-- Swap invariance of a tuple not containing the swapped indices' images. -/
theorem swap_inv
    (hW : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ a i j l,
      F (swp x y a) i j l = F a (swp x y i) (swp x y j) (swp x y l)) :
    ∀ x ∈ R, ∀ y ∈ R, ∀ a i j l, F (swp x y a) (swp x y i) (swp x y j) (swp x y l) =
      F a i j l := by
  intro x hx y hy a i j l
  by_cases hxy : x = y
  · subst hxy; simp only [swp]; split_ifs <;> simp_all
  have hinv : ∀ t, swp x y (swp x y t) = t := fun t => by
    unfold swp; split_ifs <;> simp_all
  have := hW x hx y hy hxy (swp x y a) i j l
  rw [hinv] at this
  rw [this]

/-- **The closed form on `R`.** -/
theorem closed_form_R (h2 : (2 : K) ≠ 0) (_hR : 3 ≤ R.card)
    (hS : ∀ x ∈ R, ∀ a i j l,
      sgnAt x a * F a i j l = sgnAt x i * (sgnAt x j * (sgnAt x l * F a i j l)))
    (hW : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ a i j l,
      F (swp x y a) i j l = F a (swp x y i) (swp x y j) (swp x y l))
    {x₀ y₀ : Fin n} (hx₀ : x₀ ∈ R) (hy₀ : y₀ ∈ R) (h0 : x₀ ≠ y₀) {a i j l : Fin n}
    (ha : a ∈ R) (hi : i ∈ R) (hj : j ∈ R) (hl : l ∈ R) :
    F a i j l = model (F x₀ x₀ y₀ y₀) (F x₀ y₀ x₀ y₀) (F x₀ y₀ y₀ x₀)
      (F x₀ x₀ x₀ x₀ - F x₀ x₀ y₀ y₀ - F x₀ y₀ x₀ y₀ - F x₀ y₀ y₀ x₀) a i j l := by
  have hI := swap_inv hW
  -- constancy on `R` of a function of two distinct indices invariant under swaps
  have const2 : ∀ g : Fin n → Fin n → K,
      (∀ x ∈ R, ∀ y ∈ R, ∀ a b, g (swp x y a) (swp x y b) = g a b) →
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → g a b = g x₀ y₀ := by
    intro g hg a ha b hb hab
    -- move `a` to `x₀`, then `b` to `y₀`
    have step1 : g a b = g x₀ (swp a x₀ b) := by
      rw [← hg a ha x₀ hx₀ a b, swp_left]
    by_cases hbx : b = x₀
    · -- `b = x₀`: first move `a` to `y₀`
      subst hbx
      have e1 : g a b = g y₀ (swp a y₀ b) := by rw [← hg a ha y₀ hy₀ a b, swp_left]
      have hb' : swp a y₀ b = b := by
        by_cases hby : b = y₀
        · exact absurd hby h0
        · exact swp_other (Ne.symm hab) hby
      rw [e1, hb']
      -- now `g y₀ x₀ = g x₀ y₀` via the swap of `x₀, y₀`
      have := hg b hx₀ y₀ hy₀ y₀ b
      rw [swp_left, swp_right] at this
      exact this.symm
    · have hb1 : swp a x₀ b = b := swp_other (Ne.symm hab) hbx
      rw [step1, hb1]
      by_cases hby : b = y₀
      · rw [hby]
      · have := hg b hb y₀ hy₀ x₀ b
        rw [swp_left, swp_other (Ne.symm hbx) (fun h => h0 h)] at this
        exact this.symm
  have cα := const2 (fun a b => F a a b b) (fun x hx y hy a b => hI x hx y hy a a b b)
  have cβ := const2 (fun a b => F a b a b) (fun x hx y hy a b => hI x hx y hy a b a b)
  have cγ := const2 (fun a b => F a b b a) (fun x hx y hy a b => hI x hx y hy a b b a)
  have cδ : ∀ a ∈ R, F a a a a = F x₀ x₀ x₀ x₀ := fun a ha => by
    have := hI a ha x₀ hx₀ a a a a
    rw [swp_left] at this
    exact this.symm
  by_cases hP : Paired a i j l
  · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hja : j = i
      · subst hja; simp [model, cδ _ ha]
      · simp [model, hja, Ne.symm hja, cα i ha j hj (Ne.symm hja)]
    · by_cases hia : i = j
      · subst hia; simp [model, cδ _ ha]
      · simp [model, hia, Ne.symm hia, cβ j ha i hi (Ne.symm hia)]
    · by_cases hia : i = l
      · subst hia; simp [model, cδ _ ha]
      · simp [model, hia, cγ l ha i hi (Ne.symm hia)]
  · rw [support_R h2 hS ha hi hj hl hP]
    unfold Paired at hP
    have e1 : ¬(i = a ∧ j = l) := fun h => hP (Or.inl h)
    have e2 : ¬(j = a ∧ i = l) := fun h => hP (Or.inr (Or.inl h))
    have e3 : ¬(l = a ∧ i = j) := fun h => hP (Or.inr (Or.inr h))
    have e4 : ¬(i = a ∧ j = a ∧ l = a) := fun h => hP (Or.inl ⟨h.1, h.2.1.trans h.2.2.symm⟩)
    simp only [model, e1, e2, e3, e4, ↓reduceIte, add_zero]

end Closed

end GroupIso.W5HomRange
