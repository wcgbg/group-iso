import GroupIso.ThreeTensor.Alg3.W14Ax.Contract

/-!
# Vectors of weight `ε_a` killed by the raising root vectors

`t4_reach`: a vector `w` of the symplectic cube of weight `ε_a` (the weight of the natural module)
that is killed by the derivations of the root vectors `rv b d'` (`b, d, a` of distinct classes,
root `ε_b + ε_d`) and `rv a b'` (root `ε_a + ε_b`) lies in the span of the three insertions
`v ⊗ ω`, `ω₁₃ ⊗ v`, `ω ⊗ v` of `v = e_a`. Equivalently: a weight vector of weight `ε_a` outside the
insertions is moved by one of these root vectors to a weight `ε_a + ε_b + ε_d` or `2ε_a + ε_b`,
whose weight spaces are those of the patterns `123` and `112` of `cubic:weight-multiplicities`.

This is the step "the natural constituents have none of the three displayed weights" of the
highest-weight argument (`cubic:binary-pure-powers`, `cubic:levi-reduction`), in the symplectic case. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

theorem sg_cases (a : Lt m) : (sg a : K) = 1 ∨ (sg a : K) = -1 := by
  unfold sg; cases a.2 <;> simp

theorem exists_fin_ne3 (hm : 4 ≤ m) (i j k : Fin m) : ∃ l : Fin m, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j, k} := by
    intro l _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : l = i
    · exact Or.inl h1
    by_cases h2 : l = j
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hc l h1 h2))
  have h1 := Finset.card_le_card hsub
  have h2 : ({i, j, k} : Finset (Fin m)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans
      (by simp)))
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Constancy along partner moves**: if `P (d') = P b` whenever `b`, `d`, `a` have distinct
classes, then `P` is constant on the letters of classes other than `a`'s. -/
theorem const_of_pt {α : Type*} (hm : 4 ≤ m) {a : Lt m} {P : Lt m → α}
    (hP : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 → P (pt d) = P b) {b b' : Lt m}
    (hb : b.1 ≠ a.1) (hb' : b'.1 ≠ a.1) : P b = P b' := by
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_fin_ne3 hm a.1 b.1 b'.1
  have e1 := hP b (l, false) hb hl1 (Ne.symm hl2)
  have e2 := hP b' (l, false) hb' hl1 (Ne.symm hl3)
  rw [← e1, e2]

/-- **Vectors of weight `ε_a` killed by the raising root vectors are insertions.** -/
theorem t4_reach (hm : 4 ≤ m) {a : Lt m} {w : I3 (Lt m) → K} (hw : Supp (wz a) w)
    (h1 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 → dv (rv b (pt d)) *ᵥ w = 0)
    (h2 : ∀ b : Lt m, b.1 ≠ a.1 → dv (rv a (pt b)) *ᵥ w = 0) :
    ∃ k₁ k₂ k₃ : K, w = k₁ • ins23 (ev a) + k₂ • ins13 (ev a) + k₃ • ins12 (ev a) := by
  have hab : ∀ {b : Lt m}, b.1 ≠ a.1 → a ≠ b ∧ a ≠ pt b ∧ b ≠ a ∧ pt b ≠ a ∧ b ≠ pt a ∧
      pt a ≠ b := fun hb => ⟨fun e => hb (e ▸ rfl), fun e => hb (e ▸ rfl),
        fun e => hb (e ▸ rfl), fun e => hb (e ▸ rfl), fun e => hb (e ▸ rfl),
        fun e => hb (e ▸ rfl)⟩
  have hbd : ∀ {b d : Lt m}, b.1 ≠ d.1 → b ≠ d ∧ b ≠ pt d ∧ d ≠ b ∧ pt d ≠ b ∧ d ≠ pt b ∧
      pt b ≠ d := fun h => ⟨fun e => h (e ▸ rfl), fun e => h (e ▸ rfl),
        fun e => h (e ▸ rfl), fun e => h (e ▸ rfl), fun e => h (e ▸ rfl),
        fun e => h (e ▸ rfl)⟩
  -- the relations
  have R1 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      w (a, pt d, d) + sg b * sg d * w (a, b, pt b) = 0 := by
    intro b d hb hd hbd'
    have := congrFun (h1 b d hb hd hbd') (a, b, d)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hab hd
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hbd hbd'
    rw [dv_rv_apply] at this
    simp [e1, f1, g1, g3, pt_pt, sg_pt] at this
    linear_combination this
  have R2 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      w (pt d, a, d) + sg b * sg d * w (b, a, pt b) = 0 := by
    intro b d hb hd hbd'
    have := congrFun (h1 b d hb hd hbd') (b, a, d)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hab hd
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hbd hbd'
    rw [dv_rv_apply] at this
    simp [e1, f1, g1, g3, pt_pt, sg_pt] at this
    linear_combination this
  have R3 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      w (pt d, d, a) + sg b * sg d * w (b, pt b, a) = 0 := by
    intro b d hb hd hbd'
    have := congrFun (h1 b d hb hd hbd') (b, d, a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hab hd
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hbd hbd'
    rw [dv_rv_apply] at this
    simp [e1, f1, g1, g3, pt_pt, sg_pt] at this
    linear_combination this
  have S1 : ∀ b : Lt m, b.1 ≠ a.1 →
      w (pt b, a, b) + w (a, pt b, b) + sg a * sg b * w (a, a, pt a) = 0 := by
    intro b hb
    have := congrFun (h2 b hb) (a, a, b)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    rw [dv_rv_apply] at this
    simp [e1, e3, pt_pt, sg_pt] at this
    linear_combination this
  have S2 : ∀ b : Lt m, b.1 ≠ a.1 →
      w (pt b, b, a) + sg a * sg b * w (a, pt a, a) + w (a, b, pt b) = 0 := by
    intro b hb
    have := congrFun (h2 b hb) (a, b, a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    rw [dv_rv_apply] at this
    simp [e1, e3, pt_pt, sg_pt] at this
    linear_combination this
  have S3 : ∀ b : Lt m, b.1 ≠ a.1 →
      sg a * sg b * w (pt a, a, a) + w (b, pt b, a) + w (b, a, pt b) = 0 := by
    intro b hb
    have := congrFun (h2 b hb) (b, a, a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hb
    rw [dv_rv_apply] at this
    simp [e1, e3, pt_pt, sg_pt] at this
    linear_combination this
  have hsg : ∀ u : Lt m, (sg u : K) * sg u = 1 := sg_mul_self
  -- constancy along the three patterns
  have hP1 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      sg (pt d) * w (a, pt d, pt (pt d)) = sg b * w (a, b, pt b) := by
    intro b d hb hd hbd'
    rw [pt_pt, sg_pt]
    linear_combination (-(sg d : K)) * R1 b d hb hd hbd' + (sg b * w (a, b, pt b)) * hsg d
  have hP2 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      sg (pt d) * w (pt d, a, pt (pt d)) = sg b * w (b, a, pt b) := by
    intro b d hb hd hbd'
    rw [pt_pt, sg_pt]
    linear_combination (-(sg d : K)) * R2 b d hb hd hbd' + (sg b * w (b, a, pt b)) * hsg d
  have hP3 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 →
      sg (pt d) * w (pt d, pt (pt d), a) = sg b * w (b, pt b, a) := by
    intro b d hb hd hbd'
    rw [pt_pt, sg_pt]
    linear_combination (-(sg d : K)) * R3 b d hb hd hbd' + (sg b * w (b, pt b, a)) * hsg d
  obtain ⟨l, hl, -, -⟩ := exists_fin_ne3 hm a.1 a.1 a.1
  set b₀ : Lt m := (l, false) with hb₀
  have hb₀a : b₀.1 ≠ a.1 := hl
  have hpb₀ : (pt b₀).1 ≠ a.1 := hl
  set κ₁ := sg b₀ * w (a, b₀, pt b₀)
  set κ₂ := sg b₀ * w (b₀, a, pt b₀)
  set κ₃ := sg b₀ * w (b₀, pt b₀, a)
  have v1 : ∀ y : Lt m, y.1 ≠ a.1 → w (a, y, pt y) = sg y * κ₁ := by
    intro y hy
    have this : sg y * w (a, y, pt y) = sg b₀ * w (a, b₀, pt b₀) :=
      const_of_pt hm (P := fun u => sg u * w (a, u, pt u)) hP1 hy hb₀a
    calc _ = sg y * (sg y * _) := by rw [← mul_assoc, hsg, one_mul]
      _ = _ := by rw [this]
  have v2 : ∀ y : Lt m, y.1 ≠ a.1 → w (y, a, pt y) = sg y * κ₂ := by
    intro y hy
    have this : sg y * w (y, a, pt y) = sg b₀ * w (b₀, a, pt b₀) :=
      const_of_pt hm (P := fun u => sg u * w (u, a, pt u)) hP2 hy hb₀a
    calc _ = sg y * (sg y * _) := by rw [← mul_assoc, hsg, one_mul]
      _ = _ := by rw [this]
  have v3 : ∀ y : Lt m, y.1 ≠ a.1 → w (y, pt y, a) = sg y * κ₃ := by
    intro y hy
    have this : sg y * w (y, pt y, a) = sg b₀ * w (b₀, pt b₀, a) :=
      const_of_pt hm (P := fun u => sg u * w (u, pt u, a)) hP3 hy hb₀a
    calc _ = sg y * (sg y * _) := by rw [← mul_assoc, hsg, one_mul]
      _ = _ := by rw [this]
  have v4 : w (a, a, pt a) = sg a * (κ₁ + κ₂) := by
    have e := S1 b₀ hb₀a
    have e1 := v2 (pt b₀) hpb₀
    have e2 := v1 (pt b₀) hpb₀
    rw [pt_pt, sg_pt] at e1 e2
    rw [e1, e2] at e
    linear_combination (sg a * sg b₀) * e + (sg a * (κ₁ + κ₂)) * hsg b₀ -
      (w (a, a, pt a) * sg b₀ * sg b₀) * hsg a - w (a, a, pt a) * hsg b₀
  have v5 : w (a, pt a, a) = sg a * (κ₃ - κ₁) := by
    have e := S2 b₀ hb₀a
    have e1 := v3 (pt b₀) hpb₀
    have e2 := v1 b₀ hb₀a
    rw [pt_pt, sg_pt] at e1
    rw [e1, e2] at e
    linear_combination (sg a * sg b₀) * e + (sg a * (κ₃ - κ₁)) * hsg b₀ -
      (w (a, pt a, a) * sg b₀ * sg b₀) * hsg a - w (a, pt a, a) * hsg b₀
  have v6 : w (pt a, a, a) = -(sg a * (κ₂ + κ₃)) := by
    have e := S3 b₀ hb₀a
    have e1 := v3 b₀ hb₀a
    have e2 := v2 b₀ hb₀a
    rw [e1, e2] at e
    linear_combination (sg a * sg b₀) * e - (sg a * (κ₂ + κ₃)) * hsg b₀ -
      (w (pt a, a, a) * sg b₀ * sg b₀) * hsg a - w (pt a, a, a) * hsg b₀
  refine ⟨κ₁, κ₂, κ₃, ?_⟩
  funext ⟨x, y, z⟩
  simp only [Pi.add_apply, Pi.smul_apply, ins23_apply, ins13_apply, ins12_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hF : Form4 a (x, y, z)
  · rcases hF with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only at h₁ h₂
    · subst x; subst z
      by_cases hy : y.1 = a.1
      · rcases eq_or_eq_pt hy with rfl | rfl
        · rw [v4]; simp [ne_pt]; ring
        · rw [pt_pt, v5]; simp [pt_ne, sg_pt]; ring
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hy
        rw [v1 y hy]; simp [e3, e4, e5]; ring
    · subst y; subst z
      by_cases hy : x.1 = a.1
      · rcases eq_or_eq_pt hy with rfl | rfl
        · rw [v4]; simp [ne_pt]; ring
        · rw [pt_pt, v6]; simp [pt_ne, sg_pt]; ring
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hy
        rw [v2 x hy]; simp [e2, e3, e4]; ring
    · subst z; subst y
      by_cases hy : x.1 = a.1
      · rcases eq_or_eq_pt hy with rfl | rfl
        · rw [v5]; simp [pt_ne, sg_pt]; ring
        · rw [pt_pt, v6]; simp [pt_ne, sg_pt]; ring
      · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hab hy
        rw [v3 x hy]; simp [e1, e2, e3, e4]; ring
  · have hw0 : w (x, y, z) = 0 := hw _ (fun h => hF (form4_of_wt h))
    rw [hw0]
    have t1 : (if z = pt y then (sg y : K) else 0) * (if x = a then 1 else 0) = 0 := by
      by_cases h1 : z = pt y
      · by_cases h2 : x = a
        · exact absurd (Or.inl ⟨h2, h1⟩) hF
        · simp [h2]
      · simp [h1]
    have t2 : (if z = pt x then (sg x : K) else 0) * (if y = a then 1 else 0) = 0 := by
      by_cases h1 : z = pt x
      · by_cases h2 : y = a
        · exact absurd (Or.inr (Or.inl ⟨h2, h1⟩)) hF
        · simp [h2]
      · simp [h1]
    have t3 : (if y = pt x then (sg x : K) else 0) * (if z = a then 1 else 0) = 0 := by
      by_cases h1 : y = pt x
      · by_cases h2 : z = a
        · exact absurd (Or.inr (Or.inr ⟨h2, h1⟩)) hF
        · simp [h2]
      · simp [h1]
    rw [t1, t2, t3]; ring

end GroupIso.W14Ax
