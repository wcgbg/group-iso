import GroupIso.ThreeTensor.Alg3.W15Ax.OLow

/-!
# Weight vectors of weight `ε_a` and `0` killed by the raising root vectors

* `t4o_reach`: a vector of the orthogonal cube of weight `ε_a` (the weight of the natural module)
  killed by the raising root vectors `R b e'` (root `ε_b + ε_e`), `R a b'` (root `ε_a + ε_b`) and
  `R c z` (root `ε_c`) lies in the span of the three insertions of `e_a`.
* `t0o_reach`: a vector of weight `0` killed by the raising root vectors `R b e'` agrees, on the
  triples with a hyperbolic letter, with a combination of the insertions of the anisotropic
  letters.

Equivalently: a weight vector of weight `ε_a` or `0` outside the insertions is moved by a raising
root vector to one of the weights `ε_a + ε_b + ε_e`, `2ε_a + ε_b`, `ε_a + ε_c` (or, from `0`, to
`ε_b + ε_e`), which lead to the weights of the patterns `123`, `112`, `111` of `cubic:weight-multiplicities`. This is the step "the natural constituents have none of the three displayed weights"
of the highest-weight argument (`cubic:binary-pure-powers`, `cubic:levi-reduction`) for the orthogonal groups.
All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- **Constancy along partner moves**, away from the class of `a`. -/
theorem constO {α : Type*} (hm : 4 ≤ m) {a : Lt m} {P : Lt m → α}
    (hP : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 → P (pt e) = P b) {b b' : Lt m}
    (hb : b.1 ≠ a.1) (hb' : b'.1 ≠ a.1) : P b = P b' := by
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_fin_ne3' hm a.1 b.1 b'.1
  have e1 := hP b (l, true) hb hl1 (Ne.symm hl2)
  have e2 := hP b' (l, true) hb' hl1 (Ne.symm hl3)
  simp only [pt, Bool.not_true] at e1 e2
  rw [← e1, e2]

/-- **Constancy along partner moves**, all classes. -/
theorem constO' {α : Type*} (hm : 4 ≤ m) {P : Lt m → α}
    (hP : ∀ b e : Lt m, b.1 ≠ e.1 → P (pt e) = P b) (b b' : Lt m) : P b = P b' := by
  obtain ⟨l, hl1, hl2, -⟩ := exists_fin_ne3' hm b.1 b'.1 b.1
  have e1 := hP b (l, true) (Ne.symm hl1)
  have e2 := hP b' (l, true) (Ne.symm hl2)
  simp only [pt, Bool.not_true] at e1 e2
  rw [← e1, e2]

theorem ne6 {a b : Lt m} (h : b.1 ≠ a.1) : a ≠ b ∧ a ≠ pt b ∧ b ≠ a ∧ pt b ≠ a ∧ b ≠ pt a ∧
    pt a ≠ b := ⟨fun e => h (e ▸ rfl), fun e => h (e ▸ rfl), fun e => h (e ▸ rfl),
      fun e => h (e ▸ rfl), fun e => h (e ▸ rfl), fun e => h (e ▸ rfl)⟩

/-- **Vectors of weight `ε_a` killed by the raising root vectors are insertions.** -/
theorem t4o_reach (hm : 4 ≤ m) {a : Lt m} {w : I3 (OL m k) → K}
    (hw : SuppO (wz a) w)
    (h1 : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 →
      dv (R d (.inl b) (.inl (pt e))) *ᵥ w = 0)
    (h2 : ∀ b : Lt m, b.1 ≠ a.1 → dv (R d (.inl a) (.inl (pt b))) *ᵥ w = 0)
    (h3 : ∀ (c : Lt m) (z : Fin k), c.1 ≠ a.1 → dv (R d (.inl c) (.inr z)) *ᵥ w = 0) :
    ∃ k₁ k₂ k₃ : K, w = k₁ • ins23 d (ev (.inl a)) + k₂ • ins13 d (ev (.inl a)) +
      k₃ • ins12 d (ev (.inl a)) := by
  -- the relations of the hyperbolic patterns
  have R1 : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 →
      w (.inl a, .inl (pt e), .inl e) = w (.inl a, .inl b, .inl (pt b)) := by
    intro b e hb he hbe
    have := congrFun (h1 b e hb he hbe) (.inl a, .inl b, .inl e)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ne6 he
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [e1, f1, g1, g3, pt_pt] at this
    linear_combination this
  have R2 : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 →
      w (.inl (pt e), .inl a, .inl e) = w (.inl b, .inl a, .inl (pt b)) := by
    intro b e hb he hbe
    have := congrFun (h1 b e hb he hbe) (.inl b, .inl a, .inl e)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ne6 he
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [e1, f1, g1, g3, pt_pt] at this
    linear_combination this
  have R3 : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 →
      w (.inl (pt e), .inl e, .inl a) = w (.inl b, .inl (pt b), .inl a) := by
    intro b e hb he hbe
    have := congrFun (h1 b e hb he hbe) (.inl b, .inl e, .inl a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ne6 he
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [e1, f1, g1, g3, pt_pt] at this
    linear_combination this
  have S1 : ∀ b : Lt m, b.1 ≠ a.1 →
      w (.inl (pt b), .inl a, .inl b) + w (.inl a, .inl (pt b), .inl b) =
        w (.inl a, .inl a, .inl (pt a)) := by
    intro b hb
    have := congrFun (h2 b hb) (.inl a, .inl a, .inl b)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    rw [dvR_apply] at this
    simp [e1, e3, pt_pt] at this
    linear_combination this
  have S2 : ∀ b : Lt m, b.1 ≠ a.1 →
      w (.inl (pt b), .inl b, .inl a) + w (.inl a, .inl b, .inl (pt b)) =
        w (.inl a, .inl (pt a), .inl a) := by
    intro b hb
    have := congrFun (h2 b hb) (.inl a, .inl b, .inl a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    rw [dvR_apply] at this
    simp [e1, e3, pt_pt] at this
    linear_combination this
  have S3 : ∀ b : Lt m, b.1 ≠ a.1 →
      w (.inl b, .inl (pt b), .inl a) + w (.inl b, .inl a, .inl (pt b)) =
        w (.inl (pt a), .inl a, .inl a) := by
    intro b hb
    have := congrFun (h2 b hb) (.inl b, .inl a, .inl a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb
    rw [dvR_apply] at this
    simp [e1, e3, pt_pt] at this
    linear_combination this
  obtain ⟨l, hl, -, -⟩ := exists_fin_ne3' hm a.1 a.1 a.1
  set b₀ : Lt m := (l, false) with hb₀
  have hb₀a : b₀.1 ≠ a.1 := hl
  have hpb₀ : (pt b₀).1 ≠ a.1 := hl
  set κ₁ := w (.inl a, .inl b₀, .inl (pt b₀))
  set κ₂ := w (.inl b₀, .inl a, .inl (pt b₀))
  set κ₃ := w (.inl b₀, .inl (pt b₀), .inl a)
  have v1 : ∀ y : Lt m, y.1 ≠ a.1 → w (.inl a, .inl y, .inl (pt y)) = κ₁ := fun y hy =>
    constO hm (P := fun u => w (.inl a, .inl u, .inl (pt u)))
      (fun b e hb he hbe => by simpa [pt_pt] using R1 b e hb he hbe) hy hb₀a
  have v2 : ∀ y : Lt m, y.1 ≠ a.1 → w (.inl y, .inl a, .inl (pt y)) = κ₂ := fun y hy =>
    constO hm (P := fun u => w (.inl u, .inl a, .inl (pt u)))
      (fun b e hb he hbe => by simpa [pt_pt] using R2 b e hb he hbe) hy hb₀a
  have v3 : ∀ y : Lt m, y.1 ≠ a.1 → w (.inl y, .inl (pt y), .inl a) = κ₃ := fun y hy =>
    constO hm (P := fun u => w (.inl u, .inl (pt u), .inl a))
      (fun b e hb he hbe => by simpa [pt_pt] using R3 b e hb he hbe) hy hb₀a
  have v4 : w (.inl a, .inl a, .inl (pt a)) = κ₁ + κ₂ := by
    rw [← S1 b₀ hb₀a]
    have e1 := v2 (pt b₀) hpb₀
    have e2 := v1 (pt b₀) hpb₀
    rw [pt_pt] at e1 e2
    rw [e1, e2]; ring
  have v5 : w (.inl a, .inl (pt a), .inl a) = κ₁ + κ₃ := by
    rw [← S2 b₀ hb₀a]
    have e1 := v3 (pt b₀) hpb₀
    rw [pt_pt] at e1
    rw [e1, v1 b₀ hb₀a]; ring
  have v6 : w (.inl (pt a), .inl a, .inl a) = κ₂ + κ₃ := by
    rw [← S3 b₀ hb₀a, v3 b₀ hb₀a, v2 b₀ hb₀a]; ring
  -- the anisotropic patterns
  have Z1 : ∀ z z' : Fin k, w (.inl a, .inr z, .inr z') = if z' = z then κ₁ / d z else 0 := by
    intro z z'
    have := congrFun (h3 b₀ z hb₀a) (.inl a, .inl b₀, .inr z')
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb₀a
    rw [dvR_apply] at this
    simp [e1] at this
    by_cases hz : z' = z
    · subst hz; simp only [ite_true] at this ⊢
      linear_combination this
    · simp [hz] at this ⊢; exact this
  have Z2 : ∀ z z' : Fin k, w (.inr z, .inl a, .inr z') = if z' = z then κ₂ / d z else 0 := by
    intro z z'
    have := congrFun (h3 b₀ z hb₀a) (.inl b₀, .inl a, .inr z')
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb₀a
    rw [dvR_apply] at this
    simp [e1] at this
    by_cases hz : z' = z
    · subst hz; simp only [ite_true] at this ⊢
      linear_combination this
    · simp [hz] at this ⊢; exact this
  have Z3 : ∀ z z' : Fin k, w (.inr z, .inr z', .inl a) = if z' = z then κ₃ / d z else 0 := by
    intro z z'
    have := congrFun (h3 b₀ z hb₀a) (.inl b₀, .inr z', .inl a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hb₀a
    rw [dvR_apply] at this
    simp [e1] at this
    by_cases hz : z' = z
    · subst hz; simp only [ite_true] at this ⊢
      linear_combination this
    · simp [hz] at this ⊢; exact this
  refine ⟨κ₁, κ₂, κ₃, ?_⟩
  have hpa : pt a ≠ a := pt_ne a
  funext ⟨x, y, z⟩
  simp only [Pi.add_apply, Pi.smul_apply, ins23_apply, ins13_apply, ins12_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hF : wtO (x, y, z) = wz a
  · rcases eqO_C hF with ⟨h₁, hc⟩ | ⟨h₁, hc⟩ | ⟨h₁, hc⟩ <;> simp only at h₁ hc <;> subst h₁
    · rcases hc with hz | ⟨hy, hz⟩
      · subst hz
        rcases y with y | v
        · simp only [ptO_inl]
          by_cases hy : y.1 = a.1
          · rcases eq_or_eq_pt hy with rfl | rfl
            · rw [v4]; simp [ne_pt, hpa]
            · simp only [pt_pt]; rw [v5]; simp [hpa, ne_pt]
          · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hy
            rw [v1 y hy]; simp [e3, e4, e5]
        · simp only [ptO_inr]; rw [Z1]; simp [div_eq_mul_inv]
      · rcases y with y | v
        · exact absurd hy (by simp [IsZ])
        · rcases z with z | v'
          · exact absurd hz (by simp [IsZ])
          · rw [Z1]; by_cases h : v' = v
            · subst h; simp [div_eq_mul_inv]
            · simp [h]
    · rcases hc with hz | ⟨hy, hz⟩
      · subst hz
        rcases x with y | v
        · simp only [ptO_inl]
          by_cases hy : y.1 = a.1
          · rcases eq_or_eq_pt hy with rfl | rfl
            · rw [v4]; simp [ne_pt, hpa]
            · simp only [pt_pt]; rw [v6]; simp [hpa, ne_pt]
          · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hy
            rw [v2 y hy]; simp [e3, e4]
        · simp only [ptO_inr]; rw [Z2]; simp [div_eq_mul_inv]
      · rcases x with y | v
        · exact absurd hy (by simp [IsZ])
        · rcases z with z | v'
          · exact absurd hz (by simp [IsZ])
          · rw [Z2]; by_cases h : v' = v
            · subst h; simp [div_eq_mul_inv]
            · simp [h]
    · rcases hc with hz | ⟨hy, hz⟩
      · subst hz
        rcases x with y | v
        · simp only [ptO_inl]
          by_cases hy : y.1 = a.1
          · rcases eq_or_eq_pt hy with rfl | rfl
            · rw [v5]; simp [ne_pt, hpa]
            · simp only [pt_pt]; rw [v6]; simp [hpa, ne_pt]
          · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ne6 hy
            rw [v3 y hy]; simp [e3, e4]
        · simp only [ptO_inr]; rw [Z3]; simp [div_eq_mul_inv]
      · rcases x with y | v
        · exact absurd hy (by simp [IsZ])
        · rcases y with z | v'
          · exact absurd hz (by simp [IsZ])
          · rw [Z3]; by_cases h : v' = v
            · subst h; simp [div_eq_mul_inv]
            · simp [h]
  · rw [hw _ hF]
    have wt1 : ∀ u v : OL m k, wtO ((.inl a, u, ptO u) : I3 (OL m k)) = wz a := fun u v => by
      rw [wtO_eq]; simp [wzO_ptO]
    have t1 : (if z = ptO y then (gs d y)⁻¹ else 0) * (if x = .inl a then 1 else 0) = 0 := by
      by_cases h1 : z = ptO y
      · by_cases h2 : x = .inl a
        · subst h1 h2; exact absurd (wt1 y y) hF
        · simp [h2]
      · simp [h1]
    have t2 : (if z = ptO x then (gs d x)⁻¹ else 0) * (if y = .inl a then 1 else 0) = 0 := by
      by_cases h1 : z = ptO x
      · by_cases h2 : y = .inl a
        · subst h1 h2; exact absurd (by rw [wtO_eq]; simp [wzO_ptO]) hF
        · simp [h2]
      · simp [h1]
    have t3 : (if y = ptO x then (gs d x)⁻¹ else 0) * (if z = .inl a then 1 else 0) = 0 := by
      by_cases h1 : y = ptO x
      · by_cases h2 : z = .inl a
        · subst h1 h2; exact absurd (by rw [wtO_eq]; simp [wzO_ptO]) hF
        · simp [h2]
      · simp [h1]
    rw [t1, t2, t3]; ring

/-- The sum of insertions of the anisotropic letters with coefficients `α₁, α₂, α₃`. -/
noncomputable def insZ (d : Fin k → K) (α₁ α₂ α₃ : Fin k → K) : I3 (OL m k) → K :=
  ∑ z, (α₁ z • ins23 d (ev (.inr z)) + α₂ z • ins13 d (ev (.inr z)) +
    α₃ z • ins12 d (ev (.inr z)))

theorem insZ_apply (α₁ α₂ α₃ : Fin k → K) (x y u : OL m k) :
    insZ (m := m) d α₁ α₂ α₃ (x, y, u) =
      ∑ z, (α₁ z * ((if u = ptO y then (gs d y)⁻¹ else 0) * (if x = .inr z then 1 else 0)) +
        α₂ z * ((if u = ptO x then (gs d x)⁻¹ else 0) * (if y = .inr z then 1 else 0)) +
        α₃ z * ((if y = ptO x then (gs d x)⁻¹ else 0) * (if u = .inr z then 1 else 0))) := by
  simp only [insZ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ins23_apply,
    ins13_apply, ins12_apply, Pi.single_apply]

/-- **Vectors of weight `0` killed by the raising root vectors `R b e'`** agree with a sum of
insertions of anisotropic letters on the triples with a hyperbolic letter. -/
theorem t0o_reach (hm : 4 ≤ m) {w : I3 (OL m k) → K} (hw : SuppO 0 w)
    (h1 : ∀ b e : Lt m, b.1 ≠ e.1 → dv (R d (.inl b) (.inl (pt e))) *ᵥ w = 0) :
    ∃ α₁ α₂ α₃ : Fin k → K, ∀ ι : I3 (OL m k), ¬(IsZ ι.1 ∧ IsZ ι.2.1 ∧ IsZ ι.2.2) →
      w ι = insZ d α₁ α₂ α₃ ι := by
  have Q3 : ∀ (z : Fin k) (b e : Lt m), b.1 ≠ e.1 →
      w (.inl (pt e), .inl e, .inr z) = w (.inl b, .inl (pt b), .inr z) := by
    intro z b e hbe
    have := congrFun (h1 b e hbe) (.inl b, .inl e, .inr z)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [g1, g3, pt_pt] at this
    linear_combination this
  have Q2 : ∀ (z : Fin k) (b e : Lt m), b.1 ≠ e.1 →
      w (.inl (pt e), .inr z, .inl e) = w (.inl b, .inr z, .inl (pt b)) := by
    intro z b e hbe
    have := congrFun (h1 b e hbe) (.inl b, .inr z, .inl e)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [g1, g3, pt_pt] at this
    linear_combination this
  have Q1 : ∀ (z : Fin k) (b e : Lt m), b.1 ≠ e.1 →
      w (.inr z, .inl (pt e), .inl e) = w (.inr z, .inl b, .inl (pt b)) := by
    intro z b e hbe
    have := congrFun (h1 b e hbe) (.inr z, .inl b, .inl e)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ne6 (Ne.symm hbe)
    rw [dvR_apply] at this
    simp [g1, g3, pt_pt] at this
    linear_combination this
  set b₀ : Lt m := (⟨0, by omega⟩, false)
  refine ⟨fun z => w (.inr z, .inl b₀, .inl (pt b₀)), fun z => w (.inl b₀, .inr z, .inl (pt b₀)),
    fun z => w (.inl b₀, .inl (pt b₀), .inr z), fun ι hι => ?_⟩
  have c3 : ∀ z (b : Lt m), w (.inl b, .inl (pt b), .inr z) =
      w (.inl b₀, .inl (pt b₀), .inr z) := fun z b =>
    constO' hm (P := fun u => w (.inl u, .inl (pt u), .inr z))
      (fun b e hbe => by simpa [pt_pt] using Q3 z b e hbe) b b₀
  have c2 : ∀ z (b : Lt m), w (.inl b, .inr z, .inl (pt b)) =
      w (.inl b₀, .inr z, .inl (pt b₀)) := fun z b =>
    constO' hm (P := fun u => w (.inl u, .inr z, .inl (pt u)))
      (fun b e hbe => by simpa [pt_pt] using Q2 z b e hbe) b b₀
  have c1 : ∀ z (b : Lt m), w (.inr z, .inl b, .inl (pt b)) =
      w (.inr z, .inl b₀, .inl (pt b₀)) := fun z b =>
    constO' hm (P := fun u => w (.inr z, .inl u, .inl (pt u)))
      (fun b e hbe => by simpa [pt_pt] using Q1 z b e hbe) b b₀
  obtain ⟨x, y, u⟩ := ι
  rw [insZ_apply]
  by_cases hF : wtO (x, y, u) = 0
  · rcases eqO_D hF with ⟨h₁, hc⟩ | ⟨h₁, hc⟩ | ⟨h₁, hc⟩ <;> simp only at h₁ hc
    · rcases x with x | z
      · exact absurd h₁ (by simp [IsZ])
      rcases hc with rfl | hc
      · rcases y with y | v
        · simp only [ptO_inl]; rw [c1 z y]
          rw [Finset.sum_eq_single z]
          · simp []
          · intro z' _ hz'; simp [Ne.symm hz']
          · simp
        · exact absurd ⟨h₁, trivial, trivial⟩ hι
      · exact absurd ⟨h₁, hc.1, hc.2⟩ hι
    · rcases y with y | z
      · exact absurd h₁ (by simp [IsZ])
      rcases hc with rfl | hc
      · rcases x with x | v
        · simp only [ptO_inl]; rw [c2 z x]
          rw [Finset.sum_eq_single z]
          · simp []
          · intro z' _ hz'; simp [Ne.symm hz']
          · simp
        · exact absurd ⟨trivial, h₁, trivial⟩ hι
      · exact absurd ⟨hc.1, h₁, hc.2⟩ hι
    · rcases u with u | z
      · exact absurd h₁ (by simp [IsZ])
      rcases hc with rfl | hc
      · rcases x with x | v
        · simp only [ptO_inl]; rw [c3 z x]
          rw [Finset.sum_eq_single z]
          · simp []
          · intro z' _ hz'; simp [Ne.symm hz']
          · simp
        · exact absurd ⟨trivial, trivial, h₁⟩ hι
      · exact absurd ⟨hc.1, hc.2, h₁⟩ hι
  · rw [hw _ hF]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    have t1 : (if u = ptO y then (gs d y)⁻¹ else 0) * (if x = .inr z then (1 : K) else 0) = 0 := by
      by_cases h1 : u = ptO y
      · by_cases h2 : x = .inr z
        · subst h1 h2; exact absurd (by rw [wtO_eq]; simp [wzO_ptO]) hF
        · simp [h2]
      · simp [h1]
    have t2 : (if u = ptO x then (gs d x)⁻¹ else 0) * (if y = .inr z then (1 : K) else 0) = 0 := by
      by_cases h1 : u = ptO x
      · by_cases h2 : y = .inr z
        · subst h1 h2; exact absurd (by rw [wtO_eq]; simp [wzO_ptO]) hF
        · simp [h2]
      · simp [h1]
    have t3 : (if y = ptO x then (gs d x)⁻¹ else 0) * (if u = .inr z then (1 : K) else 0) = 0 := by
      by_cases h1 : y = ptO x
      · by_cases h2 : u = .inr z
        · subst h1 h2; exact absurd (by rw [wtO_eq]; simp [wzO_ptO]) hF
        · simp [h2]
      · simp [h1]
    rw [t1, t2, t3]; ring

end GroupIso.W15Ax
