import GroupIso.ThreeTensor.Alg3.W20Ax.OAltGen

/-!
# The alternating tensors of the orthogonal cube are simple in characteristic three

`altO_simple`: in the standard orthogonal coordinates (`GroupIso.W15Ax`, `2 ≠ 0`, at least nine
hyperbolic classes), an `Ω`-invariant subspace of the alternating tensors is `0` or all of them.
This is the type `ω₃` of `(*)` (`cubic:highest-weight-setup`): for the orthogonal groups the symmetric
form gives the alternating tensors no contraction, and the image of `Λ³V` is simple (`cubic:ternary-pure-powers`, "It has only type `ω₃` outside the quadratic list"). Proof, by group elements only:

* `triple_cases`: a property of triples of distinct letters invariant under permutations holds
  for all of them once it holds for three hyperbolic letters of distinct classes, two such letters
  and an anisotropic one, a partner pair and a letter of another class, and one or no hyperbolic
  letter with distinct anisotropic letters;
* if some vector of `Y` has a value at three hyperbolic letters of distinct classes, `conc6`
  gives a basic alternating tensor in `Y`, and `aT_all` all of them;
* otherwise the root elements `xZ` and `xR b' a` show that every vector of `Y` vanishes at all
  triples (`noval_alt`): the values with anisotropic letters are carried to values at hyperbolic
  letters, and `y(a, a', w) = -y(b, b', w)` for any two classes, so `y(a, a', w) = 0` with three
  classes and `2 ≠ 0`.

All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- Distinct classes of explicit letters, as a tactic. -/
macro "cls_ne'" : tactic =>
  `(tactic| (simp only [pt_fst, ne_eq] at *; first | assumption | exact Ne.symm (by assumption)))

/-! ## Triples of distinct letters -/

theorem eq_pt_of_cls {a b : Lt m} (h : a.1 = b.1) (hne : a ≠ b) : b = pt a := by
  rcases eq_or_eq_pt h with e | e
  · exact absurd e hne
  · rw [e, pt_pt]

/-- **Triples of distinct letters**, up to permutation. -/
theorem triple_cases (P : OL m k → OL m k → OL m k → Prop)
    (h12 : ∀ x y z, P x y z → P y x z) (h23 : ∀ x y z, P x y z → P x z y)
    (good : ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 → P (.inl a) (.inl b) (.inl c))
    (one : ∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, P (.inl a) (.inl b) (.inr z))
    (pair : ∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) → P (.inl a) (.inl (pt a)) w)
    (two : ∀ (a : Lt m) (w z : Fin k), w ≠ z → P (.inl a) (.inr w) (.inr z))
    (three : ∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → P (.inr u) (.inr w) (.inr z)) :
    ∀ x y z, x ≠ y → x ≠ z → y ≠ z → P x y z := by
  have h13 : ∀ x y z, P x y z → P z y x := fun x y z h => h12 _ _ _ (h23 _ _ _ (h12 _ _ _ h))
  have hpairw : ∀ (a : Lt m) (c : Lt m), c.1 ≠ a.1 → P (.inl a) (.inl (pt a)) (.inl c) :=
    fun a c hc => pair a _ fun s e => hc (by rw [Sum.inl.injEq] at e; rw [e])
  intro x y z hxy hxz hyz
  rcases x with a | u <;> rcases y with b | w <;> rcases z with c | v
  · -- three hyperbolic letters
    have hab : a ≠ b := fun e => hxy (by rw [e])
    have hac : a ≠ c := fun e => hxz (by rw [e])
    have hbc : b ≠ c := fun e => hyz (by rw [e])
    by_cases e1 : a.1 = b.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      refine hpairw a c fun e => ?_
      rcases eq_or_eq_pt e with e | e
      · exact hac e.symm
      · exact hbc e.symm
    by_cases e2 : a.1 = c.1
    · have hc := eq_pt_of_cls e2 hac
      subst hc
      refine h23 _ _ _ (hpairw a b fun e => ?_)
      rcases eq_or_eq_pt e with e | e
      · exact hab e.symm
      · exact hbc e
    by_cases e3 : b.1 = c.1
    · have hc := eq_pt_of_cls e3 hbc
      subst hc
      exact h12 _ _ _ (h23 _ _ _ (hpairw b a e1))
    exact good a b c e1 e2 e3
  · -- two hyperbolic letters, an anisotropic one
    have hab : a ≠ b := fun e => hxy (by rw [e])
    by_cases e1 : a.1 = b.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      exact pair a _ fun s => by simp
    · exact one a b e1 v
  · have hac : a ≠ c := fun e => hxz (by rw [e])
    refine h23 _ _ _ ?_
    by_cases e1 : a.1 = c.1
    · have hc := eq_pt_of_cls e1 hac
      subst hc
      exact pair a _ fun s => by simp
    · exact one a c e1 w
  · exact two a w v (fun e => hyz (by rw [e]))
  · have hbc : b ≠ c := fun e => hyz (by rw [e])
    refine h23 _ _ _ (h13 _ _ _ ?_)
    by_cases e1 : b.1 = c.1
    · have hc := eq_pt_of_cls e1 hbc
      subst hc
      exact pair b _ fun s => by simp
    · exact one b c e1 u
  · refine h12 _ _ _ ?_
    exact two b u v (fun e => hxz (by rw [e]))
  · refine h13 _ _ _ ?_
    exact two c w u (fun e => hxy (by rw [e]))
  · exact three u w v (fun e => hxy (by rw [e])) (fun e => hxz (by rw [e]))
      (fun e => hyz (by rw [e]))

/-! ## Generation -/

section Gen

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0) (hm : 9 ≤ m)

include hd hY h2 hm

omit hd hY h2 in
/-- Two fresh classes. -/
theorem exists_fresh2 (s : List (Fin m)) (hs : s.length ≤ 7) :
    ∃ c e : Fin m, c ∉ s ∧ e ∉ s ∧ e ≠ c := by
  classical
  obtain ⟨c, hc⟩ := exists_fresh s.toFinset (lt_of_le_of_lt (List.toFinset_card_le _) (by omega))
  obtain ⟨e, he⟩ := exists_fresh (c :: s).toFinset
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  simp only [List.mem_toFinset, List.mem_cons, not_or] at hc he
  exact ⟨c, e, hc, he.2, he.1⟩

/-- **All basic alternating tensors**, from one at hyperbolic letters of distinct classes. -/
theorem aT_all {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1) (h₂₃ : e₂.1 ≠ e₃.1)
    (he : aT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) :
    ∀ x y z : OL m k, x ≠ y → x ≠ z → y ≠ z → aT x y z ∈ Y := by
  have good : ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      aT (.inl a) (.inl b) (.inl c) ∈ Y := fun a b c hab hac hbc =>
    aT_good hd hY h2 hm h₁₂ h₁₃ h₂₃ he hab hac hbc
  have one : ∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, aT (.inl a) (.inl b) (.inr z) ∈ Y := by
    intro a b hab z
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc he'
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨he1, he2⟩ := he'
    refine aT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne')) (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne'))
      (good _ _ _ hab (by cls_ne') (by cls_ne'))
      (good _ _ _ hab (by cls_ne') (by cls_ne'))
      (good _ _ _ hab (by cls_ne') (by cls_ne'))
  have two : ∀ (a : Lt m) (w z : Fin k), w ≠ z → aT (.inl a) (.inr w) (.inr z) ∈ Y := by
    intro a w z hwz
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he'
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    refine aT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne')) hw
      (by simp) (by simp) (by simp) ?_ ?_ ?_
    · rw [← mem_aT_23]; exact one _ _ (by cls_ne') w
    · rw [← mem_aT_23]; exact one _ _ (by cls_ne') w
    · rw [← mem_aT_23]; exact one _ _ (by cls_ne') w
  have three : ∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → aT (.inr u) (.inr w) (.inr z) ∈ Y := by
    intro u w z huw huz hwz
    obtain ⟨c, e, -, -, hec⟩ := exists_fresh2 hm [] (by simp)
    have hu : (Sum.inr u : OL m k) ≠ .inr z := by simpa using huz
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    refine aT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z hu
      (by simp) (by simp) (by simp) hw (by simp) (by simp) (by simp) ?_ ?_ ?_
    all_goals rw [← mem_aT_13, ← mem_aT_23]; exact two _ _ _ huw
  have pair : ∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) →
      aT (.inl a) (.inl (pt a)) w ∈ Y := by
    intro a w hw
    -- the class of `w`, if hyperbolic
    obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : Fin m, b ∉ [a.1] ∧ c ∉ [a.1] ∧ c ≠ b ∧
        (∀ s, w ≠ .inl (b, s)) ∧ (∀ s, w ≠ .inl (c, s)) := by
      rcases w with ⟨j, t⟩ | z
      · obtain ⟨b, c, hb, hc, hbc⟩ := exists_fresh2 hm [a.1, j] (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hc
        refine ⟨b, c, by simpa using hb.1, by simpa using hc.1, hbc, fun s e => ?_,
          fun s e => ?_⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact hb.2 e.1.symm
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact hc.2 e.1.symm
      · obtain ⟨b, c, hb, hc, hbc⟩ := exists_fresh2 hm [a.1] (by simp)
        exact ⟨b, c, hb, hc, hbc, fun s => by simp, fun s => by simp⟩
    obtain ⟨hcb, hwb, hwc⟩ := hbc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
    refine aT_pair hd hY h2 (b := (b, false)) (c := (c, false)) (Ne.symm hb) (Ne.symm hc)
      (Ne.symm hcb) hw hwb hwc fun x y hxy hx hy => ?_
    rcases w with ⟨j, t⟩ | z
    · have hxj : x.1 ≠ j := by
        intro e
        rcases hx with h | h | h
        · exact hw t (by rw [← e, h])
        · exact hwb t (by rw [← e, h])
        · exact hwc t (by rw [← e, h])
      have hyj : y.1 ≠ j := by
        intro e
        rcases hy with h | h | h
        · exact hw t (by rw [← e, h])
        · exact hwb t (by rw [← e, h])
        · exact hwc t (by rw [← e, h])
      exact good x y (j, t) hxy hxj hyj
    · exact one x y hxy z
  exact triple_cases (fun x y z => aT x y z ∈ Y) (fun _ _ _ h => mem_aT_12.2 h)
    (fun _ _ _ h => mem_aT_23.2 h) good one pair two three

end Gen

/-! ## Vectors without values at hyperbolic letters of distinct classes -/

/-- `kr (xZ c e z)` at `(x, y, c)`, `x`, `y` inactive. -/
theorem kr_xZ_eval3 {c e : Lt m} (hce : e.1 ≠ c.1) (z : Fin k) {x y : OL m k}
    (hx1 : x ≠ .inl c) (hx2 : x ≠ .inr z) (hx3 : x ≠ .inl e) (hx4 : x ≠ .inl (pt e))
    (hy1 : y ≠ .inl c) (hy2 : y ≠ .inr z) (hy3 : y ≠ .inl e) (hy4 : y ≠ .inl (pt e))
    (g : I3 (OL m k) → K) :
    (kr (xZ d c e z) (xZ d c e z) (xZ d c e z) *ᵥ g) (x, y, .inl c) =
      g (x, y, .inl c) + g (x, y, .inr z) + g (x, y, .inl (pt e)) + gz d z * g (x, y, .inl e) := by
  rw [kr_eval3 (rowId_xZ hx1 hx2 hx3 hx4) (rowId_xZ hy1 hy2 hy3 hy4), sum_xZ_c hce]

/-- `kr (xR y' x)` at `(y', x', w)`, `w` inactive. -/
theorem kr_xR_pair {x y : Lt m} (hxy : x.1 ≠ y.1) {w : OL m k} (hw1 : w ≠ .inl (pt y))
    (hw2 : w ≠ .inl (pt x)) (g : I3 (OL m k) → K) :
    (kr (xR d (pt y) x) (xR d (pt y) x) (xR d (pt y) x) *ᵥ g) (.inl (pt y), .inl (pt x), w) =
      g (.inl (pt y), .inl (pt x), w) - g (.inl (pt y), .inl y, w) + g (.inl x, .inl (pt x), w) -
        g (.inl x, .inl y, w) := by
  have a1 : (Sum.inl (pt x) : OL m k) ≠ .inl (pt y) := nL hxy
  have a2 : (Sum.inl (pt y) : OL m k) ≠ .inl (pt x) := nL (Ne.symm hxy)
  rw [kr_eval12 (rowId_xR hw1 hw2)]
  simp only [sum_xR, a1, a2, pt_pt, ite_true, ite_false, zero_sub, sub_zero]
  ring

section NoVal

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0) (hm : 9 ≤ m)

include hd hY h2 hm

/-- **An `Ω`-invariant subspace of the alternating tensors without values at hyperbolic letters
of distinct classes is zero.** -/
theorem noval_alt (hYA : Y ≤ Alt)
    (hz : ∀ y ∈ Y, ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      y (.inl a, .inl b, .inl c) = 0) :
    ∀ y ∈ Y, y = 0 := by
  have perm12 : ∀ g ∈ Y, ∀ x y z : OL m k, g (x, y, z) = 0 → g (y, x, z) = 0 := fun g hg x y z h =>
    by rw [(alt_vals (hYA hg) x y z).2.1, h, neg_zero]
  have perm23 : ∀ g ∈ Y, ∀ x y z : OL m k, g (x, y, z) = 0 → g (x, z, y) = 0 := fun g hg x y z h =>
    by rw [(alt_vals (hYA hg) x y z).1, h, neg_zero]
  have one : ∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, ∀ g ∈ Y, g (.inl a, .inl b, .inr z) = 0 := by
    intro a b hab z g hg
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc he'
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨he1, he2⟩ := he'
    have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
    have h0 := hz _ hG a b (c, false) hab (by cls_ne') (by cls_ne')
    rw [kr_xZ_eval3 hec z (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))
      (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))] at h0
    rw [hz g hg a b (c, false) hab (by cls_ne') (by cls_ne'),
      hz g hg a b (pt (e, false)) hab (by cls_ne') (by cls_ne'),
      hz g hg a b (e, false) hab (by cls_ne') (by cls_ne')] at h0
    linear_combination h0
  have two : ∀ (a : Lt m) (w z : Fin k), w ≠ z → ∀ g ∈ Y, g (.inl a, .inr w, .inr z) = 0 := by
    intro a w z hwz g hg
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he'
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
    have h0 := perm23 _ hG _ _ _ (one a (c, false) (by cls_ne') w _ hG)
    rw [kr_xZ_eval3 hec z (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))
      (by simp) hw (by simp) (by simp)] at h0
    rw [perm23 g hg _ _ _ (one a (c, false) (by cls_ne') w g hg),
      perm23 g hg _ _ _ (one a (pt (e, false)) (by cls_ne') w g hg),
      perm23 g hg _ _ _ (one a (e, false) (by cls_ne') w g hg)] at h0
    linear_combination h0
  have three : ∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → ∀ g ∈ Y,
      g (.inr u, .inr w, .inr z) = 0 := by
    intro u w z huw huz hwz g hg
    obtain ⟨c, e, -, -, hec⟩ := exists_fresh2 hm [] (by simp)
    have hu : (Sum.inr u : OL m k) ≠ .inr z := by simpa using huz
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
    have key : ∀ G ∈ Y, ∀ x : Lt m, G (.inr u, .inr w, .inl x) = 0 := fun G hG' x =>
      perm23 _ hG' _ _ _ (perm12 _ hG' _ _ _ (two x u w huw G hG'))
    have h0 := key _ hG (c, false)
    rw [kr_xZ_eval3 hec z (by simp) hu (by simp) (by simp) (by simp) hw (by simp) (by simp)] at h0
    rw [key g hg, key g hg, key g hg] at h0
    linear_combination h0
  -- values at hyperbolic letters of distinct classes and a letter of a third class
  have hv : ∀ g ∈ Y, ∀ (x y : Lt m) (w : OL m k), x.1 ≠ y.1 → (∀ s, w ≠ .inl (x.1, s)) →
      (∀ s, w ≠ .inl (y.1, s)) → g (.inl x, .inl y, w) = 0 := by
    intro g hg x y w hxy hwx hwy
    rcases w with ⟨j, t⟩ | z
    · refine hz g hg x y (j, t) hxy (fun e => hwx t ?_) (fun e => hwy t ?_)
      · rw [e]
      · rw [e]
    · exact one x y hxy z g hg
  have pair : ∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) →
      ∀ g ∈ Y, g (.inl a, .inl (pt a), w) = 0 := by
    intro a w hw g hg
    obtain ⟨b, c, hb, hc, hbc, hwb, hwc⟩ : ∃ b c : Fin m, b ≠ a.1 ∧ c ≠ a.1 ∧ c ≠ b ∧
        (∀ s, w ≠ .inl (b, s)) ∧ (∀ s, w ≠ .inl (c, s)) := by
      rcases w with ⟨j, t⟩ | z
      · obtain ⟨b, c, hb, hc, hbc⟩ := exists_fresh2 hm [a.1, j] (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hc
        refine ⟨b, c, hb.1, hc.1, hbc, fun s e => ?_, fun s e => ?_⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact hb.2 e.1.symm
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact hc.2 e.1.symm
      · obtain ⟨b, c, hb, hc, hbc⟩ := exists_fresh2 hm [a.1] (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
        exact ⟨b, c, hb, hc, hbc, fun s => by simp, fun s => by simp⟩
    -- the relation between two classes
    have rel : ∀ x y : Lt m, x.1 ≠ y.1 → (∀ s, w ≠ .inl (x.1, s)) → (∀ s, w ≠ .inl (y.1, s)) →
        g (.inl x, .inl (pt x), w) = -g (.inl y, .inl (pt y), w) := by
      intro x y hxy hwx hwy
      have hG := pres_xR hd hY h2 (a := pt y) (b := x) (Ne.symm hxy) g hg
      have h0 := hv _ hG (pt y) (pt x) w (Ne.symm hxy) (fun s => hwy s) (fun s => hwx s)
      rw [kr_xR_pair hxy (hwy _) (hwx _)] at h0
      rw [hv g hg (pt y) (pt x) w (Ne.symm hxy) (fun s => hwy s) (fun s => hwx s),
        hv g hg x y w hxy hwx hwy, (alt_vals (hYA hg) _ _ _).2.1] at h0
      linear_combination h0
    have r1 := rel a (b, false) (Ne.symm hb) hw hwb
    have r2 := rel (b, false) (c, false) (Ne.symm hbc) hwb hwc
    have r3 := rel a (c, false) (Ne.symm hc) hw hwc
    have : (2 : K) * g (.inl a, .inl (pt a), w) = 0 := by linear_combination r1 + r3 - r2
    exact (mul_eq_zero.1 this).resolve_left h2
  intro g hg
  have hall := triple_cases (fun x y z => ∀ g ∈ Y, g (x, y, z) = 0)
    (fun x y z h g hg => perm12 g hg _ _ _ (h g hg)) (fun x y z h g hg => perm23 g hg _ _ _ (h g hg))
    (fun a b c hab hac hbc g hg => hz g hg a b c hab hac hbc) one pair two three
  funext ⟨x, y, z⟩
  have hrep := (mem_Alt.1 (hYA hg)).2.2
  rw [Pi.zero_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [(alt_vals (hYA hg) z x x).2.2.1]; exact hrep z x
  by_cases hxz : x = z
  · subst hxz
    rw [(alt_vals (hYA hg) y x x).2.2.2.1]; exact hrep y x
  by_cases hyz : y = z
  · subst hyz
    exact hrep x y
  exact hall x y z hxy hxz hyz g hg

/-- **The alternating tensors of the orthogonal cube are simple** (`2 ≠ 0`, nine hyperbolic
classes): an `Ω`-invariant subspace of them is `0` or all of them. -/
theorem altO_simple (hYA : Y ≤ Alt) : Y = ⊥ ∨ Y = Alt := by
  by_cases hex : ∃ y ∈ Y, ∃ a b c : Lt m, a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
      y (.inl a, .inl b, .inl c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hab, hac, hbc, hv⟩ := hex
    obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, h, hh, v₁, v₂, v₃, hval⟩ :=
      conc6 hd hY h2 hm hy hab hac hbc
    have he := alt_eq_of_support (nL h₁₂) (nL h₁₃) (nL h₂₃) (hYA hh) v₁ v₂ v₃
    rw [hval] at he
    have hT : aT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y := mem_of_smul_mem' hv (he ▸ hh)
    exact le_antisymm hYA (alt_le_of_basis (aT_all hd hY h2 hm h₁₂ h₁₃ h₂₃ hT))
  · left
    push Not at hex
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    exact noval_alt hd hY h2 hm hYA (fun y hy a b c hab hac hbc => hex y hy a b c hab hac hbc) y hy

end NoVal


end GroupIso.W20Ax
