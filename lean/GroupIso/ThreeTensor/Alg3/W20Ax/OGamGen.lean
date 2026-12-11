import GroupIso.ThreeTensor.Alg3.W20Ax.OGamMove

/-!
# Generation of the contraction kernel on `Γ³V` of the orthogonal cube

In the standard orthogonal coordinates (`GroupIso.W15Ax`, `2 ≠ 0`, at least nine hyperbolic
classes), let `KG = GamP ⊓ ker c₁₂` be the invariant tensors with zero diagonal killed by the
contraction. `genG`: an `Ω`-invariant subspace `Y ≤ KG` containing one symmetrized basis tensor at
hyperbolic letters of distinct classes contains `KG`. Proof:

* `sT_free`: `Y` contains the symmetrized basis tensors without partner pairs (`OGamMove.lean`);
* `oT_pairH`, `oT_pairZ`, `oT_pairSame`: `Y` contains the differences of each orbit tensor with a
  partner pair and the matching multiple of the reference orbit tensor at the same third letter;
* `triple_cases_rep`: these cover all the non-diagonal triples, so every orbit tensor is an element
  of `Y` plus a vector supported on the reference triples (`decomp`);
* by `gam_decomp` a vector of `KG` is then an element of `Y` plus a vector of `KG` supported on the
  reference triples, which is zero (`ref_zero`).

This is the generation of the layer of type `ω₁ + ω₂` of `Γ³V` for the orthogonal groups in
characteristic three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The invariant tensors with zero diagonal killed by the contraction `c₁₂`. -/
noncomputable def KG (d : Fin k → K) : Submodule K (I3 (OL m k) → K) :=
  GamP ⊓ LinearMap.ker (W15Ax.c12 d)

/-! ## Non-diagonal triples -/

/-- **Non-diagonal triples**, up to permutation. -/
theorem triple_cases_rep (P : OL m k → OL m k → OL m k → Prop)
    (h12 : ∀ x y z, P x y z → P y x z) (h23 : ∀ x y z, P x y z → P x z y)
    (good : ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 → P (.inl a) (.inl b) (.inl c))
    (rep : ∀ a b : Lt m, a.1 ≠ b.1 → P (.inl a) (.inl a) (.inl b))
    (one : ∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, P (.inl a) (.inl b) (.inr z))
    (repZ : ∀ (a : Lt m) (z : Fin k), P (.inl a) (.inl a) (.inr z))
    (pairH : ∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) → P (.inl a) (.inl (pt a)) w)
    (pairSame : ∀ a : Lt m, P (.inl a) (.inl a) (.inl (pt a)))
    (two : ∀ (a : Lt m) (w z : Fin k), w ≠ z → P (.inl a) (.inr w) (.inr z))
    (pairZ : ∀ (z : Fin k) (w : OL m k), w ≠ .inr z → P (.inr z) (.inr z) w)
    (three : ∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → P (.inr u) (.inr w) (.inr z)) :
    ∀ x y z, ¬(x = y ∧ y = z) → P x y z := by
  have h13 : ∀ x y z, P x y z → P z y x := fun x y z h => h12 _ _ _ (h23 _ _ _ (h12 _ _ _ h))
  have hcls : ∀ a c : Lt m, c ≠ a → c ≠ pt a → ∀ s, (Sum.inl c : OL m k) ≠ .inl (a.1, s) := by
    intro a c h1 h2 s e
    rw [Sum.inl.injEq] at e
    rcases eq_or_eq_pt (show c.1 = a.1 by rw [e]) with e' | e'
    · exact h1 e'
    · exact h2 e'
  have ncl : ∀ a c : Lt m, c ≠ a → c ≠ pt a → c.1 ≠ a.1 := fun a c h1 h2 e => by
    rcases eq_or_eq_pt e with e' | e'
    · exact h1 e'
    · exact h2 e'
  intro x y z hd
  rcases x with a | u <;> rcases y with b | w <;> rcases z with c | v
  · by_cases hab : a = b
    · subst hab
      by_cases hca : c = a
      · subst hca; exact absurd ⟨rfl, rfl⟩ hd
      by_cases hcp : c = pt a
      · subst hcp; exact pairSame a
      exact rep a c (Ne.symm (ncl a c hca hcp))
    by_cases e1 : a.1 = b.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      by_cases hca : c = a
      · subst hca; exact h23 _ _ _ (pairSame c)
      by_cases hcp : c = pt a
      · subst hcp
        have := pairSame (pt a)
        rw [pt_pt] at this
        exact h13 _ _ _ this
      exact pairH a _ (hcls a c hca hcp)
    by_cases hca : c = a
    · subst hca; exact h23 _ _ _ (rep c b e1)
    by_cases hcb : c = b
    · subst hcb; exact h13 _ _ _ (rep c a (Ne.symm e1))
    by_cases hcp : c = pt a
    · subst hcp
      exact h23 _ _ _ (pairH a _ (hcls a b (fun e => hab e.symm) (fun e => e1 (by rw [e]; rfl))))
    by_cases hcq : c = pt b
    · subst hcq
      refine h23 _ _ _ (h13 _ _ _ (pairH b _ (hcls b a hab ?_)))
      intro e; exact e1 (by rw [e]; rfl)
    exact good a b c e1 (Ne.symm (ncl a c hca hcp)) (Ne.symm (ncl b c hcb hcq))
  · by_cases hab : a = b
    · subst hab; exact repZ a v
    by_cases e1 : a.1 = b.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      exact pairH a _ fun s => by simp
    exact one a b e1 v
  · refine h23 _ _ _ ?_
    by_cases hab : a = c
    · subst hab; exact repZ a w
    by_cases e1 : a.1 = c.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      exact pairH a _ fun s => by simp
    exact one a c e1 w
  · by_cases hwv : w = v
    · subst hwv; exact h13 _ _ _ (pairZ w _ (by simp))
    exact two a w v hwv
  · refine h23 _ _ _ (h13 _ _ _ ?_)
    by_cases hab : b = c
    · subst hab; exact repZ b u
    by_cases e1 : b.1 = c.1
    · have hb := eq_pt_of_cls e1 hab
      subst hb
      exact pairH b _ fun s => by simp
    exact one b c e1 u
  · by_cases huv : u = v
    · subst huv; exact h23 _ _ _ (pairZ u _ (by simp))
    exact h12 _ _ _ (two b u v huv)
  · by_cases huw : u = w
    · subst huw; exact pairZ u _ (by simp)
    exact h23 _ _ _ (h12 _ _ _ (two c u w huw))
  · by_cases huw : u = w
    · subst huw
      by_cases hwv : u = v
      · subst hwv; exact absurd ⟨rfl, rfl⟩ hd
      exact pairZ u _ (by simpa using Ne.symm hwv)
    by_cases huv : u = v
    · subst huv; exact h23 _ _ _ (pairZ u _ (by simpa using Ne.symm huw))
    by_cases hwv : w = v
    · subst hwv; exact h13 _ _ _ (pairZ w _ (by simpa using huw))
    exact three u w v huw huv hwv

theorem exists_fresh_w (hm : 9 ≤ m) (w : OL m k) :
    ∃ c e : Fin m, e ≠ c ∧ (∀ s, w ≠ .inl (c, s)) ∧ (∀ s, w ≠ .inl (e, s)) := by
  classical
  rcases w with ⟨j, t⟩ | z
  · obtain ⟨c, hc⟩ := exists_fresh [j].toFinset
      (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
    obtain ⟨e, he⟩ := exists_fresh [j, c].toFinset
      (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc he
    refine ⟨c, e, he.2, fun s h => ?_, fun s h => ?_⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hc h.1.symm
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact he.1 h.1.symm
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, fun s => by simp, fun s => by simp⟩

theorem oT_13 (x y z : OL m k) : (oT z y x : I3 (OL m k) → K) = oT x y z := by
  rw [← oT_12, oT_23, oT_12]

/-- The reference orbit tensor at `w`. -/
noncomputable abbrev oR (hm : 9 ≤ m) (w : OL m k) : I3 (OL m k) → K :=
  oT (.inl (refL (by omega) w)) (.inl (pt (refL (by omega) w))) w

/-! ## Generation -/

section Gen

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0) (hm : 9 ≤ m)

include hd hY h2 hm

/-- **The symmetrized basis tensors without partner pairs.** -/
theorem sT_free {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1) (h₂₃ : e₂.1 ≠ e₃.1)
    (he : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) :
    (∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 → sT (.inl a) (.inl b) (.inl c) ∈ Y) ∧
    (∀ a b : Lt m, a.1 ≠ b.1 → sT (.inl a) (.inl a) (.inl b) ∈ Y) ∧
    (∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, sT (.inl a) (.inl b) (.inr z) ∈ Y) ∧
    (∀ (a : Lt m) (z : Fin k), sT (.inl a) (.inl a) (.inr z) ∈ Y) ∧
    (∀ (a : Lt m) (w z : Fin k), w ≠ z → sT (.inl a) (.inr w) (.inr z) ∈ Y) ∧
    (∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → sT (.inr u) (.inr w) (.inr z) ∈ Y) := by
  have good : ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      sT (.inl a) (.inl b) (.inl c) ∈ Y := fun a b c hab hac hbc =>
    sT_good hd hY h2 hm h₁₂ h₁₃ h₂₃ he hab hac hbc
  have rep : ∀ a b : Lt m, a.1 ≠ b.1 → sT (.inl a) (.inl a) (.inl b) ∈ Y := by
    intro a b hab
    obtain ⟨u, -, hu, -, -⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    obtain ⟨hu1, hu2⟩ := hu
    exact sT_rep hd hY h2 (u := (u, false)) (by cls_ne') (nL (by cls_ne')) (nL (by cls_ne'))
      (good _ _ _ (by cls_ne') hab (by cls_ne'))
  have one : ∀ a b : Lt m, a.1 ≠ b.1 → ∀ z, sT (.inl a) (.inl b) (.inr z) ∈ Y := by
    intro a b hab z
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc he'
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨he1, he2⟩ := he'
    exact sT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne')) (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne'))
      (good _ _ _ hab (by cls_ne') (by cls_ne')) (good _ _ _ hab (by cls_ne') (by cls_ne'))
      (good _ _ _ hab (by cls_ne') (by cls_ne'))
  have repZ : ∀ (a : Lt m) (z : Fin k), sT (.inl a) (.inl a) (.inr z) ∈ Y := by
    intro a z
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he'
    exact sT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne')) (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne'))
      (rep _ _ (by cls_ne')) (rep _ _ (by cls_ne')) (rep _ _ (by cls_ne'))
  have two : ∀ (a : Lt m) (w z : Fin k), w ≠ z → sT (.inl a) (.inr w) (.inr z) ∈ Y := by
    intro a w z hwz
    obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he'
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    refine sT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z (by simp)
      (nL (by cls_ne')) (nL (by cls_ne')) (nL (by cls_ne')) hw
      (by simp) (by simp) (by simp) ?_ ?_ ?_
    all_goals rw [← sT_23]; exact one _ _ (by cls_ne') w
  have three : ∀ u w z : Fin k, u ≠ w → u ≠ z → w ≠ z → sT (.inr u) (.inr w) (.inr z) ∈ Y := by
    intro u w z huw huz hwz
    obtain ⟨c, e, -, -, hec⟩ := exists_fresh2 hm [] (by simp)
    have hu : (Sum.inr u : OL m k) ≠ .inr z := by simpa using huz
    have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
    refine sT_aniso hd hY h2 (c := (c, false)) (e := (e, false)) hec z hu
      (by simp) (by simp) (by simp) hw (by simp) (by simp) (by simp) ?_ ?_ ?_
    all_goals rw [← sT_13]; exact two _ _ _ (Ne.symm huw)
  exact ⟨good, rep, one, repZ, two, three⟩

/-- **Differences with the reference orbit tensors.** -/
theorem oT_pairs {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1) (h₂₃ : e₂.1 ≠ e₃.1)
    (he : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) :
    (∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) →
      oT (.inl a) (.inl (pt a)) w - oR hm w ∈ Y) ∧
    (∀ (z : Fin k) (w : OL m k), w ≠ .inr z →
      oT (.inr z) (.inr z) w - (d z / 2) • oR hm w ∈ Y) ∧
    (∀ a : Lt m, oT (.inl a) (.inl a) (.inl (pt a)) - oR hm (.inl a) ∈ Y) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨good, rep, one, repZ, two, three⟩ := sT_free hd hY h2 hm h₁₂ h₁₃ h₂₃ he
  have freeW : ∀ (w : OL m k) (x y : Lt m), x.1 ≠ y.1 → (∀ s, w ≠ .inl (x.1, s)) →
      (∀ s, w ≠ .inl (y.1, s)) → sT (.inl x) (.inl y) w ∈ Y := by
    intro w x y hxy hwx hwy
    rcases w with ⟨j, t⟩ | z
    · refine good x y (j, t) hxy (fun e => hwx t ?_) (fun e => hwy t ?_)
      · rw [e]
      · rw [e]
    · exact one x y hxy z
  have mixed : ∀ (z : Fin k) (w : OL m k), w ≠ .inr z → ∀ x : Lt m, (∀ s, w ≠ .inl (x.1, s)) →
      sT (.inl x) (.inr z) w ∈ Y := by
    intro z w hw x hwx
    rcases w with ⟨j, t⟩ | u
    · rw [← sT_23]
      exact one x (j, t) (fun e => hwx t (by rw [e])) z
    · exact two x z u (fun e => hw (by rw [e]))
  have D1 : ∀ (a : Lt m) (w : OL m k), (∀ s, w ≠ .inl (a.1, s)) →
      oT (.inl a) (.inl (pt a)) w - oR hm w ∈ Y := by
    intro a w hw
    have hwR := refC_spec hm2 w
    by_cases hc : a.1 = (refL hm2 w).1
    · rcases eq_or_eq_pt hc with e | e
      · rw [e, sub_self]; exact Y.zero_mem
      · rw [e, pt_pt, oT_12, sub_self]; exact Y.zero_mem
    have hwa : w ≠ .inl a := hw a.2
    have hwr : w ≠ .inl (refL hm2 w) := hwR false
    have hwr' : w ≠ .inl (pt (refL hm2 w)) := hwR true
    have hwa' : w ≠ .inl (pt a) := hw (pt a).2
    have := sT_pairH hd hY h2 (a := a) (b := refL hm2 w) hc hwa hwr
      (freeW w _ _ hc hw (fun s => hwR s))
      (freeW w _ _ (Ne.symm hc) (fun s => hwR s) hw)
    simp only [sT] at this
    rw [sT_eq_oT (by simp [ne_pt]) (Ne.symm hwr) (Ne.symm hwr'),
      sT_eq_oT (by simp [ne_pt]) (Ne.symm hwa) (Ne.symm hwa')] at this
    have h' := Y.neg_mem this
    rwa [neg_sub] at h'
  refine ⟨D1, ?_, ?_⟩
  · intro z w hw
    obtain ⟨c, e, hec, hwc, hwe⟩ := exists_fresh_w hm w
    have := sT_pairZ hd hY h2 (c := (c, false)) (e := (e, false)) hec z hw (hwe true) (hwe false)
      (hwc true) (mixed z w hw _ (fun s => hwc s)) (by rw [sT_12]; exact mixed z w hw _ hwc)
      (mixed z w hw _ hwe) (freeW w _ _ hec hwe hwc) (mixed z w hw _ (fun s => hwe s))
      (freeW w _ _ hec (fun s => hwe s) hwc)
    have hzw : (Sum.inr z : OL m k) ≠ w := Ne.symm hw
    simp only [sT] at this
    rw [sT_eq_oT (x := .inl (c, false)) (y := .inl (pt (c, false))) (z := w) (by simp [ne_pt])
      (Ne.symm (hwc false)) (Ne.symm (hwc true)), sT_rep_eq hzw] at this
    have hD := D1 (c, false) w hwc
    have key := Y.smul_mem (-(d z / 2)) (Y.sub_mem this hD)
    have hdz : d z ≠ 0 := hd z
    convert key using 1
    funext ι
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · intro a
    obtain ⟨b, c, hb, hc, hbc⟩ := exists_fresh2 hm [a.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
    have hab : a.1 ≠ (b, false).1 := Ne.symm hb
    have hac : a.1 ≠ (c, false).1 := Ne.symm hc
    have hbc' : (b, false).1 ≠ (c, false).1 := Ne.symm hbc
    have ncl : ∀ x y : Lt m, x.1 ≠ y.1 → ∀ s, (Sum.inl x : OL m k) ≠ .inl (y.1, s) :=
      fun x y h s e => h (by rw [Sum.inl.injEq] at e; rw [e])
    -- the hypothesis of `sT_pairSame`
    have h₁ : sT (.inl (b, false)) (.inl (pt a)) (.inl a) -
        sT (.inl (c, false)) (.inl (pt (c, false))) (.inl (b, false)) ∈ Y := by
      have d1 := D1 a (.inl (b, false)) (ncl _ _ (Ne.symm hab))
      have d2 := D1 (c, false) (.inl (b, false)) (ncl _ _ hbc')
      simp only [sT]
      rw [sT_eq_oT (nL (by cls_ne')) (nL (by cls_ne')) (by simp [pt_ne]),
        sT_eq_oT (by simp [ne_pt]) (nL (by cls_ne')) (nL (by cls_ne'))]
      have e : (oT (.inl (b, false)) (.inl (pt a)) (.inl a) : I3 (OL m k) → K) =
          oT (.inl a) (.inl (pt a)) (.inl (b, false)) := by rw [oT_13, oT_12]
      rw [e]
      have := Y.sub_mem d1 d2
      convert this using 1; abel
    have := sT_pairSame hd hY h2 hab hac hbc' h₁ (rep a (pt (b, false)) hab)
    rw [sT_23] at this
    simp only [sT] at this
    rw [sT_rep_eq (by simp [ne_pt]),
      sT_eq_oT (by simp [ne_pt]) (nL (by cls_ne')) (nL (by cls_ne')),
      sT_eq_oT (by simp [ne_pt]) (nL (by cls_ne')) (nL (by cls_ne'))] at this
    have d1 := D1 (b, false) (.inl a) (ncl _ _ hab)
    have d2 := D1 (c, false) (.inl a) (ncl _ _ hac)
    have key := Y.smul_mem (2 : K)⁻¹ (Y.add_mem (Y.add_mem this d1) d2)
    convert key using 1
    funext ι
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **Every orbit tensor is an element of `Y` plus a vector supported on the reference
triples.** -/
theorem decomp {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1) (h₂₃ : e₂.1 ≠ e₃.1)
    (he : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) :
    ∀ x y z : OL m k, ¬(x = y ∧ y = z) →
      ∃ A ∈ Y, ∃ B, RefSupp (by omega : 2 ≤ m) B ∧ oT x y z = A + B := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨good, rep, one, repZ, two, three⟩ := sT_free hd hY h2 hm h₁₂ h₁₃ h₂₃ he
  obtain ⟨D1, D2, D3⟩ := oT_pairs hd hY h2 hm h₁₂ h₁₃ h₂₃ he
  have free : ∀ x y z : OL m k, oT x y z ∈ Y →
      ∃ A ∈ Y, ∃ B, RefSupp hm2 B ∧ (oT x y z : I3 (OL m k) → K) = A + B :=
    fun x y z h => ⟨_, h, 0, refSupp_zero hm2, by rw [add_zero]⟩
  have free2 : ∀ x z : OL m k, x ≠ z → sT x x z ∈ Y →
      ∃ A ∈ Y, ∃ B, RefSupp hm2 B ∧ (oT x x z : I3 (OL m k) → K) = A + B := by
    intro x z hxz h
    rw [sT, sT_rep_eq hxz] at h
    exact free _ _ _ (mem_of_smul_mem' h2 h)
  refine triple_cases_rep (fun x y z => ∃ A ∈ Y, ∃ B, RefSupp hm2 B ∧
      (oT x y z : I3 (OL m k) → K) = A + B)
    (fun x y z h => by rw [oT_12]; exact h) (fun x y z h => by rw [oT_23]; exact h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c hab hac hbc
    have := good a b c hab hac hbc
    rw [sT, sT_eq_oT (nL hab) (nL hac) (nL hbc)] at this
    exact free _ _ _ this
  · intro a b hab
    exact free2 _ _ (nL hab) (rep a b hab)
  · intro a b hab z
    have := one a b hab z
    rw [sT, sT_eq_oT (nL hab) (by simp) (by simp)] at this
    exact free _ _ _ this
  · intro a z
    exact free2 _ _ (by simp) (repZ a z)
  · intro a w hw
    exact ⟨_, D1 a w hw, _, refSupp_oT hm2 w, by rw [sub_add_cancel]⟩
  · intro a
    exact ⟨_, D3 a, _, refSupp_oT hm2 (.inl a), by rw [sub_add_cancel]⟩
  · intro a w z hwz
    have := two a w z hwz
    rw [sT, sT_eq_oT (by simp) (by simp) (by simpa using hwz)] at this
    exact free _ _ _ this
  · intro z w hw
    exact ⟨_, D2 z w hw, _, refSupp_smul _ (refSupp_oT hm2 w), by rw [sub_add_cancel]⟩
  · intro u w z huw huz hwz
    have := three u w z huw huz hwz
    rw [sT, sT_eq_oT (by simpa using huw) (by simpa using huz) (by simpa using hwz)] at this
    exact free _ _ _ this

/-- **Generation of the contraction kernel on `Γ³V`**: an `Ω`-invariant `Y ≤ KG` containing one
symmetrized basis tensor at hyperbolic letters of distinct classes contains `KG`. -/
theorem genG (hYK : Y ≤ KG d) {e₁ e₂ e₃ : Lt m} (h₁₂ : e₁.1 ≠ e₂.1) (h₁₃ : e₁.1 ≠ e₃.1)
    (h₂₃ : e₂.1 ≠ e₃.1) (he : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y) : KG d ≤ Y := by
  classical
  have hm2 : 2 ≤ m := by omega
  intro f hf
  obtain ⟨⟨hfG, hfd⟩, hfc⟩ := hf
  have hdiag : ∀ i, f (i, i, i) = 0 := mem_ker_diagL.1 hfd
  have hch : ∀ ι : I3 (OL m k), ∃ A B : I3 (OL m k) → K, RefSupp hm2 B ∧
      (¬(ι.1 = ι.2.1 ∧ ι.2.1 = ι.2.2) → A ∈ Y ∧ oT ι.1 ι.2.1 ι.2.2 = A + B) := by
    intro ι
    by_cases hι : ι.1 = ι.2.1 ∧ ι.2.1 = ι.2.2
    · exact ⟨0, 0, refSupp_zero hm2, fun h => absurd hι h⟩
    · obtain ⟨A, hA, B, hB, e⟩ := decomp hd hY h2 hm h₁₂ h₁₃ h₂₃ he _ _ _ hι
      exact ⟨A, B, hB, fun _ => ⟨hA, e⟩⟩
  choose A B hAB using hch
  set c : I3 (OL m k) → K := fun ι => if NonDec rkO ι then f ι else 0 with hcdef
  have hc0 : ∀ ι : I3 (OL m k), ι.1 = ι.2.1 ∧ ι.2.1 = ι.2.2 → c ι = 0 := by
    intro ι hι
    obtain ⟨x, y, z⟩ := ι
    obtain ⟨e1, e2⟩ := hι
    simp only at e1 e2
    subst e1; subst e2
    simp only [hcdef, hdiag, ite_self]
  set f' := ∑ ι, c ι • A ι with hf'
  have hf'Y : f' ∈ Y := Y.sum_mem fun ι _ => by
    by_cases hι : ι.1 = ι.2.1 ∧ ι.2.1 = ι.2.2
    · rw [hc0 ι hι, zero_smul]; exact Y.zero_mem
    · exact Y.smul_mem _ ((hAB ι).2 hι).1
  have hdec := gam_decomp rkO_inj hfG
  have hh : f - f' = ∑ ι, c ι • B ι := by
    conv_lhs => rw [hdec]
    rw [hf', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ι _ => ?_
    by_cases hι : ι.1 = ι.2.1 ∧ ι.2.1 = ι.2.2
    · have := hc0 ι hι
      simp only [hcdef] at this
      simp only [hcdef, this, zero_smul, sub_zero]
    · rw [((hAB ι).2 hι).2, smul_add, add_sub_cancel_left]
  have hR : RefSupp hm2 (f - f') := by
    rw [hh]; exact refSupp_sum _ fun ι _ => refSupp_smul _ (hAB ι).1
  have hK : f - f' ∈ KG d := (KG d).sub_mem ⟨⟨hfG, hfd⟩, hfc⟩ (hYK hf'Y)
  have h0 := ref_zero h2 hm2 hK.1.1 (LinearMap.mem_ker.1 hK.2) hR
  rw [sub_eq_zero.1 h0]
  exact hf'Y

end Gen

end GroupIso.W20Ax
