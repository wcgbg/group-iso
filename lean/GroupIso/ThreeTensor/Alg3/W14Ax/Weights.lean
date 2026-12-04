import GroupIso.ThreeTensor.Alg3.W14Ax.Sp

/-!
# Weight spaces of the symplectic cube

The weights of the basis tensors `e_x ⊗ e_y ⊗ e_z` of `V^{⊗3}`, `V` the natural module of
`Sp_{2m}`, are of four kinds (`cubic:highest-weight-setup`, `cubic:weight-multiplicities` for the patterns `111`, `112`,
`123`):

* `ε_a + ε_b + ε_c` with `a, b, c` of distinct classes: the six permutations of `(a, b, c)`
  (`eq_of_wt_T1`);
* `2ε_a + ε_b`: the three permutations of `(a, a, b)` (`eq_of_wt_T2`);
* `3ε_a`: only `(a, a, a)` (`eq_of_wt_T3`);
* `ε_a`, the weight of the natural module: the triples `Form4 a` made of `a` and a pair of
  partners `b, b'` (`form4_of_wt`).

Here `ε_a` is `wz a` (for `a = (i, true)` it is `-ε_i`). A triple without a pair of partners
(`NoPair`) has, at the class of each of its letters, the weight `±` (the multiplicity of the
letter) (`wt_fst_of_noPair` and its two companions). The derivation of a root vector shifts weights
by its root (`supp_dv`).

These weight computations replace the multiplicity table `(***)` of `cubic:weight-multiplicities` in the
symplectic case. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The sign of a letter, as an integer. -/
def sgz (u : Lt m) : ℤ := if u.2 then -1 else 1

theorem wz_apply (u : Lt m) (i : Fin m) : wz u i = if u.1 = i then sgz u else 0 := rfl

theorem sgz_cases' (u : Lt m) : sgz u = 1 ∨ sgz u = -1 := by unfold sgz; cases u.2 <;> simp

theorem letter_eq {u v : Lt m} (h1 : u.1 = v.1) (h2 : sgz u = sgz v) : u = v := by
  obtain ⟨i, s⟩ := u; obtain ⟨j, t⟩ := v
  simp only at h1; subst h1
  cases s <;> cases t <;> simp_all [sgz]

theorem sgz_pt (u : Lt m) : sgz (pt u) = -sgz u := by
  obtain ⟨i, s⟩ := u; cases s <;> simp [sgz, pt]

theorem wz_self (u : Lt m) : wz u u.1 = sgz u := by simp [wz_apply]

theorem wz_of_eq {u : Lt m} {i : Fin m} (h : u.1 = i) : wz u i = sgz u := by
  simp [wz_apply, h]

theorem wz_of_ne {u : Lt m} {i : Fin m} (h : u.1 ≠ i) : wz u i = 0 := by
  simp [wz_apply, h]

theorem wz_inj {a b : Lt m} (h : wz a = wz b) : a = b := by
  have h1 := congrFun h a.1
  rw [wz_self] at h1
  by_cases hc : b.1 = a.1
  · rw [wz_of_eq hc] at h1; exact letter_eq hc.symm h1
  · rw [wz_of_ne hc] at h1; rcases sgz_cases' a with h' | h' <;> omega

/-- The third position of `Form4 a ι` is `a` and the other two are partners, or similarly with
`a` in another position: the triples of weight `ε_a`. -/
def Form4 (a : Lt m) (ι : I3 (Lt m)) : Prop :=
  (ι.1 = a ∧ ι.2.2 = pt ι.2.1) ∨ (ι.2.1 = a ∧ ι.2.2 = pt ι.1) ∨ (ι.2.2 = a ∧ ι.2.1 = pt ι.1)

/-- No two positions hold partner letters. -/
def NoPair (ι : I3 (Lt m)) : Prop :=
  ι.2.1 ≠ pt ι.1 ∧ ι.2.2 ≠ pt ι.1 ∧ ι.2.2 ≠ pt ι.2.1

theorem form4_or_noPair (ι : I3 (Lt m)) : (∃ a, Form4 a ι) ∨ NoPair ι := by
  obtain ⟨x, y, z⟩ := ι
  by_cases h1 : y = pt x
  · exact Or.inl ⟨z, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
  by_cases h2 : z = pt x
  · exact Or.inl ⟨y, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  by_cases h3 : z = pt y
  · exact Or.inl ⟨x, Or.inl ⟨rfl, h3⟩⟩
  exact Or.inr ⟨h1, h2, h3⟩

theorem wt_of_form4 {a : Lt m} {ι : I3 (Lt m)} (h : Form4 a ι) : wt ι = wz a := by
  obtain ⟨x, y, z⟩ := ι
  funext i
  simp only [wt]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h1 <;>
    rw [h2, wz_pt] <;> simp

theorem not_form4_of_noPair {a : Lt m} {ι : I3 (Lt m)} (hn : NoPair ι) : ¬Form4 a ι := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨h1, h2, h3⟩ := hn
  rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> simp_all

theorem form4_unique {a b : Lt m} {ι : I3 (Lt m)} (ha : Form4 a ι) (hb : Form4 b ι) : a = b :=
  wz_inj ((wt_of_form4 ha).symm.trans (wt_of_form4 hb))

/-! ## Triples without partners -/

theorem eq_of_same_class {u v : Lt m} (h : u.1 = v.1) (hp : u ≠ pt v) : u = v := by
  rcases eq_or_eq_pt h with h' | h'
  · exact h'
  · exact absurd h' hp

/-- The indicator `[u = v]` as an integer. -/
def ind (u v : Lt m) : ℤ := if u = v then 1 else 0

theorem wz_eq_of_noPair {u v : Lt m} (hp : u ≠ pt v) : wz u v.1 = sgz v * ind u v := by
  by_cases h : u.1 = v.1
  · have e := eq_of_same_class h hp
    subst e
    simp [wz_self, ind]
  · have e : u ≠ v := fun e => h (by rw [e])
    simp [wz_of_ne h, ind, e]

theorem wt_fst_of_noPair {ι : I3 (Lt m)} (hn : NoPair ι) :
    wt ι ι.1.1 = sgz ι.1 * (1 + ind ι.2.1 ι.1 + ind ι.2.2 ι.1) := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨h1, h2, h3⟩ := hn
  simp only [wt, wz_self, wz_eq_of_noPair h1, wz_eq_of_noPair h2]
  ring

theorem wt_snd_of_noPair {ι : I3 (Lt m)} (hn : NoPair ι) :
    wt ι ι.2.1.1 = sgz ι.2.1 * (ind ι.1 ι.2.1 + 1 + ind ι.2.2 ι.2.1) := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨h1, h2, h3⟩ := hn
  have h1' : x ≠ pt y := fun e => h1 (by rw [e, pt_pt])
  simp only [wt, wz_self, wz_eq_of_noPair h1', wz_eq_of_noPair h3]
  ring

theorem wt_thd_of_noPair {ι : I3 (Lt m)} (hn : NoPair ι) :
    wt ι ι.2.2.1 = sgz ι.2.2 * (ind ι.1 ι.2.2 + ind ι.2.1 ι.2.2 + 1) := by
  obtain ⟨x, y, z⟩ := ι
  obtain ⟨h1, h2, h3⟩ := hn
  have h2' : x ≠ pt z := fun e => h2 (by rw [e, pt_pt])
  have h3' : y ≠ pt z := fun e => h3 (by rw [e, pt_pt])
  simp only [wt, wz_self, wz_eq_of_noPair h2', wz_eq_of_noPair h3']
  ring

theorem ind_cases (u v : Lt m) : (ind u v = 1 ∧ u = v) ∨ (ind u v = 0 ∧ u ≠ v) := by
  unfold ind; by_cases h : u = v <;> simp [h]

theorem ind_symm (u v : Lt m) : ind u v = ind v u := by
  unfold ind; by_cases h : u = v <;> simp [h, eq_comm]

theorem ind_01 (u v : Lt m) : ind u v = 0 ∨ ind u v = 1 := by
  unfold ind; by_cases h : u = v <;> simp [h]

theorem ind_eq_one {u v : Lt m} (h : ind u v = 1) : u = v := by
  unfold ind at h; by_cases h' : u = v
  · exact h'
  · simp [h'] at h

theorem ind_self (u : Lt m) : ind u u = 1 := by simp [ind]

/-- At the class of a letter `u` of a triple without partners, the weight is
`sgz u · k` with `1 ≤ k ≤ 3`; so a weight vanishing there is impossible. -/
theorem class_eq_of_wt {u : Lt m} {k : ℤ} {μ : Fin m → ℤ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (h : μ u.1 = sgz u * k) {a : Lt m} (hμ : μ u.1 = wz a u.1) : a.1 = u.1 := by
  by_contra hc
  rw [wz_of_ne hc] at hμ
  rcases sgz_cases' u with hu | hu <;> rw [hu] at h <;> omega

/-! ## The four kinds of weights -/

/-- **Triples of weight `ε_a`** are the triples `Form4 a`. -/
theorem form4_of_wt {a : Lt m} {ι : I3 (Lt m)} (h : wt ι = wz a) : Form4 a ι := by
  rcases form4_or_noPair ι with ⟨b, hb⟩ | hn
  · rw [wt_of_form4 hb] at h; rwa [← wz_inj h]
  exfalso
  obtain ⟨x, y, z⟩ := ι
  have e1 := wt_fst_of_noPair hn
  have e2 := wt_snd_of_noPair hn
  have e3 := wt_thd_of_noPair hn
  simp only at e1 e2 e3
  obtain ⟨h1, h2, h3⟩ := hn
  simp only at h1 h2 h3
  have := ind_01 y x; have := ind_01 z x; have := ind_01 x y; have := ind_01 z y
  have := ind_01 x z; have := ind_01 y z
  have cx := class_eq_of_wt (by omega) (by omega) e1 (congrFun h x.1)
  have cy := class_eq_of_wt (by omega) (by omega) e2 (congrFun h y.1)
  have cz := class_eq_of_wt (by omega) (by omega) e3 (congrFun h z.1)
  have hyx : y = x := eq_of_same_class (cy.symm.trans cx) h1
  have hzx : z = x := eq_of_same_class (cz.symm.trans cx) h2
  have key := (congrFun h x.1).symm.trans e1
  rw [hyx, hzx, ind_self, wz_of_eq cx] at key
  rcases sgz_cases' x with hu | hu <;> rcases sgz_cases' a with ha | ha <;>
    rw [hu, ha] at key <;> omega

/-- **Triples of weight `3ε_a`**: only `(a, a, a)`. -/
theorem eq_of_wt_T3 {a : Lt m} {ι : I3 (Lt m)} (h : wt ι = fun i => 3 * wz a i) :
    ι = (a, a, a) := by
  rcases form4_or_noPair ι with ⟨b, hb⟩ | hn
  · rw [wt_of_form4 hb] at h
    have := congrFun h a.1
    simp only [wz_self] at this
    by_cases hc : b.1 = a.1
    · rw [wz_of_eq hc] at this
      rcases sgz_cases' a with ha | ha <;> rcases sgz_cases' b with hb' | hb' <;> omega
    · rw [wz_of_ne hc] at this
      rcases sgz_cases' a with ha | ha <;> omega
  obtain ⟨x, y, z⟩ := ι
  have e1 := wt_fst_of_noPair hn
  have e2 := wt_snd_of_noPair hn
  have e3 := wt_thd_of_noPair hn
  simp only at e1 e2 e3
  obtain ⟨h1, h2, h3⟩ := hn
  simp only at h1 h2 h3
  have := ind_01 y x; have := ind_01 z x; have := ind_01 x y; have := ind_01 z y
  have := ind_01 x z; have := ind_01 y z
  have h' : ∀ i, wt (x, y, z) i = 3 * wz a i := fun i => by rw [h]
  have cx : a.1 = x.1 := by
    by_contra hc
    have := h' x.1; rw [wz_of_ne hc, e1] at this
    rcases sgz_cases' x with hu | hu <;> rw [hu] at this <;> omega
  have cy : a.1 = y.1 := by
    by_contra hc
    have := h' y.1; rw [wz_of_ne hc, e2] at this
    rcases sgz_cases' y with hu | hu <;> rw [hu] at this <;> omega
  have cz : a.1 = z.1 := by
    by_contra hc
    have := h' z.1; rw [wz_of_ne hc, e3] at this
    rcases sgz_cases' z with hu | hu <;> rw [hu] at this <;> omega
  have hyx : y = x := eq_of_same_class (cy.symm.trans cx) h1
  have hzx : z = x := eq_of_same_class (cz.symm.trans cx) h2
  have := h' x.1
  rw [e1, hyx, hzx, ind_self, wz_of_eq cx] at this
  have hs : sgz x = sgz a := by
    rcases sgz_cases' x with hu | hu <;> rcases sgz_cases' a with ha | ha <;>
      rw [hu, ha] at this ⊢ <;> omega
  rw [hyx, hzx, letter_eq cx.symm hs]

theorem ind_eq_zero {u v : Lt m} (h : ind u v = 0) : u ≠ v := by
  unfold ind at h; intro e; simp [e] at h

theorem ind_of_ne {u v : Lt m} (h : u ≠ v) : ind u v = 0 := by simp [ind, h]

theorem pos_T2 {a b u : Lt m} (hab : a.1 ≠ b.1) {k : ℤ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hμ : 2 * wz a u.1 + wz b u.1 = sgz u * k) : (u = a ∧ k = 2) ∨ (u = b ∧ k = 1) := by
  by_cases ha : a.1 = u.1
  · rw [wz_of_eq ha, wz_of_ne (fun e => hab (ha.trans e.symm))] at hμ
    left
    have hk : k = 2 := by
      rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' a with ha' | ha' <;>
        rw [hu, ha'] at hμ <;> omega
    refine ⟨letter_eq ha.symm ?_, hk⟩
    rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' a with ha' | ha' <;>
      rw [hu, ha'] at hμ ⊢ <;> omega
  · rw [wz_of_ne ha] at hμ
    by_cases hb : b.1 = u.1
    · rw [wz_of_eq hb] at hμ
      right
      have hk : k = 1 := by
        rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' b with hb' | hb' <;>
          rw [hu, hb'] at hμ <;> omega
      refine ⟨letter_eq hb.symm ?_, hk⟩
      rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' b with hb' | hb' <;>
        rw [hu, hb'] at hμ ⊢ <;> omega
    · rw [wz_of_ne hb] at hμ
      rcases sgz_cases' u with hu | hu <;> rw [hu] at hμ <;> omega

/-- **Triples of weight `2ε_a + ε_b`**: the permutations of `(a, a, b)`. -/
theorem eq_of_wt_T2 {a b : Lt m} (hab : a.1 ≠ b.1) {ι : I3 (Lt m)}
    (h : wt ι = fun i => 2 * wz a i + wz b i) :
    ι = (a, a, b) ∨ ι = (a, b, a) ∨ ι = (b, a, a) := by
  have hba : b ≠ a := ne_of_fst_ne (Ne.symm hab)
  rcases form4_or_noPair ι with ⟨c, hc⟩ | hn
  · rw [wt_of_form4 hc] at h
    exfalso
    have := congrFun h a.1
    simp only [wz_self, wz_of_ne (Ne.symm hab)] at this
    by_cases hc' : c.1 = a.1
    · rw [wz_of_eq hc'] at this
      rcases sgz_cases' a with ha | ha <;> rcases sgz_cases' c with hb' | hb' <;> omega
    · rw [wz_of_ne hc'] at this
      rcases sgz_cases' a with ha | ha <;> omega
  obtain ⟨x, y, z⟩ := ι
  have e1 := (congrFun h x.1).symm.trans (wt_fst_of_noPair hn)
  have e2 := (congrFun h y.1).symm.trans (wt_snd_of_noPair hn)
  have e3 := (congrFun h z.1).symm.trans (wt_thd_of_noPair hn)
  simp only at e1 e2 e3
  have := ind_01 y x; have := ind_01 z x; have := ind_01 x y; have := ind_01 z y
  have := ind_01 x z; have := ind_01 y z
  rcases pos_T2 hab (by omega) (by omega) e1 with ⟨rfl, k1⟩ | ⟨rfl, k1⟩ <;>
  rcases pos_T2 hab (by omega) (by omega) e2 with ⟨rfl, k2⟩ | ⟨rfl, k2⟩ <;>
  rcases pos_T2 hab (by omega) (by omega) e3 with ⟨rfl, k3⟩ | ⟨rfl, k3⟩ <;>
  simp only [ind_self, ind_of_ne hba, ind_of_ne (Ne.symm hba)] at k1 k2 k3 <;>
  first | omega | simp

theorem pos_T1 {a b c u : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) {k : ℤ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hμ : wz a u.1 + wz b u.1 + wz c u.1 = sgz u * k) :
    k = 1 ∧ (u = a ∨ u = b ∨ u = c) := by
  by_cases ha : a.1 = u.1
  · rw [wz_of_eq ha, wz_of_ne (fun e => hab (ha.trans e.symm)),
      wz_of_ne (fun e => hac (ha.trans e.symm))] at hμ
    have hk : k = 1 := by
      rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' a with ha' | ha' <;>
        rw [hu, ha'] at hμ <;> omega
    refine ⟨hk, Or.inl (letter_eq ha.symm ?_)⟩
    rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' a with ha' | ha' <;>
      rw [hu, ha'] at hμ ⊢ <;> omega
  rw [wz_of_ne ha] at hμ
  by_cases hb : b.1 = u.1
  · rw [wz_of_eq hb, wz_of_ne (fun e => hbc (hb.trans e.symm))] at hμ
    have hk : k = 1 := by
      rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' b with ha' | ha' <;>
        rw [hu, ha'] at hμ <;> omega
    refine ⟨hk, Or.inr (Or.inl (letter_eq hb.symm ?_))⟩
    rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' b with ha' | ha' <;>
      rw [hu, ha'] at hμ ⊢ <;> omega
  rw [wz_of_ne hb] at hμ
  by_cases hc : c.1 = u.1
  · rw [wz_of_eq hc] at hμ
    have hk : k = 1 := by
      rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' c with ha' | ha' <;>
        rw [hu, ha'] at hμ <;> omega
    refine ⟨hk, Or.inr (Or.inr (letter_eq hc.symm ?_))⟩
    rcases sgz_cases' u with hu | hu <;> rcases sgz_cases' c with ha' | ha' <;>
      rw [hu, ha'] at hμ ⊢ <;> omega
  rw [wz_of_ne hc] at hμ
  rcases sgz_cases' u with hu | hu <;> rw [hu] at hμ <;> omega

/-- **Triples of weight `ε_a + ε_b + ε_c`** (distinct classes): the six permutations. -/
theorem eq_of_wt_T1 {a b c : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {ι : I3 (Lt m)} (h : wt ι = fun i => wz a i + wz b i + wz c i) :
    ι = (a, b, c) ∨ ι = (a, c, b) ∨ ι = (b, a, c) ∨ ι = (b, c, a) ∨ ι = (c, a, b) ∨
      ι = (c, b, a) := by
  have hab' : a ≠ b := ne_of_fst_ne hab
  have hac' : a ≠ c := ne_of_fst_ne hac
  have hbc' : b ≠ c := ne_of_fst_ne hbc
  rcases form4_or_noPair ι with ⟨d, hd⟩ | hn
  · rw [wt_of_form4 hd] at h
    exfalso
    have h1 := congrFun h a.1
    have h2 := congrFun h b.1
    simp only [wz_self, wz_of_ne (Ne.symm hab), wz_of_ne (Ne.symm hac), wz_of_ne hab,
      wz_of_ne (Ne.symm hbc)] at h1 h2
    by_cases hd' : d.1 = a.1
    · rw [wz_of_ne (fun e => hab (hd'.symm.trans e))] at h2
      rcases sgz_cases' b with hb | hb <;> omega
    · rw [wz_of_ne hd'] at h1
      rcases sgz_cases' a with ha | ha <;> omega
  obtain ⟨x, y, z⟩ := ι
  have e1 := (congrFun h x.1).symm.trans (wt_fst_of_noPair hn)
  have e2 := (congrFun h y.1).symm.trans (wt_snd_of_noPair hn)
  have e3 := (congrFun h z.1).symm.trans (wt_thd_of_noPair hn)
  simp only at e1 e2 e3
  have := ind_01 y x; have := ind_01 z x; have := ind_01 x y; have := ind_01 z y
  have := ind_01 x z; have := ind_01 y z
  obtain ⟨k1, hx⟩ := pos_T1 hab hac hbc (by omega) (by omega) e1
  obtain ⟨k2, hy⟩ := pos_T1 hab hac hbc (by omega) (by omega) e2
  have hyx : y ≠ x := ind_eq_zero (by omega)
  have hzx : z ≠ x := ind_eq_zero (by omega)
  have hzy : z ≠ y := ind_eq_zero (by omega)
  obtain ⟨-, hz⟩ := pos_T1 hab hac hbc (by omega) (by omega) e3
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

/-! ## Weight vectors and root vectors -/

/-- `f` is supported on the weight space of weight `μ`. -/
def Supp (μ : Fin m → ℤ) (f : I3 (Lt m) → K) : Prop := ∀ ι, wt ι ≠ μ → f ι = 0

/-- **A derivation shifting letter weights by `δ` shifts the weights of the cube by `δ`.** -/
theorem supp_dv {X : Matrix (Lt m) (Lt m) K} {δ : Fin m → ℤ}
    (hX : ∀ x u, X x u ≠ 0 → wz x = wz u + δ) {μ : Fin m → ℤ} {f : I3 (Lt m) → K}
    (hf : Supp μ f) : Supp (μ + δ) (dv X *ᵥ f) := by
  intro ι hι
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun κ _ => ?_
  by_cases hκ : wt κ = μ
  · obtain ⟨x, y, z⟩ := ι
    obtain ⟨u, v, w⟩ := κ
    have key : ∀ (x' y' z' : Lt m), wz x' = wz u + δ → y' = v → z' = w → x' = x → y' = y →
        z' = z → False := by
      intro x' y' z' h1 h2 h3 h4 h5 h6
      subst h2 h3 h4 h5 h6
      apply hι; rw [← hκ]; funext i; simp only [wt, Pi.add_apply, h1]; ring
    have key2 : ∀ (y' : Lt m), wz y' = wz v + δ → x = u → z = w → y' = y → False := by
      intro y' h1 h2 h3 h4
      subst h2 h3 h4
      apply hι; rw [← hκ]; funext i; simp only [wt, Pi.add_apply, h1]; ring
    have key3 : ∀ (z' : Lt m), wz z' = wz w + δ → x = u → y = v → z' = z → False := by
      intro z' h1 h2 h3 h4
      subst h2 h3 h4
      apply hι; rw [← hκ]; funext i; simp only [wt, Pi.add_apply, h1]; ring
    simp only [dv, Matrix.add_apply, kr_apply, Matrix.one_apply]
    have t1 : X x u * ((if y = v then (1 : K) else 0) * (if z = w then 1 else 0)) = 0 := by
      by_cases hxu : X x u = 0
      · simp [hxu]
      by_cases h2 : y = v <;> by_cases h3 : z = w <;> simp [h2, h3]
      exact (key x y z (hX x u hxu) h2 h3 rfl rfl rfl).elim
    have t2 : (if x = u then (1 : K) else 0) * (X y v * (if z = w then 1 else 0)) = 0 := by
      by_cases hxu : X y v = 0
      · simp [hxu]
      by_cases h2 : x = u <;> by_cases h3 : z = w <;> simp [h2, h3]
      exact (key2 y (hX y v hxu) h2 h3 rfl).elim
    have t3 : (if x = u then (1 : K) else 0) * ((if y = v then 1 else 0) * X z w) = 0 := by
      by_cases hxu : X z w = 0
      · simp [hxu]
      by_cases h2 : x = u <;> by_cases h3 : y = v <;> simp [h2, h3]
      exact (key3 z (hX z w hxu) h2 h3 rfl).elim
    rw [t1, t2, t3]; ring
  · rw [hf κ hκ, mul_zero]

theorem rv_shift (a b : Lt m) :
    ∀ x u, (rv a b : Matrix (Lt m) (Lt m) K) x u ≠ 0 → wz x = wz u + (wz a - wz b) := by
  intro x u hxu
  rw [rv_apply] at hxu
  by_cases h1 : a = x ∧ b = u
  · obtain ⟨rfl, rfl⟩ := h1; abel
  by_cases h2 : pt b = x ∧ pt a = u
  · obtain ⟨rfl, rfl⟩ := h2; rw [wz_pt, wz_pt]; abel
  · simp [h1, h2] at hxu

theorem lv_shift (a : Lt m) :
    ∀ x u, (lv a : Matrix (Lt m) (Lt m) K) x u ≠ 0 → wz x = wz u + (wz a + wz a) := by
  intro x u hxu
  rw [lv_apply] at hxu
  by_cases h1 : a = x ∧ pt a = u
  · obtain ⟨rfl, rfl⟩ := h1; rw [wz_pt]; abel
  · simp [h1] at hxu

end GroupIso.W14Ax
