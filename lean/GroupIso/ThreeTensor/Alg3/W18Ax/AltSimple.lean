import GroupIso.ThreeTensor.Alg3.W18Ax.AltHalf

/-!
# Simplicity of the alternating layer `KA / AA` of the symplectic cube

`alt_layer_simple`: for `Sp_{2m}(K)` (`m ≥ 3`, any field), an `Sp`-invariant subspace between
`AA = KA ⊓ im insA` and `KA = Alt ⊓ ker chA` (`W18Ax/AltHalf.lean`) is one of them. This is the
simple type `ω₃` of `(*)` (`cubic:highest-weight-setup`) in the image of `Λ³V` (`cubic:ternary-pure-powers`, `cubic:binary-pure-powers`), proved by root elements and signed permutations (no weights):

* `conc_alt`: a nonzero value at three letters of distinct classes gives a basic alternating
  tensor (three long root elements, `lowerL3`), hence all of them (`weyl_altT`);
* `ins_case`: if no vector of an invariant subspace of `Alt` has such a value, the subspace lies in
  the image of the insertion (one short root element);
* `genKA`: the basic alternating tensors and the differences
  `Dv i k b = e_i ∧ e_{i'} ∧ e_b - e_k ∧ e_{k'} ∧ e_b` (one short root element) span `KA`.
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- Three letters of pairwise distinct classes. -/
def DistC (a b c : Lt m) : Prop := a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1

/-- The kernel of the contraction on the alternating tensors. -/
noncomputable def KA : Submodule K (I3 (Lt m) → K) := Alt ⊓ LinearMap.ker chA

/-- Its intersection with the image of the alternating insertion. -/
noncomputable def AA : Submodule K (I3 (Lt m) → K) := KA ⊓ LinearMap.range insA

theorem distC_perm {a b c : Lt m} (h : DistC a b c) :
    DistC a c b ∧ DistC b a c ∧ DistC b c a ∧ DistC c a b ∧ DistC c b a := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨⟨h2, h1, Ne.symm h3⟩, ⟨Ne.symm h1, h3, h2⟩, ⟨h3, Ne.symm h1, Ne.symm h2⟩,
    ⟨Ne.symm h2, Ne.symm h3, h1⟩, ⟨Ne.symm h3, Ne.symm h2, Ne.symm h1⟩⟩

theorem distC_pt {a b c : Lt m} (h : DistC a b c) : DistC (pt a) (pt b) (pt c) := h

/-! ## Support of basic tensors -/

theorem t3_ev_ne {x y z : Lt m} {κ : I3 (Lt m)}
    (h : t3 (ev x : Lt m → K) (ev y) (ev z) κ ≠ 0) : κ = (x, y, z) := by
  obtain ⟨i, j, k⟩ := κ
  rw [t3_ev_apply] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl, rfl⟩ := hc; rfl
  · exact absurd rfl h

theorem altT_supp {x y z : Lt m} {κ : I3 (Lt m)}
    (h : altT (ev x : Lt m → K) (ev y) (ev z) κ ≠ 0) :
    κ = (x, y, z) ∨ κ = (x, z, y) ∨ κ = (y, x, z) ∨ κ = (y, z, x) ∨ κ = (z, x, y) ∨
      κ = (z, y, x) := by
  by_contra hc
  simp only [not_or] at hc
  apply h
  have e : ∀ {u v w : Lt m}, κ ≠ (u, v, w) → t3 (ev u : Lt m → K) (ev v) (ev w) κ = 0 :=
    fun hne => by_contra fun h' => hne (t3_ev_ne h')
  simp only [altT, Pi.add_apply, Pi.sub_apply, e hc.1, e hc.2.1, e hc.2.2.1, e hc.2.2.2.1,
    e hc.2.2.2.2.1, e hc.2.2.2.2.2]
  ring

theorem altT_dist_supp {x y z : Lt m} (hD : DistC x y z) {κ : I3 (Lt m)}
    (h : altT (ev x : Lt m → K) (ev y) (ev z) κ ≠ 0) : DistC κ.1 κ.2.1 κ.2.2 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := distC_perm hD
  rcases altT_supp h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hD, p1, p2, p3, p4, p5]

/-- `altT` at a triple of distinct letters, at itself. -/
theorem altT_self {x y z : Lt m} (h₁₂ : x ≠ y) (h₁₃ : x ≠ z) (h₂₃ : y ≠ z) :
    altT (ev x : Lt m → K) (ev y) (ev z) (x, y, z) = 1 := by
  simp [altT, t3_ev_apply, h₁₂, h₁₃, h₂₃, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₂₃]

/-! ## Alternating tensors vanishing at canonical triples -/

theorem pt_false (i : Fin m) : pt ((i, false) : Lt m) = (i, true) := rfl
theorem pt_true (i : Fin m) : pt ((i, true) : Lt m) = (i, false) := rfl

/-- An alternating tensor that vanishes at the triples of distinct classes and at
`(e_i, e_{i'}, b)` (`b` of another class) is zero. -/
theorem alt_zero_of {h : I3 (Lt m) → K} (hA : h ∈ Alt)
    (hD : ∀ a b c, DistC a b c → h (a, b, c) = 0)
    (hP : ∀ (i : Fin m) (b : Lt m), b.1 ≠ i → h ((i, false), (i, true), b) = 0) : h = 0 := by
  have hP' : ∀ y z : Lt m, z.1 ≠ y.1 → h (pt y, y, z) = 0 := by
    rintro ⟨i, s⟩ z hz
    cases s
    · have := hP i z hz
      have e := (alt_vals hA (i, false) (i, true) z).2.1
      rw [pt_false, e, this, neg_zero]
    · exact hP i z hz
  funext ⟨x, y, z⟩
  rw [Pi.zero_apply]
  obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hA x y z
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with rfl | rfl
    · exact (alt_rep hA _ _).2.2
    · by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with rfl | rfl
        · exact (alt_rep hA _ _).1
        · exact (alt_rep hA _ _).2.1
      · exact hP' y z hz
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with rfl | rfl
      · exact (alt_rep hA _ _).2.1
      · -- `(pt z, y, z)`: swap to `(pt z, z, y)`
        have := hP' z y (fun e => hxy (by rw [e]; rfl))
        rw [← neg_eq_zero, ← s1]; exact this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with rfl | rfl
        · exact (alt_rep hA _ _).1
        · -- `(x, pt z, z)`: rotate to `(pt z, z, x)`
          rw [← s3]; exact hP' z x (fun e => hxz (by rw [← e]))
      · exact hD x y z ⟨hxy, hxz, hyz⟩

/-! ## Concentrating on a basic tensor -/

/-- **A value at three letters of distinct classes gives a basic alternating tensor.** -/
theorem conc_alt {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hYA : Y ≤ Alt)
    {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b c : Lt m} (hD : DistC a b c) (hv : y (a, b, c) ≠ 0) :
    altT (ev (pt a) : Lt m → K) (ev (pt b)) (ev (pt c)) ∈ Y := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := hD
  obtain ⟨g, hgY, v₁, v₂, v₃, hval⟩ := lowerL3 hY (c₁ := pt a) (c₂ := pt b) (c₃ := pt c)
    h₁₂ h₁₃ h₂₃ hy
  rw [pt_pt, pt_pt, pt_pt] at hval
  have he := alt_eq_of_supportL (ne_of_cls (a := pt a) (b := pt b) h₁₂)
    (ne_of_cls (a := pt a) (b := pt c) h₁₃) (ne_of_cls (a := pt b) (b := pt c) h₂₃) (hYA hgY)
    v₁ v₂ v₃
  rw [hval] at he
  rw [he] at hgY
  exact mem_of_smul_memL hv hgY

/-! ## The insertion case -/

theorem kr_xS_eval_a {c a b : Lt m} (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1) (hab : a.1 ≠ b.1)
    (y : I3 (Lt m) → K) :
    (kr (xS c a) (xS c a) (xS c a) *ᵥ y) (c, pt a, b) =
      y (c, pt a, b) - sg c * sg a * y (c, pt c, b) +
        (y (a, pt a, b) - sg c * sg a * y (a, pt c, b)) := by
  have hbc : b ≠ c := ne_of_cls (Ne.symm hcb)
  have hbpa : b ≠ pt a := ne_of_cls (Ne.symm hab)
  have hpac : pt a ≠ c := ne_of_cls (Ne.symm hca)
  have hcpa : c ≠ pt a := ne_of_cls hca
  rw [kr_xS_apply]
  simp only [sum_one_add_rv, hbc, hbpa, hpac, hcpa, ite_true, ite_false]
  ring

/-- **An invariant subspace of `Alt` without values at distinct classes lies in the image of the
insertion.** -/
theorem ins_case (hm : 2 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hYA : Y ≤ Alt)
    (h0 : ∀ y ∈ Y, ∀ a b c, DistC a b c → y (a, b, c) = 0) : Y ≤ LinearMap.range insA := by
  intro y hy
  -- the values `y(e_i, e_{i'}, b)` do not depend on `i`
  have hrel : ∀ (i k : Fin m) (b : Lt m), i ≠ k → b.1 ≠ i → b.1 ≠ k →
      y ((i, false), (i, true), b) = y ((k, false), (k, true), b) := by
    intro i k b hik hbi hbk
    have hx := Y.sub_mem (hY _ (isSp_xS (show ((k, false) : Lt m).1 ≠ ((i, false) : Lt m).1 from
      Ne.symm hik)) y hy) hy
    have e := h0 _ hx (k, false) (pt (i, false)) b ⟨Ne.symm hik, Ne.symm hbk, Ne.symm hbi⟩
    rw [Pi.sub_apply, kr_xS_eval_a (Ne.symm hik) (Ne.symm hbk) (Ne.symm hbi)] at e
    have z1 := h0 y hy (k, false) (pt (i, false)) b ⟨Ne.symm hik, Ne.symm hbk, Ne.symm hbi⟩
    have z2 := h0 y hy (i, false) (pt (k, false)) b ⟨hik, Ne.symm hbi, Ne.symm hbk⟩
    simp only [pt_false, sg, Bool.false_eq_true, ↓reduceIte, one_mul] at e z1 z2
    rw [z1, z2] at e
    linear_combination e
  choose kb hkb using fun b : Lt m => exists_other_cls hm b.1
  refine ⟨fun b => y ((kb b, false), (kb b, true), b), ?_⟩
  have hdiff : insA (fun b => y ((kb b, false), (kb b, true), b)) - y = 0 := by
    refine alt_zero_of (Submodule.sub_mem _ (insA_mem _) (hYA hy)) (fun a b c hD => ?_) (fun i b hb => ?_)
    · rw [Pi.sub_apply, h0 y hy a b c hD, insA_apply, Jm_ne hD.1, Jm_ne (Ne.symm hD.2.1),
        Jm_ne hD.2.2]
      ring
    · rw [Pi.sub_apply, insA_apply, Jm_ne (show b.1 ≠ ((i, false) : Lt m).1 from hb),
        Jm_ne (show ((i, true) : Lt m).1 ≠ b.1 from Ne.symm hb)]
      simp only [Jm_apply, pt_false, sg, Bool.false_eq_true, ↓reduceIte, one_mul,
        zero_mul, add_zero]
      by_cases hik : i = kb b
      · rw [hik]; ring
      · rw [hrel i (kb b) b hik hb (hkb b).symm]; ring
  exact sub_eq_zero.1 hdiff


/-! ## Generation of `KA` -/

/-- `e_i ∧ e_{i'} ∧ e_b - e_k ∧ e_{k'} ∧ e_b`. -/
noncomputable def Dv (i k : Fin m) (b : Lt m) : I3 (Lt m) → K :=
  altT (ev (i, false)) (ev (i, true)) (ev b) - altT (ev (k, false)) (ev (k, true)) (ev b)

/-- **The differences `Dv i k b` from one short root element.** -/
theorem Dv_mem {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → altT (ev a : Lt m → K) (ev b) (ev c) ∈ Y)
    {i k : Fin m} {b : Lt m} (hik : i ≠ k) (hbi : b.1 ≠ i) (hbk : b.1 ≠ k) :
    (Dv i k b : I3 (Lt m) → K) ∈ Y := by
  have hca : ((k, false) : Lt m).1 ≠ ((i, false) : Lt m).1 := Ne.symm hik
  have h1 := hY _ (isSp_xS hca) _
    (hall (i, false) (k, true) b ⟨hik, Ne.symm hbi, Ne.symm hbk⟩)
  have hb1 : b ≠ ((i, false) : Lt m) := ne_of_cls hbi
  have hb2 : b ≠ pt ((k, false) : Lt m) := ne_of_cls hbk
  rw [kr_altT, xS_ev_a hca, ← pt_false k, xS_ev_pta hca, xS_ev_other hb1 hb2] at h1
  have h2 := hall (i, false) (k, true) b ⟨hik, Ne.symm hbi, Ne.symm hbk⟩
  have h3 := hall (k, false) (i, true) b ⟨Ne.symm hik, Ne.symm hbk, Ne.symm hbi⟩
  have e : altT (ev (i, false) + ev (k, false))
      (ev (pt (k, false)) - (sg ((k, false) : Lt m) * sg ((i, false) : Lt m) : K) •
        ev (pt (i, false))) (ev b) - altT (ev (i, false)) (ev (k, true)) (ev b) +
      altT (ev (k, false)) (ev (i, true)) (ev b) = -(Dv i k b : I3 (Lt m) → K) := by
    simp only [Dv, altT, sg, pt_false, Bool.false_eq_true, ↓reduceIte, mul_one, one_smul,
      t3_add_left, t3_sub_mid, t3_sub_left, t3_add_mid, t3_sub_right, t3_add_right]
    abel
  rw [← neg_neg (Dv i k b : I3 (Lt m) → K), ← e]
  exact Y.neg_mem (Y.add_mem (Y.sub_mem h1 h2) h3)

/-- A rank on the letters. -/
def rk (x : Lt m) : ℕ := 2 * x.1.val + if x.2 then 1 else 0

theorem rk_inj {x y : Lt m} (h : rk x = rk y) : x = y := by
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  simp only [rk] at h
  have hi : i.val = j.val := by cases s <;> cases t <;> simp at h <;> omega
  have hst : s = t := by cases s <;> cases t <;> simp at h ⊢ <;> omega
  rw [Fin.ext hi, hst]

/-- Increasing triples of letters of distinct classes. -/
def IncD (ι : I3 (Lt m)) : Prop :=
  DistC ι.1 ι.2.1 ι.2.2 ∧ rk ι.1 < rk ι.2.1 ∧ rk ι.2.1 < rk ι.2.2

theorem alt_inc_zero {h : I3 (Lt m) → K} (hA : h ∈ Alt) (hinc : ∀ ι, IncD ι → h ι = 0) :
    ∀ a b c, DistC a b c → h (a, b, c) = 0 := by
  intro a b c hD
  obtain ⟨s1, s2, s3, s4, s5⟩ := alt_vals hA a b c
  obtain ⟨p1, p2, p3, p4, p5⟩ := distC_perm hD
  have hab : rk a ≠ rk b := fun e => ne_of_cls hD.1 (rk_inj e)
  have hac : rk a ≠ rk c := fun e => ne_of_cls hD.2.1 (rk_inj e)
  have hbc : rk b ≠ rk c := fun e => ne_of_cls hD.2.2 (rk_inj e)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact hinc (a, b, c) ⟨hD, h1, h3⟩
  · rw [← neg_eq_zero, ← s1]; exact hinc (a, c, b) ⟨p1, h2, h3⟩
  · omega
  · rw [← s4]; exact hinc (c, a, b) ⟨p4, h2, h1⟩
  · rw [← neg_eq_zero, ← s2]; exact hinc (b, a, c) ⟨p2, h1, h2⟩
  · omega
  · rw [← s3]; exact hinc (b, c, a) ⟨p3, h3, h2⟩
  · rw [← neg_eq_zero, ← s5]; exact hinc (c, b, a) ⟨p5, h3, h1⟩

theorem altT_nondist {i : Fin m} {b : Lt m} {κ : I3 (Lt m)} (hD : DistC κ.1 κ.2.1 κ.2.2) :
    altT (ev ((i, false) : Lt m) : Lt m → K) (ev (i, true)) (ev b) κ = 0 := by
  by_contra h
  rcases altT_supp h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [DistC] at hD

theorem altT_eval_P {i i' : Fin m} {b b₀ : Lt m} (hb : b₀.1 ≠ i) :
    altT (ev ((i', false) : Lt m) : Lt m → K) (ev (i', true)) (ev b) ((i, false), (i, true), b₀) =
      if i' = i ∧ b = b₀ then 1 else 0 := by
  by_cases h : i' = i ∧ b = b₀
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)]
    exact altT_self (by simp) (ne_of_cls (Ne.symm hb)) (ne_of_cls (Ne.symm hb))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_contra hne
    rcases altT_supp hne with e | e | e | e | e | e <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, false_and, Bool.true_eq_false,
        and_true] at e
    · obtain ⟨rfl, -, rfl⟩ := e
      exact h ⟨rfl, rfl⟩
    · obtain ⟨rfl, -, rfl⟩ := e
      exact hb rfl
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact hb rfl

/-- **The basic alternating tensors and the differences `Dv` span `KA`.** -/
theorem genKA (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → altT (ev a : Lt m → K) (ev b) (ev c) ∈ Y) :
    (KA : Submodule K (I3 (Lt m) → K)) ≤ Y := by
  classical
  intro f hf
  obtain ⟨hfA, hfc⟩ := hf
  have hfc' : ∀ z, ∑ i : Fin m, f ((i, false), (i, true), z) = 0 := fun z => by
    have := congrFun (LinearMap.mem_ker.1 hfc) z
    rwa [chA_apply] at this
  set f1 : I3 (Lt m) → K := ∑ ι, (if IncD ι then f ι else 0) •
    altT (ev ι.1 : Lt m → K) (ev ι.2.1) (ev ι.2.2) with hf1def
  have hf1 : f1 ∈ Y := Y.sum_mem fun ι _ => by
    split_ifs with h
    · exact Y.smul_mem _ (hall _ _ _ h.1)
    · rw [zero_smul]; exact Y.zero_mem
  choose kb hkb using fun b : Lt m => exists_other_cls (by omega : 2 ≤ m) b.1
  set f2 : I3 (Lt m) → K := ∑ b, ∑ i : Fin m, f ((i, false), (i, true), b) • Dv i (kb b) b
    with hf2def
  have hf2 : f2 ∈ Y := Y.sum_mem fun b _ => Y.sum_mem fun i _ => by
    by_cases hbi : b.1 = i
    · have : f ((i, false), (i, true), b) = 0 := by
        rcases eq_or_eq_pt (show b.1 = ((i, false) : Lt m).1 from hbi) with rfl | rfl
        · exact (alt_rep hfA _ _).2.1
        · exact (alt_rep hfA _ _).1
      rw [this, zero_smul]; exact Y.zero_mem
    · by_cases hik : i = kb b
      · rw [hik, Dv, sub_self, smul_zero]; exact Y.zero_mem
      · exact Y.smul_mem _ (Dv_mem hY hall hik hbi (hkb b).symm)
  -- `f1` agrees with `f` at increasing triples
  have hinc : ∀ κ, IncD κ → f1 κ = f κ := by
    intro κ hκ
    rw [hf1def, Finset.sum_apply, Finset.sum_eq_single κ]
    · obtain ⟨x, y, z⟩ := κ
      rw [Pi.smul_apply, ite_eq_left_of_eq_true _ _ (eq_true hκ), altT_self (ne_of_cls hκ.1.1) (ne_of_cls hκ.1.2.1)
        (ne_of_cls hκ.1.2.2), smul_eq_mul, mul_one]
    · intro ι _ hne
      rw [Pi.smul_apply]
      split_ifs with h
      · rw [smul_eq_mul]
        refine mul_eq_zero_of_right _ (by_contra fun h' => ?_)
        obtain ⟨x, y, z⟩ := ι
        obtain ⟨-, r1, r2⟩ := h
        obtain ⟨-, r3, r4⟩ := hκ
        simp only at r1 r2
        rcases altT_supp h' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at r3 r4 <;>
          first | exact hne rfl | omega
      · rw [zero_smul]
    · intro h; exact absurd (Finset.mem_univ κ) h
  -- `f1` vanishes at the triples `(e_i, e_{i'}, b)`
  have hf1P : ∀ (i : Fin m) (b : Lt m), f1 ((i, false), (i, true), b) = 0 := by
    intro i b
    rw [hf1def, Finset.sum_apply]
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [Pi.smul_apply]
    split_ifs with h
    · rw [smul_eq_mul]
      refine mul_eq_zero_of_right _ (by_contra fun h' => ?_)
      have := altT_dist_supp h.1 h'
      exact this.1 rfl
    · rw [zero_smul]
  -- `f2` vanishes at the triples of distinct classes
  have hf2D : ∀ a b c, DistC a b c → f2 (a, b, c) = 0 := by
    intro a b c hD
    rw [hf2def, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, Dv, Pi.sub_apply, altT_nondist hD, altT_nondist hD, sub_self, smul_zero]
  -- `f2` at the triples `(e_i, e_{i'}, b)`
  have hf2P : ∀ (i : Fin m) (b₀ : Lt m), b₀.1 ≠ i →
      f2 ((i, false), (i, true), b₀) = f ((i, false), (i, true), b₀) := by
    intro i b₀ hb
    rw [hf2def, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, Dv, Pi.sub_apply, altT_eval_P hb, smul_eq_mul]
    rw [Finset.sum_eq_single b₀]
    · by_cases hk : kb b₀ = i
      · simp [hk, mul_sub, Finset.sum_sub_distrib, hfc' b₀]
      · simp [hk]
    · intro b _ hbne
      simp [hbne]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hf1A : f1 ∈ Alt := Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (altT_mem _ _ _)
  have hf2A : f2 ∈ Alt := Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (altT_mem _ _ _) (altT_mem _ _ _))
  have hd : ∀ a b c, DistC a b c → (f - f1) (a, b, c) = 0 :=
    alt_inc_zero (Submodule.sub_mem _ hfA hf1A) fun κ hκ => by
      rw [Pi.sub_apply, hinc κ hκ, sub_self]
  have hzero : f - f1 - f2 = 0 := by
    refine alt_zero_of (Submodule.sub_mem _ (Submodule.sub_mem _ hfA hf1A) hf2A)
      (fun a b c hD => ?_) (fun i b hb => ?_)
    · rw [Pi.sub_apply, hd a b c hD, hf2D a b c hD, sub_zero]
    · rw [Pi.sub_apply, Pi.sub_apply, hf1P, hf2P i b hb, sub_zero, sub_self]
  have : f = f1 + f2 := by
    rw [← sub_eq_zero, ← sub_sub]; exact hzero
  rw [this]
  exact Y.add_mem hf1 hf2


/-! ## Simplicity -/

/-- **The layer `KA / AA` is simple** (`m ≥ 3`, any field): an `Sp`-invariant subspace between
`AA` and `KA` is one of them. -/
theorem alt_layer_simple (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    (hAY : (AA : Submodule K (I3 (Lt m) → K)) ≤ Y) (hYK : Y ≤ KA) : Y = AA ∨ Y = KA := by
  have hYA : Y ≤ Alt := hYK.trans inf_le_left
  by_cases hex : ∃ y ∈ Y, ∃ a b c, DistC a b c ∧ y (a, b, c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hD, hv⟩ := hex
    have h1 := conc_alt hY hYA hy hD hv
    have hall : ∀ a' b' c', DistC a' b' c' → altT (ev a' : Lt m → K) (ev b') (ev c') ∈ Y :=
      fun a' b' c' hD' => weyl_altT hY (a₁ := pt a) (a₂ := pt b) (a₃ := pt c) hD.1 hD.2.1 hD.2.2
        hD'.1 hD'.2.1 hD'.2.2 h1
    exact le_antisymm hYK (genKA hm hY hall)
  · left
    have h0 : ∀ y ∈ Y, ∀ a b c, DistC a b c → y (a, b, c) = 0 := fun y hy a b c hD =>
      by_contra fun hne => hex ⟨y, hy, a, b, c, hD, hne⟩
    have hins := ins_case (by omega) hY hYA h0
    exact le_antisymm (fun y hy => ⟨hYK hy, hins hy⟩) hAY

theorem spInv_KA : SpInv (KA : Submodule K (I3 (Lt m) → K)) := by
  intro g hg f hf
  obtain ⟨hfA, hfc⟩ := hf
  refine ⟨allInvL_Alt g f hfA, LinearMap.mem_ker.2 ?_⟩
  rw [chA_kr hg hfA, LinearMap.mem_ker.1 hfc, Matrix.mulVec_zero]

theorem spInv_AA : SpInv (AA : Submodule K (I3 (Lt m) → K)) := by
  intro g hg f hf
  obtain ⟨hfK, v, rfl⟩ := hf
  exact ⟨spInv_KA g hg _ hfK, g *ᵥ v, insA_kr hg v⟩

end GroupIso.W18Ax
