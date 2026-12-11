import GroupIso.ThreeTensor.Alg3.W21Ax.E1Simple

/-!
# The alternating layer `KA / AA` for `Ω` in characteristic two

For the standard quadratic form `Qs q` (`2 = 0`, `q` vanishing off the class `s`, at least ten
classes), a subspace `Y` with `AA ≤ Y ≤ KA` invariant under the root elements `xG q c a` of `Ω`
(`GInv s q Y`) is `AA` or `KA` (`alt_simpleO`), where `KA = Alt ⊓ ker chA` and
`AA = KA ⊓ im insA` are the layers of the alternating tensors of `GroupIso.W18Ax` (the image of
`Λ³V`, the type `ω₃`, `cubic:binary-pure-powers`: "This argument applies to type `A`, symplectic type,
and even orthogonal type alike").

* If a vector of `Y` has a value at three letters of distinct classes outside `s`, the
  concentration `conc6S` gives a basic alternating tensor, `transport3` all of them, `xG` moves a
  letter into the class `s` (`hallDA`), and the differences `Dv i k b` come from one root element
  with a pivot outside `s` (`Dv_memO`); so `KA ≤ Y` (`genKAO`, as `GroupIso.W18Ax.genKA`).
* Otherwise the values at the triples of distinct classes vanish and `y(e_i, e_{i'}, b)` does not
  depend on `i` (`GroupIso.W21Ax.distZ`, `GroupIso.W21Ax.relAll`), so `Y ≤ im insA` (`ins_caseA`).

All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

section Gen

variable (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
  (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
  (hall : ∀ x y z : Lt m, DistC x y z → x.1 ≠ s → y.1 ≠ s → z.1 ≠ s →
    altT (ev x : Lt m → K) (ev y) (ev z) ∈ Y)
include h2 hm hq hY hall

omit hq in
theorem hallA1 {x y z : Lt m} (hD : DistC x y z) (hx : x.1 = s) :
    altT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  obtain ⟨hxy, hxz, hyz⟩ := hD
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [x.1, y.1, z.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  set aL : Lt m := (j, false)
  have ys : y.1 ≠ s := fun h => hxy (hx.trans h.symm)
  have zs : z.1 ≠ s := fun h => hxz (hx.trans h.symm)
  have hxa : x.1 ≠ aL.1 := Ne.symm j1
  have e1 := hY x aL hxa hjs _ (hall aL y z ⟨j2, j3, hyz⟩ hjs ys zs)
  have ny1 : y ≠ aL := ne_of_cls (Ne.symm j2)
  have ny2 : y ≠ pt x := ne_of_cls (by rw [pt_fst]; exact Ne.symm hxy)
  have nz1 : z ≠ aL := ne_of_cls (Ne.symm j3)
  have nz2 : z ≠ pt x := ne_of_cls (by rw [pt_fst]; exact Ne.symm hxz)
  rw [kr_altT, xG_ev_a h2 q hxa, xG_ev_other h2 q ny1 ny2, xG_ev_other h2 q nz1 nz2, altT_add1,
    altT_add1, altT_smul1] at e1
  have e2 := hall aL y z ⟨j2, j3, hyz⟩ hjs ys zs
  have e3 := hall (pt aL) y z ⟨j2, j3, hyz⟩ hjs ys zs
  have := Y.sub_mem (Y.sub_mem e1 e2) (Y.smul_mem (q x) e3)
  convert this using 1
  abel

omit hq in
/-- **The basic alternating tensors at all triples of distinct classes.** -/
theorem hallDA {x y z : Lt m} (hD : DistC x y z) : altT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := distC_perm hD
  by_cases hx : x.1 = s
  · exact hallA1 h2 hm hY hall hD hx
  by_cases hy : y.1 = s
  · rw [← neg_neg (altT (ev x : Lt m → K) (ev y) (ev z)), ← altT_swap12]
    exact Y.neg_mem (hallA1 h2 hm hY hall p2 hy)
  by_cases hz : z.1 = s
  · rw [← neg_neg (altT (ev x : Lt m → K) (ev y) (ev z)), ← altT_swap13]
    exact Y.neg_mem (hallA1 h2 hm hY hall p5 hz)
  exact hall x y z hD hx hy hz

omit hq in
/-- **The differences `Dv i k b` from one root element** (`k` outside `s`). -/
theorem Dv_memO {i k : Fin m} {b : Lt m} (hik : i ≠ k) (hbi : b.1 ≠ i) (hbk : b.1 ≠ k)
    (hks : k ≠ s) : (Dv i k b : I3 (Lt m) → K) ∈ Y := by
  set c : Lt m := (i, false)
  set a : Lt m := (k, false)
  have hca : c.1 ≠ a.1 := hik
  have hX := hY c a hca hks
  have xa : xG q c a *ᵥ ev a = ev a + ev c + q c • ev (pt a) := xG_ev_a h2 q hca
  have xpc : xG q c a *ᵥ ev (pt c) = ev (pt c) + ev (pt a) := xG_ev_ptc h2 q hca
  have xb : xG q c a *ᵥ ev b = ev b :=
    xG_ev_other h2 q (ne_of_cls hbk) (ne_of_cls (by rw [pt_fst]; exact hbi))
  have d1 : DistC a (pt c) b := ⟨Ne.symm hik, Ne.symm hbk, Ne.symm hbi⟩
  have h1 := hX _ (hallDA h2 hm hY hall d1)
  rw [kr_altT, xa, xpc, xb, altT_add1, altT_add1, altT_smul1, altT_add2, altT_add2, altT_add2,
    altT_rep12] at h1
  have e1 := hallDA h2 hm hY hall d1
  have e2 := hallDA h2 hm hY hall (x := c) (y := pt a) (z := b) ⟨hik, Ne.symm hbi, Ne.symm hbk⟩
  have e3 := hallDA h2 hm hY hall (x := pt a) (y := pt c) (z := b) d1
  have := Y.sub_mem (Y.sub_mem (Y.sub_mem h1 e1) e2) (Y.smul_mem (q c) e3)
  have e : (Dv i k b : I3 (Lt m) → K) = altT (ev c) (ev (pt c)) (ev b) +
      altT (ev a) (ev (pt a)) (ev b) := by
    rw [Dv, sub_eq_add_neg, neg_vec h2]
    rfl
  rw [e]
  convert this using 1
  simp only [add_zero]
  abel

omit hq in
/-- **The basic alternating tensors and the differences `Dv` span `KA`.** -/
theorem genKAO : (KA : Submodule K (I3 (Lt m) → K)) ≤ Y := by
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
    · exact Y.smul_mem _ (hallDA h2 hm hY hall h.1)
    · rw [zero_smul]; exact Y.zero_mem
  choose kb hkb using fun b : Lt m => fresh1 (s := s) [b.1] (by simp; omega)
  have hkb1 : ∀ b : Lt m, kb b ≠ b.1 := fun b => by
    have := (hkb b).1; simpa using this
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
      · exact Y.smul_mem _ (Dv_memO h2 hm hY hall hik hbi (hkb1 b).symm (hkb b).2)
  have hinc : ∀ κ, IncD κ → f1 κ = f κ := by
    intro κ hκ
    rw [hf1def, Finset.sum_apply, Finset.sum_eq_single κ]
    · obtain ⟨x, y, z⟩ := κ
      rw [Pi.smul_apply, ite_eq_left_of_eq_true _ _ (eq_true hκ),
        altT_self (ne_of_cls hκ.1.1) (ne_of_cls hκ.1.2.1) (ne_of_cls hκ.1.2.2), smul_eq_mul,
        mul_one]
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
  have hf2D : ∀ a b c, DistC a b c → f2 (a, b, c) = 0 := by
    intro a b c hD
    rw [hf2def, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, Dv, Pi.sub_apply, altT_nondist hD, altT_nondist hD, sub_self, smul_zero]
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
    W18Ax.alt_inc_zero (Submodule.sub_mem _ hfA hf1A) fun κ hκ => by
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

end Gen

/-- **The insertion case for the alternating tensors.** -/
theorem ins_caseA (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
    (h0 : ∀ y ∈ Y, ∀ a b c : Lt m, DistC a b c → a.1 ≠ s → b.1 ≠ s → c.1 ≠ s → y (a, b, c) = 0)
    (hYA : Y ≤ Alt) : Y ≤ LinearMap.range insA := by
  intro y hy
  choose kb hkb using fun b : Lt m => fresh1 (s := s) [b.1] (by simp; omega)
  have hkb1 : ∀ b : Lt m, kb b ≠ b.1 := fun b => by
    have := (hkb b).1; simpa using this
  refine ⟨fun b => y ((kb b, false), (kb b, true), b), ?_⟩
  have hdiff : insA (fun b => y ((kb b, false), (kb b, true), b)) - y = 0 := by
    refine alt_zero_of (Submodule.sub_mem _ (insA_mem _) (hYA hy)) (fun a b c hD => ?_)
      (fun i b hb => ?_)
    · rw [Pi.sub_apply, distZ h2 hm hY h0 hy hD, insA_apply, Jm_ne hD.1,
        Jm_ne (Ne.symm hD.2.1), Jm_ne hD.2.2]
      ring
    · rw [Pi.sub_apply, insA_apply, Jm_ne (show b.1 ≠ ((i, false) : Lt m).1 from hb),
        Jm_ne (show ((i, true) : Lt m).1 ≠ b.1 from Ne.symm hb)]
      simp only [Jm_apply, pt_false, sg, Bool.false_eq_true, ↓reduceIte, one_mul,
        zero_mul, add_zero]
      have := relAll h2 hm hq hY h0 hy (x := ((i, false) : Lt m)) (z := ((kb b, false) : Lt m))
        (b := b) (Ne.symm hb) (hkb1 b)
      rw [pt_false, pt_false] at this
      rw [this]; ring
  exact sub_eq_zero.1 hdiff

/-- **The layer `KA / AA` is simple for `Ω`** (`2 = 0`, `q` vanishing off the class `s`, ten
classes). -/
theorem alt_simpleO (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
    (hAY : (AA : Submodule K (I3 (Lt m) → K)) ≤ Y) (hYK : Y ≤ KA) : Y = AA ∨ Y = KA := by
  have hYA : Y ≤ Alt := hYK.trans inf_le_left
  by_cases hex : ∃ y ∈ Y, ∃ a b c : Lt m, DistC a b c ∧ a.1 ≠ s ∧ b.1 ≠ s ∧ c.1 ≠ s ∧
      y (a, b, c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hD, sa, sb, sc, hv⟩ := hex
    obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, s₁, s₂, s₃, g, hgY, v₁, v₂, v₃, hval⟩ :=
      conc6S hq hY hm hy hD.1 hD.2.1 hD.2.2 sa sb sc
    have he := alt_eq_of_support (ne_of_cls h₁₂) (ne_of_cls h₁₃) (ne_of_cls h₂₃) (hYA hgY) v₁ v₂
      v₃
    rw [hval] at he
    rw [he] at hgY
    have h1 := mem_of_smul_memL hv hgY
    have hall : ∀ x y z : Lt m, DistC x y z → x.1 ≠ s → y.1 ≠ s → z.1 ≠ s →
        altT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := fun x y z hD'' sx sy sz =>
      transport3 h2 hq hY altT (fun A u v w => kr_altT A u v w) hm h₁₂ h₁₃ h₂₃ hD''.1
        hD''.2.1 hD''.2.2 s₁ s₂ s₃ sx sy sz h1
    exact le_antisymm hYK (genKAO h2 hm hY hall)
  · left
    have h0 : ∀ y ∈ Y, ∀ a b c : Lt m, DistC a b c → a.1 ≠ s → b.1 ≠ s → c.1 ≠ s →
        y (a, b, c) = 0 := fun y hy a b c hD sa sb sc =>
      by_contra fun hne => hex ⟨y, hy, a, b, c, hD, sa, sb, sc, hne⟩
    have hins := ins_caseA h2 hm hq hY h0 hYA
    exact le_antisymm (fun y hy => ⟨hYK hy, hins hy⟩) hAY

end GroupIso.W21Ax
