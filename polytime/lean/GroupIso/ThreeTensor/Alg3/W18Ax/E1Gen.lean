import GroupIso.ThreeTensor.Alg3.W18Ax.E1Ins

/-!
# The layer `E1` in characteristic two: generation and simplicity

For `Sp_{2m}(K)` (`m ≥ 3`, `2 = 0`), with `pT u v w = Pm (uT u v w)` (the projections onto `K1` of
the spanning vectors of `Zp`): if an invariant subspace `Y` contains the basic vectors `uT` at the
triples of distinct classes, it contains every `pT e_x e_y e_z` (`allP`: short and long root
elements give the shapes `(b; a, a)`, `(a; a, b)`, `(b; a, a')`; the identity
`Σ_{i ≠ b} (uT(e_i, e_{i'}, e_b) + uT(e_{i'}, e_i, e_b)) = insE e_b + uT(e_b, e_b, e_{b'})` gives
`(b; b, b')`, and one more short root element `(a; a', b)`), hence `K1 ≤ Y` (`genK1`). With the
concentration and the insertion case (`W18Ax/E1Conc.lean`, `W18Ax/E1Ins.lean`), `K1 / A1` is simple
(`e1_layer_simple`): the type `ω₁ + ω₂` in `e V^{⊗3}` (`cubic:binary-pure-powers`).
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- `Pm ∘ uT`. -/
noncomputable def pT (u v w : Lt m → K) : I3 (Lt m) → K := Pm (uT u v w)

theorem kr_pT {g : Matrix (Lt m) (Lt m) K} (hg : IsSp g) (u v w : Lt m → K) :
    kr g g g *ᵥ pT u v w = pT (g *ᵥ u) (g *ᵥ v) (g *ᵥ w) := by
  rw [pT, ← Pm_kr hg, kr_uT]; rfl

theorem pT_add1 (u u' v w : Lt m → K) : pT (u + u') v w = pT u v w + pT u' v w := by
  simp only [pT, uT_add1, map_add]
theorem pT_add2 (u v v' w : Lt m → K) : pT u (v + v') w = pT u v w + pT u v' w := by
  simp only [pT, uT_add2, map_add]
theorem pT_add3 (u v w w' : Lt m → K) : pT u v (w + w') = pT u v w + pT u v w' := by
  simp only [pT, uT_add3, map_add]
theorem pT_sub3 (u v w w' : Lt m → K) : pT u v (w - w') = pT u v w - pT u v w' := by
  rw [sub_eq_add_neg, pT_add3, ← neg_one_smul K w', pT, pT, pT, uT_smul3, map_smul]; module
theorem pT_sub2 (u v v' w : Lt m → K) : pT u (v - v') w = pT u v w - pT u v' w := by
  rw [sub_eq_add_neg, pT_add2, ← neg_one_smul K v', pT, pT, pT, uT_smul2, map_smul]; module
theorem pT_swap23 (u v w : Lt m → K) : pT u w v = pT u v w := by rw [pT, pT, uT_swap23]

theorem pT_cyc (h2 : (2 : K) = 0) (u v w : Lt m → K) : pT u v w + pT v w u + pT w u v = 0 := by
  simp only [pT, ← map_add, uT_cyc h2, map_zero]

theorem pT_rep (h2 : (2 : K) = 0) (u v : Lt m → K) : pT u v v = 0 := by
  rw [pT, uT_rep h2, map_zero]

theorem pT_dist {x y z : Lt m} (hD : DistC x y z) :
    pT (ev x : Lt m → K) (ev y) (ev z) = uT (ev x) (ev y) (ev z) :=
  Pm_fix (LinearMap.mem_ker.2 (c12_uT_dist hD))

/-! ## The identity for `(b; b, b')` -/

theorem ev_apply' (a x : Lt m) : (ev a : Lt m → K) x = if x = a then 1 else 0 := by
  simp [ev, Pi.single_apply]

theorem Jm_two (h2 : (2 : K) = 0) (x y : Lt m) :
    (Jm : Matrix (Lt m) (Lt m) K) x y = ∑ i : Fin m,
      ((if x = (i, false) ∧ y = (i, true) then 1 else 0) +
        (if x = (i, true) ∧ y = (i, false) then 1 else 0)) := by
  rw [Finset.sum_eq_single x.1]
  · obtain ⟨k, s⟩ := x
    obtain ⟨j, t⟩ := y
    cases s <;> cases t <;> by_cases hjk : j = k
    all_goals first | (subst hjk; simp [Jm_apply, pt, sg_two h2]) |
      simp [Jm_apply, pt, hjk]
  · intro i _ hi
    have h1 : ¬x = (i, false) := fun e => hi (by rw [e])
    have h2' : ¬x = (i, true) := fun e => hi (by rw [e])
    simp [h1, h2']
  · simp

/-- The `i`-th summand of `insE e_b`. -/
def Qi (i : Fin m) (b : Lt m) : I3 (Lt m) → K :=
  t3 (ev (i, false)) (ev (i, true)) (ev b) + t3 (ev (i, true)) (ev (i, false)) (ev b) +
    t3 (ev (i, false)) (ev b) (ev (i, true)) + t3 (ev (i, true)) (ev b) (ev (i, false))

theorem insE_ev (h2 : (2 : K) = 0) (b : Lt m) :
    insE (ev b : Lt m → K) = ∑ i : Fin m, Qi i b := by
  funext ⟨x, y, z⟩
  rw [insE_apply, Finset.sum_apply, Jm_two h2 x y, Jm_two h2 x z, ev_apply', ev_apply']
  simp only [Qi, Pi.add_apply, t3_ev_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : z = b <;> by_cases hy : y = b <;> simp [hz, hy]; split_ifs <;> simp_all

theorem uT_pair (h2 : (2 : K) = 0) (i : Fin m) (b : Lt m) :
    uT (ev (i, false) : Lt m → K) (ev (i, true)) (ev b) + uT (ev (i, true)) (ev (i, false)) (ev b) =
      Qi i b := by
  funext ι
  simp only [uT, Qi, Pi.add_apply]
  linear_combination (t3 (ev b : Lt m → K) (ev (i, false)) (ev (i, true)) ι +
    t3 (ev b : Lt m → K) (ev (i, true)) (ev (i, false)) ι) * h2

theorem Qi_self (b : Lt m) :
    Qi b.1 b = uT (ev b : Lt m → K) (ev b) (ev (pt b)) := by
  obtain ⟨j, s⟩ := b
  funext ι
  cases s
  · simp only [Qi, uT, Pi.add_apply, pt, Bool.not_false]
    ring
  · simp only [Qi, uT, Pi.add_apply, pt, Bool.not_true]
    ring

theorem sum_pairs_eq (h2 : (2 : K) = 0) (b : Lt m) :
    ∑ i ∈ Finset.univ.erase b.1, (pT (ev (i, false) : Lt m → K) (ev (i, true)) (ev b) +
      pT (ev (i, true)) (ev (i, false)) (ev b)) = -pT (ev b) (ev b) (ev (pt b)) := by
  have e : ∑ i ∈ Finset.univ.erase b.1, Qi i b =
      insE (ev b : Lt m → K) - uT (ev b) (ev b) (ev (pt b)) := by
    rw [insE_ev h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ b.1), Qi_self]; abel
  simp only [pT, ← map_add, uT_pair h2, ← map_sum, e, map_sub, Pm_insE h2, zero_sub]

/-! ## Generation -/

section Gen

variable (h2 : (2 : K) = 0) (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
  (hall : ∀ x y z, DistC x y z → uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y)
include h2 hm hY hall

omit h2 hm hY in
theorem pT_D {x y z : Lt m} (hD : DistC x y z) : pT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  rw [pT_dist hD]; exact hall x y z hD

omit h2 in
theorem genB1 {a b : Lt m} (hab : a.1 ≠ b.1) :
    pT (ev b : Lt m → K) (ev a) (ev a) ∈ Y ∧ pT (ev a : Lt m → K) (ev a) (ev b) ∈ Y := by
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 b.1
  set c : Lt m := (k, false)
  have hac : a.1 ≠ c.1 := Ne.symm hk1
  have hbc : b.1 ≠ c.1 := Ne.symm hk2
  have xa : (xS a c : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a := xS_ev_other (ne_of_cls hac) (ne_pt a)
  have xb : (xS a c : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev b :=
    xS_ev_other (ne_of_cls hbc) (ne_of_cls (Ne.symm hab))
  have xc : (xS a c : Matrix (Lt m) (Lt m) K) *ᵥ ev c = ev c + ev a := xS_ev_a hac
  constructor
  · have h1 := hY _ (isSp_xS hac) _ (pT_D hall (x := b) (y := a) (z := c)
      ⟨Ne.symm hab, hbc, hac⟩)
    rw [kr_pT (isSp_xS hac), xa, xb, xc, pT_add3] at h1
    have := Y.sub_mem h1 (pT_D hall (x := b) (y := a) (z := c) ⟨Ne.symm hab, hbc, hac⟩)
    rwa [add_sub_cancel_left] at this
  · have h1 := hY _ (isSp_xS hac) _ (pT_D hall (x := c) (y := a) (z := b)
      ⟨Ne.symm hac, Ne.symm hbc, hab⟩)
    rw [kr_pT (isSp_xS hac), xa, xb, xc, pT_add1] at h1
    have := Y.sub_mem h1 (pT_D hall (x := c) (y := a) (z := b)
      ⟨Ne.symm hac, Ne.symm hbc, hab⟩)
    rwa [add_sub_cancel_left] at this

omit h2 in
theorem genS1 {a b : Lt m} (hab : a.1 ≠ b.1) :
    pT (ev a : Lt m → K) (ev (pt a)) (ev b) + pT (ev (pt a)) (ev a) (ev b) ∈ Y := by
  have hy : (yL (pt a) : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev (pt a) := by
    have := yL_ev_pt (K := K) (pt a)
    rwa [pt_pt] at this
  have hb : (yL (pt a) : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev b :=
    yL_ev_other (by rw [pt_pt]; exact ne_of_cls (Ne.symm hab))
  have h1 := hY _ (isSp_yL (pt a)) _ (genB1 hm hY hall hab).2
  rw [kr_pT (isSp_yL (pt a)), hy, hb, pT_add1, pT_add2, pT_add2] at h1
  have h3 := (genB1 hm hY hall (a := pt a) (b := b) hab).2
  have := Y.sub_mem (Y.sub_mem h1 (genB1 hm hY hall hab).2) h3
  convert this using 1; abel

theorem genB2 {a b : Lt m} (hab : a.1 ≠ b.1) : pT (ev b : Lt m → K) (ev a) (ev (pt a)) ∈ Y := by
  have hc := pT_cyc h2 (ev b : Lt m → K) (ev a) (ev (pt a))
  rw [pT_swap23 (ev (pt a)) (ev a) (ev b)] at hc
  have : pT (ev b : Lt m → K) (ev a) (ev (pt a)) =
      -(pT (ev a) (ev (pt a)) (ev b) + pT (ev (pt a)) (ev a) (ev b)) := by
    rw [← sub_eq_zero, sub_neg_eq_add]; rw [← hc]; abel
  rw [this]; exact Y.neg_mem (genS1 hm hY hall hab)

omit hm in
theorem genXrel {a c b : Lt m} (hac : a.1 ≠ c.1) (hab : a.1 ≠ b.1) (hcb : c.1 ≠ b.1) :
    pT (ev a : Lt m → K) (ev (pt a)) (ev b) - pT (ev c) (ev (pt c)) (ev b) ∈ Y := by
  have hca : c.1 ≠ a.1 := Ne.symm hac
  have xa : (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev c := xS_ev_a hca
  have xpc := xS_ev_pta (K := K) hca
  have xb : (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev b :=
    xS_ev_other (ne_of_cls (Ne.symm hab)) (ne_of_cls (Ne.symm hcb))
  have h1 := hY _ (isSp_xS hca) _ (pT_D hall (x := a) (y := pt c) (z := b)
    ⟨hac, hab, hcb⟩)
  rw [kr_pT (isSp_xS hca), xa, xpc, xb, sg_two h2, sg_two h2, mul_one, one_smul, pT_add1,
    pT_sub2, pT_sub2] at h1
  have e1 := pT_D hall (x := a) (y := pt c) (z := b) ⟨hac, hab, hcb⟩
  have e2 := pT_D hall (x := c) (y := pt a) (z := b) ⟨hca, hcb, hab⟩
  have := Y.neg_mem (Y.add_mem (Y.sub_mem h1 e1) e2)
  convert this using 1; abel

theorem genZ (b : Lt m) : pT (ev b : Lt m → K) (ev b) (ev (pt b)) ∈ Y := by
  have := Y.neg_mem (Y.sum_mem (t := Finset.univ.erase b.1) fun i hi =>
    genS1 hm hY hall (a := (i, false)) (b := b) (Finset.ne_of_mem_erase hi))
  simp only [pt_false] at this
  rwa [sum_pairs_eq h2 b, neg_neg] at this

theorem genR3 {a c : Lt m} (hac : a.1 ≠ c.1) :
    pT (ev c : Lt m → K) (ev (pt c)) (ev a) - pT (ev a) (ev (pt a)) (ev c) ∈ Y := by
  have hca : c.1 ≠ a.1 := Ne.symm hac
  have xa : (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev c := xS_ev_a hca
  have xpc := xS_ev_pta (K := K) hca
  have h1 := hY _ (isSp_xS hca) _ (genB1 hm hY hall (a := a) (b := pt c) hac).2
  rw [kr_pT (isSp_xS hca), xa, xpc, sg_two h2, sg_two h2, mul_one, one_smul, pT_add1, pT_add2,
    pT_add2, pT_sub3, pT_sub3, pT_sub3, pT_sub3] at h1
  have k1 := (genB1 hm hY hall (a := a) (b := pt c) hac).2
  have k2 := genB2 h2 hm hY hall (a := c) (b := a) hca
  have k3 := genB2 h2 hm hY hall (a := a) (b := c) hac
  have k4 := (genB1 hm hY hall (a := c) (b := pt a) hca).2
  have z1 := genZ h2 hm hY hall a
  have z2 := genZ h2 hm hY hall c
  rw [pT_swap23 (ev a) (ev (pt a)) (ev c)] at h1
  rw [pT_swap23 (ev c) (ev (pt c)) (ev a)] at h1
  have := Y.add_mem (Y.sub_mem (Y.add_mem (Y.add_mem (Y.sub_mem (Y.sub_mem h1 k1) k2) k3) k4)
    z2) z1
  convert this using 1; abel

theorem genX {a b : Lt m} (hab : a.1 ≠ b.1) : pT (ev a : Lt m → K) (ev (pt a)) (ev b) ∈ Y := by
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 b.1
  set d : Lt m := (k, false)
  have had : a.1 ≠ d.1 := Ne.symm hk1
  have hbd : b.1 ≠ d.1 := Ne.symm hk2
  have s1 := genXrel h2 hY hall (a := a) (c := d) (b := b) had hab (Ne.symm hbd)
  have s2 := genR3 h2 hm hY hall (a := b) (c := d) hbd
  have s3 := genXrel h2 hY hall (a := b) (c := a) (b := d) (Ne.symm hab) hbd had
  have hdiff : pT (ev a : Lt m → K) (ev (pt a)) (ev b) - pT (ev a) (ev (pt a)) (ev d) ∈ Y := by
    have := Y.add_mem (Y.add_mem s1 s2) s3
    convert this using 1; abel
  have xb : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev b + ev d := xS_ev_a (Ne.symm hbd)
  have xa : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a :=
    xS_ev_other (ne_of_cls hab) (ne_of_cls had)
  have xpa : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev (pt a) = ev (pt a) :=
    xS_ev_other (ne_of_cls hab) (ne_of_cls had)
  have xd : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev d = ev d :=
    xS_ev_other (ne_of_cls (Ne.symm hbd)) (ne_pt d)
  have := hY _ (isSp_xS (Ne.symm hbd)) _ hdiff
  rw [Matrix.mulVec_sub, kr_pT (isSp_xS (Ne.symm hbd)), kr_pT (isSp_xS (Ne.symm hbd)), xa, xpa,
    xb, xd, pT_add3, add_sub_cancel_right] at this
  exact this

/-- **Every `pT e_x e_y e_z` lies in `Y`.** -/
theorem allP (x y z : Lt m) : pT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with e | e
    · rw [← e]
      by_cases hz : z.1 = x.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, pT_rep h2]; exact Y.zero_mem
        · rw [e2]; exact genZ h2 hm hY hall x
      · exact (genB1 hm hY hall (a := x) (b := z) (Ne.symm hz)).2
    · rw [e]
      by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, pT_rep h2]; exact Y.zero_mem
        · rw [e2, pT_swap23]
          have := genZ h2 hm hY hall (pt y)
          rwa [pt_pt] at this
      · have := genX h2 hm hY hall (a := pt y) (b := z) (fun e' => hz (e'.symm.trans rfl))
        rwa [pt_pt] at this
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with e | e
      · have hzy : z.1 ≠ y.1 := e ▸ hxy
        rw [e, pT_swap23]; exact (genB1 hm hY hall hzy).2
      · rw [e, pT_swap23]
        have := genX h2 hm hY hall (a := pt z) (b := y) (e ▸ hxy)
        rwa [pt_pt] at this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with e | e
        · rw [e]; exact (genB1 hm hY hall (a := z) (b := x) (fun h' => hxz h'.symm)).1
        · rw [e, pT_swap23]
          exact genB2 h2 hm hY hall (a := z) (b := x) (fun h' => hxz h'.symm)
      · exact pT_D hall ⟨hxy, hxz, hyz⟩

/-- **The basic vectors at distinct classes generate `K1`.** -/
theorem genK1 : (K1 : Submodule K (I3 (Lt m) → K)) ≤ Y := by
  intro f hf
  rw [← Pm_fix hf.2, zp_span h2 hf.1, map_sum]
  exact Y.sum_mem fun t _ => by
    rw [map_smul]; exact Y.smul_mem _ (allP h2 hm hY hall _ _ _)

end Gen

/-- **The layer `K1 / A1` is simple** (`m ≥ 3`, `2 = 0`). -/
theorem e1_layer_simple (h2 : (2 : K) = 0) (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) (hAY : (A1 : Submodule K (I3 (Lt m) → K)) ≤ Y) (hYK : Y ≤ K1) :
    Y = A1 ∨ Y = K1 := by
  have hYZ : Y ≤ Zp := hYK.trans inf_le_left
  by_cases hex : ∃ y ∈ Y, ∃ a b c, DistC a b c ∧ y (a, b, c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hD, hv⟩ := hex
    have h1 := conc_E h2 hY hYZ hy hD hv
    have hD' : DistC (pt c) (pt a) (pt b) := ⟨hD.2.1.symm, hD.2.2.symm, hD.1⟩
    have hall : ∀ x y z, DistC x y z → uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y :=
      fun x y z hD'' => weyl_uT hY hD' hD'' h1
    exact le_antisymm hYK (genK1 h2 hm hY hall)
  · left
    have h0 : ∀ y ∈ Y, ∀ a b c, DistC a b c → y (a, b, c) = 0 := fun y hy a b c hD =>
      by_contra fun hne => hex ⟨y, hy, a, b, c, hD, hne⟩
    have hins := ins_caseE h2 hm hY hYZ h0
    exact le_antisymm (fun y hy => ⟨hYK hy, hins hy⟩) hAY

theorem spInv_K1 : SpInv (K1 : Submodule K (I3 (Lt m) → K)) := by
  intro g hg f hf
  refine ⟨allInvL_Zp g f hf.1, LinearMap.mem_ker.2 ?_⟩
  rw [c12_kr hg, LinearMap.mem_ker.1 hf.2, Matrix.mulVec_zero]

theorem spInv_A1 : SpInv (A1 : Submodule K (I3 (Lt m) → K)) := by
  intro g hg f hf
  obtain ⟨hfK, v, rfl⟩ := hf
  exact ⟨spInv_K1 g hg _ hfK, g *ᵥ v, insE_kr hg v⟩

end GroupIso.W18Ax
