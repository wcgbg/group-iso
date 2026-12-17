import GroupIso.ThreeTensor.Alg3.W21Ax.Conc
import GroupIso.ThreeTensor.Alg3.W18Ax.E1Gen

/-!
# The layer `K1` of `e V^{⊗3}` for `Ω` in characteristic two: generation

For the standard quadratic form `Qs q` (`2 = 0`, `q` vanishing off the class `s`, at least ten
classes) and a subspace `Y` of the cube invariant under the root elements `xG q c a` of `Ω`
(`GInv s q Y`, `GroupIso.W21Ax.Root`): if `Y` contains the basic vectors `uT e_x e_y e_z` at the
triples of letters of distinct classes outside `s`, then `Y ⊇ K1` (`genK1O`), where
`K1 = Zp ⊓ ker c₁₂` is the layer of `e V^{⊗3}` of `GroupIso.W18Ax` (`cubic:binary-pure-powers`, the type
`ω₁ + ω₂`).

The proof follows `GroupIso.W18Ax.genK1` (symplectic case) with the root elements of `Ω` only:
`xG q c a` replaces the letter `a` (outside `s`) by `c`, with an extra term `q_c e_{a'}`. The long
root elements of `Sp` used there for the shapes `(a; a', b) + (a'; a, b)` are replaced by the
relations `pT(x, x', b) + pT(c, c', b) ∈ Y` (`genXrelO`), and the letters of the class `s` are
reached from the other classes by `xG` (`hallD`, `genXO`). All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

theorem pT_smul1 (r : K) (u v w : Lt m → K) : pT (r • u) v w = r • pT u v w := by
  rw [pT, pT, uT_smul1, map_smul]

theorem pT_smul3 (r : K) (u v w : Lt m → K) : pT u v (r • w) = r • pT u v w := by
  rw [pT, pT, uT_smul3, map_smul]

theorem neg_vec (h2 : (2 : K) = 0) {M : Type*} [AddCommGroup M] [Module K M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_vec h2 x)

theorem isSp_xG (h2 : (2 : K) = 0) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {c a : Lt m} (hca : c.1 ≠ a.1) (ha : a.1 ≠ s) :
    IsSp (xG q c a) :=
  (isOq_xG h2 q hca (hq _ (by rw [pt_fst]; exact ha))).1

theorem fresh1 {s : Fin m} (l : List (Fin m)) (hl : l.length + 1 < m) :
    ∃ j : Fin m, j ∉ l ∧ j ≠ s := by
  obtain ⟨j, hj⟩ := exists_fresh_cls (s :: l) (by simp; omega)
  simp only [List.mem_cons, not_or] at hj
  exact ⟨j, hj.2, hj.1⟩

section Gen

variable (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
  (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
  (hall : ∀ x y z : Lt m, DistC x y z → x.1 ≠ s → y.1 ≠ s → z.1 ≠ s →
    uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y)
include h2 hm hq hY hall

omit hq in
theorem hall1 {x y z : Lt m} (hD : DistC x y z) (hx : x.1 = s) :
    uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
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
  rw [kr_uT, xG_ev_a h2 q hxa, xG_ev_other h2 q ny1 ny2, xG_ev_other h2 q nz1 nz2, uT_add1,
    uT_add1, uT_smul1] at e1
  have e2 := hall aL y z ⟨j2, j3, hyz⟩ hjs ys zs
  have e3 := hall (pt aL) y z ⟨j2, j3, hyz⟩ hjs ys zs
  have := Y.sub_mem (Y.sub_mem e1 e2) (Y.smul_mem (q x) e3)
  convert this using 1
  abel

omit hq in
theorem hall2 {x y z : Lt m} (hD : DistC x y z) (hy : y.1 = s) :
    uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  obtain ⟨hxy, hxz, hyz⟩ := hD
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [x.1, y.1, z.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  set aL : Lt m := (j, false)
  have xs : x.1 ≠ s := fun h => hxy (h.trans hy.symm)
  have zs : z.1 ≠ s := fun h => hyz (hy.trans h.symm)
  have hya : y.1 ≠ aL.1 := Ne.symm j2
  have e1 := hY y aL hya hjs _ (hall x aL z ⟨Ne.symm j1, hxz, j3⟩ xs hjs zs)
  have nx1 : x ≠ aL := ne_of_cls (Ne.symm j1)
  have nx2 : x ≠ pt y := ne_of_cls (by rw [pt_fst]; exact hxy)
  have nz1 : z ≠ aL := ne_of_cls (Ne.symm j3)
  have nz2 : z ≠ pt y := ne_of_cls (by rw [pt_fst]; exact Ne.symm hyz)
  rw [kr_uT, xG_ev_a h2 q hya, xG_ev_other h2 q nx1 nx2, xG_ev_other h2 q nz1 nz2, uT_add2,
    uT_add2, uT_smul2] at e1
  have e2 := hall x aL z ⟨Ne.symm j1, hxz, j3⟩ xs hjs zs
  have e3 := hall x (pt aL) z ⟨Ne.symm j1, hxz, j3⟩ xs hjs zs
  have := Y.sub_mem (Y.sub_mem e1 e2) (Y.smul_mem (q y) e3)
  convert this using 1
  abel

omit hq in
/-- **The basic vectors at all triples of distinct classes.** -/
theorem hallD {x y z : Lt m} (hD : DistC x y z) : uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  by_cases hx : x.1 = s
  · exact hall1 h2 hm hY hall hD hx
  by_cases hy : y.1 = s
  · exact hall2 h2 hm hY hall hD hy
  by_cases hz : z.1 = s
  · rw [← uT_swap23]
    exact hall2 h2 hm hY hall ⟨hD.2.1, hD.1, Ne.symm hD.2.2⟩ hz
  exact hall x y z hD hx hy hz

omit hq in
theorem pT_DO {x y z : Lt m} (hD : DistC x y z) : pT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  rw [pT_dist hD]; exact hallD h2 hm hY hall hD

theorem genB1O {a b : Lt m} (hab : a.1 ≠ b.1) :
    pT (ev b : Lt m → K) (ev a) (ev a) ∈ Y ∧ pT (ev a : Lt m → K) (ev a) (ev b) ∈ Y := by
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [a.1, b.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2⟩ := hj
  set c : Lt m := (j, false)
  have hac : a.1 ≠ c.1 := Ne.symm j1
  have hbc : b.1 ≠ c.1 := Ne.symm j2
  have hX := hY a c hac hjs
  have hSp := isSp_xG h2 hq hac hjs
  have xc : xG q a c *ᵥ ev c = ev c + ev a + q a • ev (pt c) := xG_ev_a h2 q hac
  have xa : xG q a c *ᵥ ev a = ev a := xG_ev_other h2 q (ne_of_cls hac) (ne_pt a)
  have xb : xG q a c *ᵥ ev b = ev b :=
    xG_ev_other h2 q (ne_of_cls hbc) (ne_of_cls (by rw [pt_fst]; exact Ne.symm hab))
  constructor
  · have h1 := hX _ (pT_DO h2 hm hY hall (x := b) (y := a) (z := c) ⟨Ne.symm hab, hbc, hac⟩)
    rw [kr_pT hSp, xb, xa, xc, pT_add3, pT_add3, pT_smul3] at h1
    have e2 := pT_DO h2 hm hY hall (x := b) (y := a) (z := c) ⟨Ne.symm hab, hbc, hac⟩
    have e3 := pT_DO h2 hm hY hall (x := b) (y := a) (z := pt c) ⟨Ne.symm hab, hbc, hac⟩
    have := Y.sub_mem (Y.sub_mem h1 e2) (Y.smul_mem (q a) e3)
    convert this using 1
    abel
  · have h1 := hX _ (pT_DO h2 hm hY hall (x := c) (y := a) (z := b)
      ⟨Ne.symm hac, Ne.symm hbc, hab⟩)
    rw [kr_pT hSp, xb, xa, xc, pT_add1, pT_add1, pT_smul1] at h1
    have e2 := pT_DO h2 hm hY hall (x := c) (y := a) (z := b) ⟨Ne.symm hac, Ne.symm hbc, hab⟩
    have e3 := pT_DO h2 hm hY hall (x := pt c) (y := a) (z := b)
      ⟨Ne.symm hac, Ne.symm hbc, hab⟩
    have := Y.sub_mem (Y.sub_mem h1 e2) (Y.smul_mem (q a) e3)
    convert this using 1
    abel

/-- **The relation between the shapes `(x; x', b)` and `(c; c', b)`** (`c` outside `s`). -/
theorem genXrelO {x c b : Lt m} (hxc : x.1 ≠ c.1) (hxb : x.1 ≠ b.1) (hcb : c.1 ≠ b.1)
    (hc : c.1 ≠ s) :
    pT (ev x : Lt m → K) (ev (pt x)) (ev b) + pT (ev c) (ev (pt c)) (ev b) ∈ Y := by
  have hX := hY x c hxc hc
  have hSp := isSp_xG h2 hq hxc hc
  have xc : xG q x c *ᵥ ev c = ev c + ev x + q x • ev (pt c) := xG_ev_a h2 q hxc
  have xpx : xG q x c *ᵥ ev (pt x) = ev (pt x) + ev (pt c) := xG_ev_ptc h2 q hxc
  have xb : xG q x c *ᵥ ev b = ev b :=
    xG_ev_other h2 q (ne_of_cls (Ne.symm hcb)) (ne_of_cls (by rw [pt_fst]; exact Ne.symm hxb))
  have d1 : DistC c (pt x) b := ⟨Ne.symm hxc, hcb, hxb⟩
  have h1 := hX _ (pT_DO h2 hm hY hall d1)
  rw [kr_pT hSp, xc, xpx, xb, pT_add1, pT_add1, pT_smul1, pT_add2, pT_add2, pT_add2] at h1
  have e1 := pT_DO h2 hm hY hall d1
  have e2 := pT_DO h2 hm hY hall (x := x) (y := pt c) (z := b) ⟨hxc, hxb, hcb⟩
  have e3 := pT_DO h2 hm hY hall (x := pt c) (y := pt x) (z := b) ⟨Ne.symm hxc, hcb, hxb⟩
  have e4 := (genB1O h2 hm hq hY hall (a := pt c) (b := b) hcb).2
  have := Y.sub_mem (Y.sub_mem (Y.sub_mem (Y.sub_mem h1 e1) e2) (Y.smul_mem (q x) e3))
    (Y.smul_mem (q x) e4)
  convert this using 1
  module

theorem genS1O {x b : Lt m} (hxb : x.1 ≠ b.1) :
    pT (ev x : Lt m → K) (ev (pt x)) (ev b) + pT (ev (pt x)) (ev x) (ev b) ∈ Y := by
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [x.1, b.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2⟩ := hj
  set d : Lt m := (j, false)
  have e1 := genXrelO h2 hm hq hY hall (x := x) (c := d) (b := b) (Ne.symm j1) hxb j2 hjs
  have e2 := genXrelO h2 hm hq hY hall (x := pt x) (c := d) (b := b) (Ne.symm j1) hxb j2 hjs
  rw [pt_pt] at e2
  have := Y.add_mem e1 e2
  have e : pT (ev x : Lt m → K) (ev (pt x)) (ev b) + pT (ev d) (ev (pt d)) (ev b) +
      (pT (ev (pt x)) (ev x) (ev b) + pT (ev d) (ev (pt d)) (ev b)) =
      pT (ev x : Lt m → K) (ev (pt x)) (ev b) + pT (ev (pt x)) (ev x) (ev b) +
        (pT (ev d) (ev (pt d)) (ev b) + pT (ev d) (ev (pt d)) (ev b)) := by abel
  rwa [e, add_self_vec h2, add_zero] at this

theorem genB2O {a b : Lt m} (hab : a.1 ≠ b.1) : pT (ev b : Lt m → K) (ev a) (ev (pt a)) ∈ Y := by
  have hc := pT_cyc h2 (ev b : Lt m → K) (ev a) (ev (pt a))
  rw [pT_swap23 (ev (pt a)) (ev a) (ev b)] at hc
  have : pT (ev b : Lt m → K) (ev a) (ev (pt a)) =
      -(pT (ev a) (ev (pt a)) (ev b) + pT (ev (pt a)) (ev a) (ev b)) := by
    rw [← sub_eq_zero, sub_neg_eq_add]; rw [← hc]; abel
  rw [this]; exact Y.neg_mem (genS1O h2 hm hq hY hall hab)

theorem genZO (b : Lt m) : pT (ev b : Lt m → K) (ev b) (ev (pt b)) ∈ Y := by
  have := Y.neg_mem (Y.sum_mem (t := Finset.univ.erase b.1) fun i hi =>
    genS1O h2 hm hq hY hall (x := (i, false)) (b := b) (Finset.ne_of_mem_erase hi))
  simp only [pt_false] at this
  rwa [sum_pairs_eq h2 b, neg_neg] at this

theorem genR3O {a c : Lt m} (hac : a.1 ≠ c.1) (ha : a.1 ≠ s) (hc : c.1 ≠ s) :
    pT (ev c : Lt m → K) (ev (pt c)) (ev a) - pT (ev a) (ev (pt a)) (ev c) ∈ Y := by
  have hca : c.1 ≠ a.1 := Ne.symm hac
  have hX := pres_xS hq hY hca hc ha
  have xa : (xS c a : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev c := xS_ev_a hca
  have xpc := xS_ev_pta (K := K) hca
  have h1 := hX _ (genB1O h2 hm hq hY hall (a := a) (b := pt c) hac).2
  rw [kr_pT (isSp_xS hca), xa, xpc, sg_two h2, sg_two h2, mul_one, one_smul, pT_add1, pT_add2,
    pT_add2, pT_sub3, pT_sub3, pT_sub3, pT_sub3] at h1
  have k1 := (genB1O h2 hm hq hY hall (a := a) (b := pt c) hac).2
  have k2 := genB2O h2 hm hq hY hall (a := c) (b := a) hca
  have k3 := genB2O h2 hm hq hY hall (a := a) (b := c) hac
  have k4 := (genB1O h2 hm hq hY hall (a := c) (b := pt a) hca).2
  have z1 := genZO h2 hm hq hY hall a
  have z2 := genZO h2 hm hq hY hall c
  rw [pT_swap23 (ev a) (ev (pt a)) (ev c)] at h1
  rw [pT_swap23 (ev c) (ev (pt c)) (ev a)] at h1
  have := Y.add_mem (Y.sub_mem (Y.add_mem (Y.add_mem (Y.sub_mem (Y.sub_mem h1 k1) k2) k3) k4)
    z2) z1
  convert this using 1; abel

theorem genXg {a b : Lt m} (hab : a.1 ≠ b.1) (hb : b.1 ≠ s) :
    pT (ev a : Lt m → K) (ev (pt a)) (ev b) ∈ Y := by
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [a.1, b.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2⟩ := hj
  set d : Lt m := (j, false)
  have had : a.1 ≠ d.1 := Ne.symm j1
  have hbd : b.1 ≠ d.1 := Ne.symm j2
  have s1 := genXrelO h2 hm hq hY hall (x := a) (c := d) (b := b) had hab (Ne.symm hbd) hjs
  have s2 := genR3O h2 hm hq hY hall (a := b) (c := d) hbd hb hjs
  have s3 := genXrelO h2 hm hq hY hall (x := a) (c := b) (b := d) hab had hbd hb
  have hdiff : pT (ev a : Lt m → K) (ev (pt a)) (ev b) - pT (ev a) (ev (pt a)) (ev d) ∈ Y := by
    have := Y.add_mem (Y.add_mem s1 s2) s3
    have e : pT (ev a : Lt m → K) (ev (pt a)) (ev b) + pT (ev d) (ev (pt d)) (ev b) +
        (pT (ev d) (ev (pt d)) (ev b) - pT (ev b) (ev (pt b)) (ev d)) +
        (pT (ev a) (ev (pt a)) (ev d) + pT (ev b) (ev (pt b)) (ev d)) =
        pT (ev a : Lt m → K) (ev (pt a)) (ev b) - pT (ev a) (ev (pt a)) (ev d) +
          ((pT (ev d) (ev (pt d)) (ev b) + pT (ev d) (ev (pt d)) (ev b)) +
            (pT (ev a) (ev (pt a)) (ev d) + pT (ev a) (ev (pt a)) (ev d))) := by abel
    rwa [e, add_self_vec h2, add_self_vec h2, add_zero, add_zero] at this
  have xb : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev b = ev b + ev d := xS_ev_a (Ne.symm hbd)
  have xa : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a :=
    xS_ev_other (ne_of_cls hab) (ne_of_cls had)
  have xpa : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev (pt a) = ev (pt a) :=
    xS_ev_other (ne_of_cls hab) (ne_of_cls had)
  have xd : (xS d b : Matrix (Lt m) (Lt m) K) *ᵥ ev d = ev d :=
    xS_ev_other (ne_of_cls (Ne.symm hbd)) (ne_pt d)
  have := pres_xS hq hY (Ne.symm hbd) hjs hb _ hdiff
  rw [Matrix.mulVec_sub, kr_pT (isSp_xS (Ne.symm hbd)), kr_pT (isSp_xS (Ne.symm hbd)), xa, xpa,
    xb, xd, pT_add3, add_sub_cancel_right] at this
  exact this

theorem genXO {a b : Lt m} (hab : a.1 ≠ b.1) : pT (ev a : Lt m → K) (ev (pt a)) (ev b) ∈ Y := by
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [a.1, b.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2⟩ := hj
  set e : Lt m := (j, false)
  have hbe : b.1 ≠ e.1 := Ne.symm j2
  have hX := hY b e hbe hjs
  have hSp := isSp_xG h2 hq hbe hjs
  have xe : xG q b e *ᵥ ev e = ev e + ev b + q b • ev (pt e) := xG_ev_a h2 q hbe
  have xa : xG q b e *ᵥ ev a = ev a :=
    xG_ev_other h2 q (ne_of_cls (Ne.symm j1)) (ne_of_cls (by rw [pt_fst]; exact hab))
  have xpa : xG q b e *ᵥ ev (pt a) = ev (pt a) :=
    xG_ev_other h2 q (ne_of_cls (Ne.symm j1)) (ne_of_cls (by rw [pt_fst]; exact hab))
  have k1 := genXg h2 hm hq hY hall (a := a) (b := e) (Ne.symm j1) hjs
  have k2 := genXg h2 hm hq hY hall (a := a) (b := pt e) (Ne.symm j1) hjs
  have h1 := hX _ k1
  rw [kr_pT hSp, xa, xpa, xe, pT_add3, pT_add3, pT_smul3] at h1
  have := Y.sub_mem (Y.sub_mem h1 k1) (Y.smul_mem (q b) k2)
  convert this using 1
  abel

/-- **Every `pT e_x e_y e_z` lies in `Y`.** -/
theorem allPO (x y z : Lt m) : pT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with e | e
    · rw [← e]
      by_cases hz : z.1 = x.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, pT_rep h2]; exact Y.zero_mem
        · rw [e2]; exact genZO h2 hm hq hY hall x
      · exact (genB1O h2 hm hq hY hall (a := x) (b := z) (Ne.symm hz)).2
    · rw [e]
      by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, pT_rep h2]; exact Y.zero_mem
        · rw [e2, pT_swap23]
          have := genZO h2 hm hq hY hall (pt y)
          rwa [pt_pt] at this
      · have := genXO h2 hm hq hY hall (a := pt y) (b := z) (fun e' => hz (e'.symm.trans rfl))
        rwa [pt_pt] at this
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with e | e
      · have hzy : z.1 ≠ y.1 := e ▸ hxy
        rw [e, pT_swap23]; exact (genB1O h2 hm hq hY hall hzy).2
      · rw [e, pT_swap23]
        have := genXO h2 hm hq hY hall (a := pt z) (b := y) (e ▸ hxy)
        rwa [pt_pt] at this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with e | e
        · rw [e]; exact (genB1O h2 hm hq hY hall (a := z) (b := x) (fun h' => hxz h'.symm)).1
        · rw [e, pT_swap23]
          exact genB2O h2 hm hq hY hall (a := z) (b := x) (fun h' => hxz h'.symm)
      · exact pT_DO h2 hm hY hall ⟨hxy, hxz, hyz⟩

/-- **The basic vectors at distinct classes outside `s` generate `K1`.** -/
theorem genK1O : (K1 : Submodule K (I3 (Lt m) → K)) ≤ Y := by
  intro f hf
  rw [← Pm_fix hf.2, zp_span h2 hf.1, map_sum]
  exact Y.sum_mem fun t _ => by
    rw [map_smul]; exact Y.smul_mem _ (allPO h2 hm hq hY hall _ _ _)

end Gen

end GroupIso.W21Ax
