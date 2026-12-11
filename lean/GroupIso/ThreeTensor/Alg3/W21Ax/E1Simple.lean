import GroupIso.ThreeTensor.Alg3.W21Ax.E1Gen

/-!
# The layer `K1` of `e V^{⊗3}` for `Ω` in characteristic two: simplicity

For the standard quadratic form `Qs q` (`2 = 0`, `q` vanishing off the class `s`, at least ten
classes), a subspace `Y` with `A1 ≤ Y ≤ K1` invariant under the root elements `xG q c a` of `Ω`
(`GInv s q Y`) is `A1` or `K1` (`k1_simpleO`): the layer `K1 / A1` of `e V^{⊗3}` (`cubic:binary-pure-powers`, the type `ω₁ + ω₂`) stays simple for `Ω(Q)` in characteristic two ("This argument
applies to type `A`, symplectic type, and even orthogonal type alike").

* If a vector of `Y` has a value at three letters of distinct classes outside `s`, the
  concentration `conc6S` and the exchange `tw` give a basic vector `uT` (`conc_EO`), the transport
  `transport3` all of them, and `genK1O` gives `K1 ≤ Y`.
* Otherwise the values of the vectors of `Y` at all triples of distinct classes vanish
  (`distZ`, reading the class `s` off by `xG`), and the root elements `xG` with a pivot outside
  `s` give the relations of the insertion case of `GroupIso.W18Ax.ins_caseE` (`valsB`, `relAll`,
  `valsC`, `valsE`), so `Y ≤ range insE` (`ins_caseO`) and `Y = A1`.

All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Rows of `xG` -/

theorem rowId_xG (q : Lt m → K) {c a x : Lt m} (h1 : x ≠ c) (h3 : x ≠ pt a) :
    RowId (xG q c a) x := fun u => by
  simp only [xG, Matrix.add_apply, Matrix.one_apply, rv_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  have e1 : ¬(c = x ∧ a = u) := fun h => h1 h.1.symm
  have e2 : ¬(pt a = x ∧ pt c = u) := fun h => h3 h.1.symm
  have e3 : ¬(pt a = x ∧ a = u) := fun h => h3 h.1.symm
  simp [e1, e2, e3]

section Two

variable (h2 : (2 : K) = 0) (q : Lt m → K)
include h2

theorem sum_xG_pta {c a : Lt m} (hca : c.1 ≠ a.1) (F : Lt m → K) :
    ∑ u, xG q c a (pt a) u * F u = F (pt a) + F (pt c) + q c * F a := by
  have h : pt a ≠ c := fun e => hca (by rw [← e, pt_fst])
  rw [sum_xG h2]
  simp [h]
  ring

theorem nop1 {c a : Lt m} (hca : c.1 ≠ a.1) {j k : Lt m} (hj1 : j ≠ c) (hj2 : j ≠ pt a)
    (hk1 : k ≠ c) (hk2 : k ≠ pt a) (y : I3 (Lt m) → K) :
    (kr (xG q c a) (xG q c a) (xG q c a) *ᵥ y - y) (pt a, j, k) =
      y (pt c, j, k) + q c * y (a, j, k) := by
  rw [Pi.sub_apply, kr_eval1 (rowId_xG q hj1 hj2) (rowId_xG q hk1 hk2), sum_xG_pta h2 q hca]
  ring

theorem nop2 {c a : Lt m} (hca : c.1 ≠ a.1) {i k : Lt m} (hi1 : i ≠ c) (hi2 : i ≠ pt a)
    (hk1 : k ≠ c) (hk2 : k ≠ pt a) (y : I3 (Lt m) → K) :
    (kr (xG q c a) (xG q c a) (xG q c a) *ᵥ y - y) (i, pt a, k) =
      y (i, pt c, k) + q c * y (i, a, k) := by
  rw [Pi.sub_apply, kr_eval2 (rowId_xG q hi1 hi2) (rowId_xG q hk1 hk2), sum_xG_pta h2 q hca]
  ring

theorem nop3 {c a : Lt m} (hca : c.1 ≠ a.1) {i j : Lt m} (hi1 : i ≠ c) (hi2 : i ≠ pt a)
    (hj1 : j ≠ c) (hj2 : j ≠ pt a) (y : I3 (Lt m) → K) :
    (kr (xG q c a) (xG q c a) (xG q c a) *ᵥ y - y) (i, j, pt a) =
      y (i, j, pt c) + q c * y (i, j, a) := by
  rw [Pi.sub_apply, kr_eval3 (rowId_xG q hi1 hi2) (rowId_xG q hj1 hj2), sum_xG_pta h2 q hca]
  ring

end Two

/-! ## The case without values at triples of distinct classes -/

section Noval

variable (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
  (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
  (h0 : ∀ y ∈ Y, ∀ a b c : Lt m, DistC a b c → a.1 ≠ s → b.1 ≠ s → c.1 ≠ s → y (a, b, c) = 0)
include h2 hm hq hY h0

omit h2 hm hq h0 in
theorem nopG_mem {c a : Lt m} (hca : c.1 ≠ a.1) (ha : a.1 ≠ s) {y : I3 (Lt m) → K}
    (hy : y ∈ Y) : kr (xG q c a) (xG q c a) (xG q c a) *ᵥ y - y ∈ Y :=
  Y.sub_mem (hY c a hca ha y hy) hy

omit hq in
/-- **The values at all triples of distinct classes vanish.** -/
theorem distZ {y : I3 (Lt m) → K} (hy : y ∈ Y) {x₁ x₂ x₃ : Lt m} (hD : DistC x₁ x₂ x₃) :
    y (x₁, x₂, x₃) = 0 := by
  obtain ⟨d12, d13, d23⟩ := hD
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [x₁.1, x₂.1, x₃.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  set a : Lt m := (j, false)
  have ha1 : a.1 ≠ x₁.1 := j1
  have ha2 : a.1 ≠ x₂.1 := j2
  have ha3 : a.1 ≠ x₃.1 := j3
  by_cases s1 : x₁.1 = s
  · have s2 : x₂.1 ≠ s := fun h => d12 (s1.trans h.symm)
    have s3 : x₃.1 ≠ s := fun h => d13 (s1.trans h.symm)
    have hca : (pt x₁).1 ≠ a.1 := Ne.symm ha1
    have e := nop1 h2 q hca (j := x₂) (k := x₃) (ne_of_cls (by rw [pt_fst]; exact Ne.symm d12))
      (ne_of_cls (by rw [pt_fst]; exact ha2.symm))
      (ne_of_cls (by rw [pt_fst]; exact Ne.symm d13))
      (ne_of_cls (by rw [pt_fst]; exact ha3.symm)) y
    rw [pt_pt] at e
    have z1 := h0 _ (nopG_mem hY hca hjs hy) (pt a) x₂ x₃ ⟨ha2, ha3, d23⟩ hjs s2 s3
    have z2 := h0 y hy a x₂ x₃ ⟨ha2, ha3, d23⟩ hjs s2 s3
    rw [z1, z2, mul_zero, add_zero] at e
    exact e.symm
  by_cases s2 : x₂.1 = s
  · have s3 : x₃.1 ≠ s := fun h => d23 (s2.trans h.symm)
    have hca : (pt x₂).1 ≠ a.1 := Ne.symm ha2
    have e := nop2 h2 q hca (i := x₁) (k := x₃) (ne_of_cls (by rw [pt_fst]; exact d12))
      (ne_of_cls (by rw [pt_fst]; exact ha1.symm))
      (ne_of_cls (by rw [pt_fst]; exact Ne.symm d23))
      (ne_of_cls (by rw [pt_fst]; exact ha3.symm)) y
    rw [pt_pt] at e
    have z1 := h0 _ (nopG_mem hY hca hjs hy) x₁ (pt a) x₃ ⟨ha1.symm, d13, ha3⟩ s1
      hjs s3
    have z2 := h0 y hy x₁ a x₃ ⟨ha1.symm, d13, ha3⟩ s1 hjs s3
    rw [z1, z2, mul_zero, add_zero] at e
    exact e.symm
  by_cases s3 : x₃.1 = s
  · have hca : (pt x₃).1 ≠ a.1 := Ne.symm ha3
    have e := nop3 h2 q hca (i := x₁) (j := x₂) (ne_of_cls (by rw [pt_fst]; exact d13))
      (ne_of_cls (by rw [pt_fst]; exact ha1.symm)) (ne_of_cls (by rw [pt_fst]; exact d23))
      (ne_of_cls (by rw [pt_fst]; exact ha2.symm)) y
    rw [pt_pt] at e
    have z1 := h0 _ (nopG_mem hY hca hjs hy) x₁ x₂ (pt a) ⟨d12, ha1.symm, ha2.symm⟩
      s1 s2 hjs
    have z2 := h0 y hy x₁ x₂ a ⟨d12, ha1.symm, ha2.symm⟩ s1 s2 hjs
    rw [z1, z2, mul_zero, add_zero] at e
    exact e.symm
  exact h0 y hy _ _ _ ⟨d12, d13, d23⟩ s1 s2 s3

theorem valsBg {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m} (had : a.1 ≠ d.1) (ha : a.1 ≠ s) :
    y (a, a, d) = 0 := by
  obtain ⟨k, hk, hks⟩ := fresh1 (s := s) [a.1, d.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  have hca : ((k, false) : Lt m).1 ≠ a.1 := hk.1
  have hcd : ((k, false) : Lt m).1 ≠ d.1 := hk.2
  have := distZ h2 hm hY h0 (Y.sub_mem (pres_xS hq hY hca hks ha y hy) hy) ⟨hca, hcd, had⟩
  rw [Pi.sub_apply, kr_xS_eval_B hca hcd had] at this
  simpa using this

/-- **The relation `y(c, c', b) = y(a, a', b)`** (`a` outside `s`). -/
theorem valsRelP {y : I3 (Lt m) → K} (hy : y ∈ Y) {a c b : Lt m} (hca : c.1 ≠ a.1)
    (hcb : c.1 ≠ b.1) (hab : a.1 ≠ b.1) (ha : a.1 ≠ s) :
    y (c, pt c, b) = y (a, pt a, b) := by
  have hb1 : b ≠ c := ne_of_cls (Ne.symm hcb)
  have hb2 : b ≠ pt a := ne_of_cls (by rw [pt_fst]; exact Ne.symm hab)
  have n1 : pt a ≠ c := ne_of_cls (by rw [pt_fst]; exact Ne.symm hca)
  have n2 : c ≠ pt a := ne_of_cls (by rw [pt_fst]; exact hca)
  have e := distZ h2 hm hY h0 (nopG_mem hY hca ha hy)
    (x₁ := c) (x₂ := pt a) (x₃ := b) ⟨hca, hcb, hab⟩
  rw [Pi.sub_apply, kr_eval12 (rowId_xG q hb1 hb2)] at e
  simp only [sum_xG h2, n1, n2, ite_true, ite_false, add_zero] at e
  have z1 := distZ h2 hm hY h0 hy (x₁ := c) (x₂ := a) (x₃ := b) ⟨hca, hcb, hab⟩
  have z2 := distZ h2 hm hY h0 hy (x₁ := a) (x₂ := pt c) (x₃ := b) ⟨Ne.symm hca, hab, hcb⟩
  have z3 := valsBg h2 hm hq hY h0 hy (a := a) (d := b) hab ha
  linear_combination e - q c * z1 - z2 - q c * z3 - y (a, pt a, b) * h2

theorem relAll {y : I3 (Lt m) → K} (hy : y ∈ Y) {x z b : Lt m} (hxb : x.1 ≠ b.1)
    (hzb : z.1 ≠ b.1) : y (x, pt x, b) = y (z, pt z, b) := by
  obtain ⟨j, hj, hjs⟩ := fresh1 (s := s) [x.1, z.1, b.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  rw [valsRelP h2 hm hq hY h0 hy (a := (j, false)) (c := x) (b := b) (Ne.symm j1) hxb j3 hjs,
    valsRelP h2 hm hq hY h0 hy (a := (j, false)) (c := z) (b := b) (Ne.symm j2) hzb j3 hjs]

theorem valsBs {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m} (had : a.1 ≠ d.1) (ha : a.1 = s) :
    y (a, a, d) = 0 := by
  have hds : d.1 ≠ s := fun h => had (ha.trans h.symm)
  obtain ⟨k, hk, hks⟩ := fresh1 (s := s) [a.1, d.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  set c : Lt m := (k, false)
  have hac : (pt a).1 ≠ c.1 := Ne.symm hk.1
  have hcd : c.1 ≠ d.1 := hk.2
  have hd1 : d ≠ pt a := ne_of_cls (by rw [pt_fst]; exact Ne.symm had)
  have hd2 : d ≠ pt c := ne_of_cls (by rw [pt_fst]; exact Ne.symm hcd)
  have n1 : pt c ≠ pt a := ne_of_cls (by rw [pt_fst, pt_fst]; exact Ne.symm hac)
  have e := valsBg h2 hm hq hY h0 (nopG_mem hY hac hks hy) (a := pt c) (d := d) hcd
    hks
  rw [Pi.sub_apply, kr_eval12 (rowId_xG q hd1 hd2)] at e
  simp only [sum_xG h2, n1, pt_pt, ite_true, ite_false, zero_add] at e
  have z1 := distZ h2 hm hY h0 hy (x₁ := pt c) (x₂ := a) (x₃ := d) ⟨hac.symm, hcd, had⟩
  have z2 := distZ h2 hm hY h0 hy (x₁ := a) (x₂ := pt c) (x₃ := d) ⟨hac, had, hcd⟩
  have z3 := distZ h2 hm hY h0 hy (x₁ := a) (x₂ := c) (x₃ := d) ⟨hac, had, hcd⟩
  have z4 := distZ h2 hm hY h0 hy (x₁ := c) (x₂ := a) (x₃ := d) ⟨hac.symm, hcd, had⟩
  have z5 := valsBg h2 hm hq hY h0 hy (a := c) (d := d) hcd hks
  have r := relAll h2 hm hq hY h0 hy (x := pt c) (z := c) (b := d) hcd hcd
  rw [pt_pt] at r
  linear_combination e - z1 - z2 - q (pt a) * z3 - q (pt a) * z4 - q (pt a) ^ 2 * z5 -
    q (pt a) * r - q (pt a) * y (c, pt c, d) * h2

theorem valsB {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m} (had : a.1 ≠ d.1) :
    y (a, a, d) = 0 := by
  by_cases ha : a.1 = s
  · exact valsBs h2 hm hq hY h0 hy had ha
  · exact valsBg h2 hm hq hY h0 hy had ha

theorem valsC (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b : Lt m} (hab : a.1 ≠ b.1) :
    y (b, a, pt a) = 0 := by
  have hp := mem_Tp.1 (hYZ hy).1
  have hc := (mem_ker_cyc.1 (hYZ hy).2) a (pt a) b
  have e2 : y (pt a, b, a) = y (a, pt a, b) := by
    rw [hp (pt a) a b]
    have := relAll h2 hm hq hY h0 hy (x := pt a) (z := a) (b := b) hab hab
    rwa [pt_pt] at this
  rw [e2] at hc
  linear_combination hc - y (a, pt a, b) * h2

theorem valsEg (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) (a : Lt m) (k : Fin m)
    (hk : k ≠ a.1) (hks : k ≠ s) (ha : a.1 ≠ s) :
    y (a, a, pt a) = y ((k, false), (k, true), a) := by
  have hca : ((k, false) : Lt m).1 ≠ a.1 := hk
  set y' := kr (xS (k, false) a) (xS (k, false) a) (xS (k, false) a) *ᵥ y - y
  have hy' : y' ∈ Y := Y.sub_mem (pres_xS hq hY hca hks ha y hy) hy
  have e := valsC h2 hm hq hY h0 hYZ hy' (a := a) (b := (k, false)) (Ne.symm hca)
  simp only [y', Pi.sub_apply, kr_xS_eval_D hca, sg_two h2, one_mul] at e
  have hp := mem_Tp.1 (hYZ hy).1
  rw [valsB h2 hm hq hY h0 hy (a := a) (d := pt (k, false)) (Ne.symm hca),
    hp (k, false) (pt (k, false)) a] at e
  rw [pt_false] at e
  linear_combination e

theorem valsEs (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) (a : Lt m) (k : Fin m)
    (hk : k ≠ a.1) (hks : k ≠ s) :
    y (a, a, pt a) = y ((k, false), (k, true), a) := by
  set c : Lt m := (k, false)
  show y (a, a, pt a) = y (c, pt c, a)
  have hac : a.1 ≠ c.1 := Ne.symm hk
  have hp := mem_Tp.1 (hYZ hy).1
  have hcy := mem_ker_cyc.1 (hYZ hy).2
  have n1 : a ≠ pt c := ne_of_cls (by rw [pt_fst]; exact hac)
  have n2 : pt c ≠ a := ne_of_cls (by rw [pt_fst]; exact Ne.symm hac)
  have e := valsB h2 hm hq hY h0 (nopG_mem hY hac hks hy) (a := a) (d := pt c) hac
  rw [Pi.sub_apply, kr_nested] at e
  simp only [sum_xG h2, n1, n2, ite_true, ite_false, add_zero] at e
  have z1 := valsB h2 hm hq hY h0 hy (a := a) (d := c) hac
  have z2 := valsC h2 hm hq hY h0 hYZ hy (a := c) (b := a) (Ne.symm hac)
  have z3 : y (a, c, c) = 0 := by
    have := hcy a c c
    rw [hp c c a, valsBg h2 hm hq hY h0 hy (a := c) (d := a) (Ne.symm hac) hks] at this
    linear_combination this
  have z4 := valsC h2 hm hq hY h0 hYZ hy (a := a) (b := c) hac
  have z5 : y (c, a, c) = 0 := by
    rw [hp c c a]; exact valsBg h2 hm hq hY h0 hy (a := c) (d := a) (Ne.symm hac) hks
  have z6 := valsBg h2 hm hq hY h0 hy (a := c) (d := pt a) (by rw [pt_fst]; exact Ne.symm hac)
    hks
  have z7 : y (c, c, c) = 0 := by
    have := hcy c c c
    linear_combination this - y (c, c, c) * h2
  have t1 : y (a, c, pt a) = y (a, pt a, c) := hp a (pt a) c
  have t2 : y (c, a, pt c) = y (c, pt c, a) := hp c (pt c) a
  obtain ⟨k', hk', hk's⟩ := fresh1 (s := s) [a.1, c.1] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
  have t3 := valsEg h2 hm hq hY h0 hYZ hy c k' hk'.2 hk's hks
  have t4 := relAll h2 hm hq hY h0 hy (x := a) (z := ((k', false) : Lt m)) (b := c) hac hk'.2
  rw [pt_false] at t4
  linear_combination e - q a * z1 - z2 - q a * z3 - z4 - q a * z5 - z6 - q a * z7 - t1 - t2 -
    t3 + t4 - y (c, pt c, a) * h2 - y (a, pt a, c) * h2

theorem valsE (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) (a : Lt m) (k : Fin m)
    (hk : k ≠ a.1) (hks : k ≠ s) : y (a, a, pt a) = y ((k, false), (k, true), a) :=
  valsEs h2 hm hq hY h0 hYZ hy a k hk hks

/-- **The insertion case.** -/
theorem ins_caseO (hYZ : Y ≤ Zp) : Y ≤ LinearMap.range insE := by
  intro y hy
  choose kb hkb using fun b : Lt m => fresh1 (s := s) [b.1] (by simp; omega)
  have hkb1 : ∀ b : Lt m, kb b ≠ b.1 := fun b => by
    have := (hkb b).1; simpa using this
  set μ : Lt m → K := fun b => y ((kb b, false), (kb b, true), b)
  refine ⟨μ, ?_⟩
  have hjm : ∀ a, (Jm : Matrix (Lt m) (Lt m) K) a (pt a) = 1 := fun a => by
    simp [Jm_apply, sg_two h2]
  have hdiff : insE μ - y = 0 := by
    refine zp_zero_of h2 (Submodule.sub_mem _ (insE_mem μ) (hYZ hy)) (fun a b c hD => ?_)
      (fun a d had => ?_) (fun a d had => ?_) (fun a => ?_)
    · rw [Pi.sub_apply, distZ h2 hm hY h0 hy hD, insE_apply, Jm_ne hD.1, Jm_ne hD.2.1]; ring
    · rw [Pi.sub_apply, valsB h2 hm hq hY h0 hy had, insE_apply, Jm_diag, Jm_ne had]; ring
    · have := relAll h2 hm hq hY h0 hy (x := a) (z := ((kb d, false) : Lt m)) (b := d) had
        (hkb1 d)
      rw [pt_false] at this
      rw [Pi.sub_apply, this, insE_apply, hjm, Jm_ne had]
      simp [μ]
    · rw [Pi.sub_apply, valsE h2 hm hq hY h0 hYZ hy a (kb a) (hkb1 a) (hkb a).2, insE_apply,
        Jm_diag, hjm]
      simp [μ]
  exact sub_eq_zero.1 hdiff

end Noval

/-! ## Simplicity -/

/-- **A value at three letters of distinct classes outside `s` gives a basic vector `uT`.** -/
theorem conc_EO (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
    (hYZ : Y ≤ Zp) {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b c : Lt m} (hD : DistC a b c)
    (sa : a.1 ≠ s) (sb : b.1 ≠ s) (sc : c.1 ≠ s) (hv : y (a, b, c) ≠ 0) :
    ∃ x y z : Lt m, DistC x y z ∧ x.1 ≠ s ∧ y.1 ≠ s ∧ z.1 ≠ s ∧
      uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, s₁, s₂, s₃, g, hgY, v₁, v₂, v₃, hval⟩ :=
    conc6S hq hY hm hy hD.1 hD.2.1 hD.2.2 sa sb sc
  have n₁₂ : e₁ ≠ e₂ := ne_of_cls h₁₂
  have n₁₃ : e₁ ≠ e₃ := ne_of_cls h₁₃
  have n₂₃ : e₂ ≠ e₃ := ne_of_cls h₂₃
  have hg := zp_eq_of_support h2 n₁₂ n₁₃ n₂₃ (hYZ hgY) (fun ι h => v₁ ι h) (fun ι h => v₂ ι h)
    (fun ι h => v₃ ι h)
  set α := g (e₁, e₂, e₃)
  set β := g (e₂, e₁, e₃)
  have hα : α ≠ 0 := by rw [show α = y (a, b, c) from hval]; exact hv
  have key : uT (ev e₃ : Lt m → K) (ev e₁) (ev e₂) =
      uT (ev e₂ : Lt m → K) (ev e₁) (ev e₃) + uT (ev e₁) (ev e₂) (ev e₃) := uT_third h2 _ _ _
  have hD' : DistC e₃ e₁ e₂ := ⟨Ne.symm h₁₃, Ne.symm h₂₃, h₁₂⟩
  refine ⟨e₃, e₁, e₂, hD', s₃, s₁, s₂, ?_⟩
  by_cases hab : α + β = 0
  · have hβ : β = α := by linear_combination hab - α * h2
    rw [hβ, ← smul_add, ← key] at hg
    rw [hg] at hgY
    exact mem_of_smul_memL hα hgY
  · have hW := pres_tw hq hY (c := e₂) (a := e₁)
      (Ne.symm h₁₂) s₂ s₁
    have hWg := hW g hgY
    have hWg' : kr (tw e₂ e₁) (tw e₂ e₁) (tw e₂ e₁) *ᵥ g =
        α • uT (ev e₁ : Lt m → K) (ev e₂) (ev e₃) + β • uT (ev e₂ : Lt m → K) (ev e₁) (ev e₃) := by
      conv_lhs => rw [hg]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, kr_uT, kr_uT,
        tw_ev_a h2 (Ne.symm h₁₂), tw_ev_c h2 (Ne.symm h₁₂),
        tw_ev_other (Ne.symm h₁₃) (Ne.symm h₂₃)]
    have hsum : g + kr (tw e₂ e₁) (tw e₂ e₁) (tw e₂ e₁) *ᵥ g =
        (α + β) • uT (ev e₃ : Lt m → K) (ev e₁) (ev e₂) := by
      rw [hWg', key]
      conv_lhs => rw [hg]
      module
    have hmem := Y.add_mem hgY hWg
    rw [hsum] at hmem
    exact mem_of_smul_memL hab hmem

/-- **The layer `K1 / A1` is simple for `Ω`** (`2 = 0`, `q` vanishing off the class `s`, ten
classes). -/
theorem k1_simpleO (h2 : (2 : K) = 0) (hm : 10 ≤ m) {s : Fin m} {q : Lt m → K}
    (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0) {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y)
    (hAY : (A1 : Submodule K (I3 (Lt m) → K)) ≤ Y) (hYK : Y ≤ K1) : Y = A1 ∨ Y = K1 := by
  have hYZ : Y ≤ Zp := hYK.trans inf_le_left
  by_cases hex : ∃ y ∈ Y, ∃ a b c : Lt m, DistC a b c ∧ a.1 ≠ s ∧ b.1 ≠ s ∧ c.1 ≠ s ∧
      y (a, b, c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hD, sa, sb, sc, hv⟩ := hex
    obtain ⟨x₁, x₂, x₃, hD', s₁, s₂, s₃, h1⟩ := conc_EO h2 hm hq hY hYZ hy hD sa sb sc hv
    have hall : ∀ x y z : Lt m, DistC x y z → x.1 ≠ s → y.1 ≠ s → z.1 ≠ s →
        uT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := fun x y z hD'' sx sy sz =>
      transport3 h2 hq hY uT (fun A u v w => kr_uT A u v w) hm hD'.1 hD'.2.1 hD'.2.2 hD''.1
        hD''.2.1 hD''.2.2 s₁ s₂ s₃ sx sy sz h1
    exact le_antisymm hYK (genK1O h2 hm hq hY hall)
  · left
    have h0 : ∀ y ∈ Y, ∀ a b c : Lt m, DistC a b c → a.1 ≠ s → b.1 ≠ s → c.1 ≠ s →
        y (a, b, c) = 0 := fun y hy a b c hD sa sb sc =>
      by_contra fun hne => hex ⟨y, hy, a, b, c, hD, sa, sb, sc, hne⟩
    have hins := ins_caseO h2 hm hq hY h0 hYZ
    exact le_antisymm (fun y hy => ⟨hYK hy, hins hy⟩) hAY

end GroupIso.W21Ax
