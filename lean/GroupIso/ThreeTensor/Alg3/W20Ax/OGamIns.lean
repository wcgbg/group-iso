import GroupIso.ThreeTensor.Alg3.W20Ax.OGamGen

/-!
# The insertion case on `Γ³V` of the orthogonal cube in characteristic three

In the standard orthogonal coordinates (`GroupIso.W15Ax`, `3 = 0`, at least nine hyperbolic
classes), let `insG v = ins₁₂ v + ins₁₃ v + ins₂₃ v` be the symmetrized insertion of `V` into the
cube. `ins_caseG`: if `Y ≤ KG` is `Ω`-invariant and no vector of `Y` has a value at three
hyperbolic letters without partners (`e_a e_b e_c` with distinct classes or `e_a e_a e_b`), then
`Y` lies in the image of `insG`. Proof, by root elements of `Ω` (`xR`, `xZ`):

* the values with an anisotropic letter and no partner pair vanish (`ins_one`, `ins_two`,
  `ins_three`);
* `y(a, a', w) = μ(w)` does not depend on the hyperbolic pair (`ins_pairH`), and
  `y(z, z, w) = d_z⁻¹ μ(w)` (`ins_pairZ`);
* `κ = y(w, w', w) - 2 μ(w)` does not depend on `w` (`ins_rel`), and the contraction gives
  `(n + 2) μ(w) + 2κ = 0` (`ins_c12`); applied to `y` and to a root-element translate of `y` this
  forces `κ = 0` (`ins_kappa`);
* hence `y = insG μ` (`ins_caseG`).

This is the step "a submodule without values at the displayed weights lies in the insertions of
the natural module" (`cubic:levi-reduction`, `cubic:binary-pure-powers`) for `Γ³V` of the orthogonal groups in
characteristic three. All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The symmetrized insertion `v ↦ ins₁₂ v + ins₁₃ v + ins₂₃ v`. -/
noncomputable def insG (d : Fin k → K) : (OL m k → K) →ₗ[K] (I3 (OL m k) → K) :=
  ins12 d + ins13 d + ins23 d

theorem insG_apply (v : OL m k → K) (x y z : OL m k) :
    insG d v (x, y, z) = Hm d x y * v z + Hm d x z * v y + Hm d y z * v x := rfl

theorem insG_12 (v : OL m k → K) (x y z : OL m k) : insG d v (y, x, z) = insG d v (x, y, z) := by
  simp only [insG_apply, Hm_symm d y x]; ring

theorem insG_23 (v : OL m k → K) (x y z : OL m k) : insG d v (x, z, y) = insG d v (x, y, z) := by
  simp only [insG_apply, Hm_symm d z y]; ring

theorem Hm_ne {x y : OL m k} (h : y ≠ ptO x) : Hm d x y = 0 := by
  rw [Hm_apply]; exact ite_eq_right h

theorem Hm_ll (a b : Lt m) : Hm d (.inl a : OL m k) (.inl b) = if b = pt a then 1 else 0 := by
  rw [Hm_apply]; simp

theorem Hm_lr (a : Lt m) (z : Fin k) : Hm d (.inl a : OL m k) (.inr z) = 0 := by
  rw [Hm_apply]; simp

theorem Hm_rr (z w : Fin k) : Hm d (.inr z : OL m k) (.inr w) = if w = z then (d z)⁻¹ else 0 := by
  rw [Hm_apply]; simp

/-- The value at the reference pair. -/
noncomputable def muG (hm : 9 ≤ m) (g : I3 (OL m k) → K) (w : OL m k) : K :=
  g (.inl (refL (by omega) w), .inl (pt (refL (by omega) w)), w)

section Ins

variable (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
  (h2 : (2 : K) ≠ 0) (hm : 9 ≤ m) (hYK : Y ≤ KG d)
  (hz : ∀ y ∈ Y, ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
    y (.inl a, .inl b, .inl c) = 0)
  (hz2 : ∀ y ∈ Y, ∀ a b : Lt m, a.1 ≠ b.1 → y (.inl a, .inl a, .inl b) = 0)

include hd hY h2 hm hYK hz hz2

omit hd hY h2 hm hz hz2 in
theorem ins_gam {g : I3 (OL m k) → K} (hg : g ∈ Y) : g ∈ Gam := (hYK hg).1.1

omit hd hY h2 hm hYK in
theorem ins_hyp {g : I3 (OL m k) → K} (hg : g ∈ Y) (a b x : Lt m) (hab : a.1 ≠ b.1 ∨ a = b)
    (hxa : x.1 ≠ a.1) (hxb : x.1 ≠ b.1) : g (.inl a, .inl b, .inl x) = 0 := by
  rcases hab with hab | rfl
  · exact hz g hg a b x hab (Ne.symm hxa) (Ne.symm hxb)
  · exact hz2 g hg a x (Ne.symm hxa)

omit hYK in
theorem ins_one {g : I3 (OL m k) → K} (hg : g ∈ Y) (a b : Lt m) (hab : a.1 ≠ b.1 ∨ a = b)
    (z : Fin k) : g (.inl a, .inl b, .inr z) = 0 := by
  obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc he'
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨he1, he2⟩ := he'
  have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
  have h0 := ins_hyp hz hz2 hG a b (c, false) hab (by cls_ne') (by cls_ne')
  rw [kr_xZ_eval3 hec z (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))
    (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))] at h0
  rw [ins_hyp hz hz2 hg a b (c, false) hab (by cls_ne') (by cls_ne'),
    ins_hyp hz hz2 hg a b (pt (e, false)) hab (by cls_ne') (by cls_ne'),
    ins_hyp hz hz2 hg a b (e, false) hab (by cls_ne') (by cls_ne')] at h0
  linear_combination h0

theorem ins_two {g : I3 (OL m k) → K} (hg : g ∈ Y) (a : Lt m) (w z : Fin k) (hwz : w ≠ z) :
    g (.inl a, .inr w, .inr z) = 0 := by
  obtain ⟨c, e, hc, he', hec⟩ := exists_fresh2 hm [a.1] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc he'
  have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
  have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
  have key : ∀ G ∈ Y, ∀ x : Lt m, x.1 ≠ a.1 → G (.inl a, .inr w, .inl x) = 0 := fun G hG' x hx => by
    rw [(gam_vals (ins_gam hYK hG') _ _ _).1]
    exact ins_one hd hY h2 hm hz hz2 hG' a x (Or.inl (Ne.symm hx)) w
  have h0 := key _ hG (c, false) (by cls_ne')
  rw [kr_xZ_eval3 hec z (nL (by cls_ne')) (by simp) (nL (by cls_ne')) (nL (by cls_ne'))
    (by simp) hw (by simp) (by simp)] at h0
  rw [key g hg (c, false) (by cls_ne'), key g hg (pt (e, false)) (by cls_ne'),
    key g hg (e, false) (by cls_ne')] at h0
  linear_combination h0

theorem ins_three {g : I3 (OL m k) → K} (hg : g ∈ Y) (u w z : Fin k) (huw : u ≠ w) (huz : u ≠ z)
    (hwz : w ≠ z) : g (.inr u, .inr w, .inr z) = 0 := by
  obtain ⟨c, e, -, -, hec⟩ := exists_fresh2 hm [] (by simp)
  have hu : (Sum.inr u : OL m k) ≠ .inr z := by simpa using huz
  have hw : (Sum.inr w : OL m k) ≠ .inr z := by simpa using hwz
  have hG := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
  have key : ∀ G ∈ Y, ∀ x : Lt m, G (.inr u, .inr w, .inl x) = 0 := fun G hG' x => by
    rw [(gam_vals (ins_gam hYK hG') _ _ _).2.2.1]
    exact ins_two hd hY h2 hm hYK hz hz2 hG' x u w huw
  have h0 := key _ hG (c, false)
  rw [kr_xZ_eval3 hec z (by simp) hu (by simp) (by simp) (by simp) hw (by simp) (by simp)] at h0
  rw [key g hg, key g hg, key g hg] at h0
  linear_combination h0

omit hYK in
/-- Values at two hyperbolic letters of distinct classes and a letter of a third class. -/
theorem ins_freeW {g : I3 (OL m k) → K} (hg : g ∈ Y) (x y : Lt m) (hxy : x.1 ≠ y.1)
    (w : OL m k) (hwx : ∀ s, w ≠ .inl (x.1, s)) (hwy : ∀ s, w ≠ .inl (y.1, s)) :
    g (.inl x, .inl y, w) = 0 := by
  rcases w with ⟨j, t⟩ | z
  · refine hz g hg x y (j, t) hxy (fun e => hwx t ?_) (fun e => hwy t ?_)
    · rw [e]
    · rw [e]
  · exact ins_one hd hY h2 hm hz hz2 hg x y (Or.inl hxy) z

/-- Values at a hyperbolic letter, an anisotropic letter `z` and a letter `w ≠ z` of another
class. -/
theorem ins_mixed {g : I3 (OL m k) → K} (hg : g ∈ Y) (x : Lt m) (z : Fin k) (w : OL m k)
    (hw : w ≠ .inr z) (hwx : ∀ s, w ≠ .inl (x.1, s)) : g (.inl x, .inr z, w) = 0 := by
  rcases w with ⟨j, t⟩ | u
  · rw [(gam_vals (ins_gam hYK hg) _ _ _).1]
    exact ins_one hd hY h2 hm hz hz2 hg x (j, t) (Or.inl fun e => hwx t (by rw [e])) z
  · exact ins_two hd hY h2 hm hYK hz hz2 hg x z u (fun e => hw (by rw [e]))

/-- **The hyperbolic partner values.** -/
theorem ins_pairH {g : I3 (OL m k) → K} (hg : g ∈ Y) (a : Lt m) (w : OL m k)
    (hw : ∀ s, w ≠ .inl (a.1, s)) : g (.inl a, .inl (pt a), w) = muG hm g w := by
  have hm2 : 2 ≤ m := by omega
  have hG : ∀ {g : I3 (OL m k) → K}, g ∈ Y → g ∈ Gam := fun hg =>
    ins_gam hYK hg
  have rel : ∀ x y : Lt m, x.1 ≠ y.1 → (∀ s, w ≠ .inl (x.1, s)) → (∀ s, w ≠ .inl (y.1, s)) →
      g (.inl x, .inl (pt x), w) = g (.inl y, .inl (pt y), w) := by
    intro x y hxy hwx hwy
    have hG' := pres_xR hd hY h2 (a := pt y) (b := x) (Ne.symm hxy) g hg
    have h0 := ins_freeW hd hY h2 hm hz hz2 hG' (pt y) (pt x) (Ne.symm hxy) w
      (fun s => hwy s) (fun s => hwx s)
    rw [kr_xR_pair hxy (hwy _) (hwx _)] at h0
    rw [ins_freeW hd hY h2 hm hz hz2 hg (pt y) (pt x) (Ne.symm hxy) w (fun s => hwy s)
      (fun s => hwx s), ins_freeW hd hY h2 hm hz hz2 hg x y hxy w hwx hwy,
      (gam_vals (hG hg) _ _ _).2.1] at h0
    linear_combination h0
  have hwR := refC_spec hm2 w
  unfold muG
  by_cases hc : a.1 = (refL hm2 w).1
  · rcases eq_or_eq_pt hc with e | e
    · rw [e]
    · rw [e, pt_pt, (gam_vals (hG hg) _ _ _).2.1]
  · exact rel a (refL hm2 w) hc hw hwR

/-- **The anisotropic partner values.** -/
theorem ins_pairZ {g : I3 (OL m k) → K} (hg : g ∈ Y) (z : Fin k) (w : OL m k)
    (hw : w ≠ .inr z) : g (.inr z, .inr z, w) = (d z)⁻¹ * muG hm g w := by
  have hG : ∀ {g : I3 (OL m k) → K}, g ∈ Y → g ∈ Gam := fun hg =>
    ins_gam hYK hg
  obtain ⟨c, e, hec, hwc, hwe⟩ := exists_fresh_w hm w
  have hGm := pres_xZ (c := (c, false)) (e := (e, false)) (z := z) hd hY h2 hec g hg
  have h0 := ins_mixed hd hY h2 hm hYK hz hz2 hGm (c, false) z w hw hwc
  rw [kr_eval12 (rowId_xZ (hwc false) hw (hwe false) (hwe true))] at h0
  simp only [sum_xZ_z, sum_xZ_c (c := (c, false)) (e := (e, false)) hec] at h0
  have m1 := ins_mixed hd hY h2 hm hYK hz hz2 hg (c, false) z w hw hwc
  have m2 : g (.inr z, .inl (pt (c, false)), w) = 0 := by
    rw [(gam_vals (hG hg) _ _ _).2.1]
    exact ins_mixed hd hY h2 hm hYK hz hz2 hg _ z w hw (fun s => hwc s)
  have m3 := ins_mixed hd hY h2 hm hYK hz hz2 hg (pt (e, false)) z w hw (fun s => hwe s)
  have m4 := ins_freeW hd hY h2 hm hz hz2 hg (pt (e, false)) (pt (c, false)) hec w
    (fun s => hwe s) (fun s => hwc s)
  have m5 := ins_mixed hd hY h2 hm hYK hz hz2 hg (e, false) z w hw hwe
  have m6 := ins_freeW hd hY h2 hm hz hz2 hg (e, false) (pt (c, false)) hec w hwe
    (fun s => hwc s)
  rw [m1, m2, m3, m4, m5, m6] at h0
  rw [← ins_pairH hd hY h2 hm hYK hz hz2 hg (c, false) w hwc]
  linear_combination h0

/-- **`κ = y(w, w', w) - 2 μ(w)` does not depend on `w`.** -/
theorem ins_rel {g : I3 (OL m k) → K} (hg : g ∈ Y) (w b : Lt m) (hwb : w.1 ≠ b.1) :
    g (.inl w, .inl (pt w), .inl w) - 2 * muG hm g (.inl w) =
      g (.inl b, .inl (pt b), .inl b) - 2 * muG hm g (.inl b) := by
  have hG : ∀ {g : I3 (OL m k) → K}, g ∈ Y → g ∈ Gam := fun hg =>
    ins_gam hYK hg
  have hGm := pres_xR hd hY h2 hwb g hg
  have ncl : ∀ x y : Lt m, x.1 ≠ y.1 → ∀ s, (Sum.inl x : OL m k) ≠ .inl (y.1, s) :=
    fun x y h s e => h (by rw [Sum.inl.injEq] at e; rw [e])
  have h0 : (kr (xR d w b) (xR d w b) (xR d w b) *ᵥ g) (.inl w, .inl (pt b), .inl w) = 0 := by
    rw [(gam_vals (hG hGm) _ _ _).1]
    exact hz2 _ hGm w (pt b) hwb
  have a1 : (Sum.inl w : OL m k) ≠ .inl (pt b) := nL hwb
  have a2 : (Sum.inl (pt b) : OL m k) ≠ .inl w := nL (Ne.symm hwb)
  rw [kr_nested] at h0
  simp only [sum_xR, a1, a2, ite_true, ite_false, sub_zero, zero_sub] at h0
  have e1 : g (.inl w, .inl (pt b), .inl w) = 0 := by
    rw [(gam_vals (hG hg) _ _ _).1]; exact hz2 g hg w (pt b) hwb
  have e2 : g (.inl w, .inl (pt b), .inl b) = muG hm g (.inl w) := by
    rw [(gam_vals (hG hg) _ _ _).2.2.2.2]
    exact ins_pairH hd hY h2 hm hYK hz hz2 hg b (.inl w) (ncl w b hwb)
  have e3 : g (.inl w, .inl (pt w), .inl b) = muG hm g (.inl b) :=
    ins_pairH hd hY h2 hm hYK hz hz2 hg w (.inl b) (ncl b w (Ne.symm hwb))
  have e4 : g (.inl b, .inl (pt b), .inl w) = muG hm g (.inl w) :=
    ins_pairH hd hY h2 hm hYK hz hz2 hg b (.inl w) (ncl w b hwb)
  have e5 : g (.inl b, .inl (pt w), .inl w) = muG hm g (.inl b) := by
    rw [(gam_vals (hG hg) _ _ _).2.2.2.2]; exact e3
  have e6 : g (.inl b, .inl (pt w), .inl b) = 0 := by
    rw [(gam_vals (hG hg) _ _ _).1]; exact hz2 g hg b (pt w) (Ne.symm hwb)
  linear_combination -h0 + e1 + e2 - e3 + e4 - e5 - e6

/-- **The contraction**: `(2m + k + 2) μ(w) + 2κ = 0`. -/
theorem ins_c12 {g : I3 (OL m k) → K} (hg : g ∈ Y) (w : Lt m) :
    (2 * (m : K) + k + 2) * muG hm g (.inl w) +
      2 * (g (.inl w, .inl (pt w), .inl w) - 2 * muG hm g (.inl w)) = 0 := by
  classical
  have hG : ∀ {g : I3 (OL m k) → K}, g ∈ Y → g ∈ Gam := fun hg =>
    ins_gam hYK hg
  have hc := congrFun (LinearMap.mem_ker.1 (hYK hg).2) (.inl w)
  rw [W15Ax.c12_apply, Pi.zero_apply, Fintype.sum_sum_type] at hc
  simp only [gs_inl, gs_inr, ptO_inl, ptO_inr, one_mul] at hc
  rw [Fintype.sum_prod_type] at hc
  simp only [Fintype.sum_bool] at hc
  -- the hyperbolic part
  have hB : ∀ i : Fin m, g (.inl (i, true), .inl (pt (i, true)), .inl w) +
      g (.inl (i, false), .inl (pt (i, false)), .inl w) =
      2 * g (.inl (i, false), .inl (i, true), .inl w) := by
    intro i
    have : pt ((i, true) : Lt m) = (i, false) := rfl
    have h' : pt ((i, false) : Lt m) = (i, true) := rfl
    rw [this, h', (gam_vals (hG hg) _ _ _).2.1]; ring
  simp only [hB] at hc
  rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w.1)] at hc
  have hν : g (.inl (w.1, false), .inl (w.1, true), .inl w) = g (.inl w, .inl (pt w), .inl w) := by
    obtain ⟨i, s⟩ := w
    cases s
    · rfl
    · exact (gam_vals (hG hg) _ _ _).2.1
  have hμ : ∀ i ∈ (Finset.univ.erase w.1 : Finset (Fin m)),
      g (.inl (i, false), .inl (i, true), .inl w) = muG hm g (.inl w) := by
    intro i hi
    have hiw : i ≠ w.1 := Finset.ne_of_mem_erase hi
    exact ins_pairH hd hY h2 hm hYK hz hz2 hg (i, false) (.inl w) fun s e => hiw (by
      rw [Sum.inl.injEq] at e; rw [e])
  rw [Finset.sum_congr rfl hμ, Finset.sum_const, hν] at hc
  -- the anisotropic part
  have hZ : ∀ z : Fin k, d z * g (.inr z, .inr z, .inl w) = muG hm g (.inl w) := by
    intro z
    rw [ins_pairZ hd hY h2 hm hYK hz hz2 hg z (.inl w) (by simp)]
    field_simp [hd z]
  simp only [hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  have hm1 : 1 ≤ m := by omega
  rw [Nat.cast_sub hm1] at hc
  push_cast at hc
  linear_combination hc

/-- **`κ = 0`.** -/
theorem ins_kappa {g : I3 (OL m k) → K} (hg : g ∈ Y) (w : Lt m) :
    g (.inl w, .inl (pt w), .inl w) = 2 * muG hm g (.inl w) := by
  set lam : K := 2 * (m : K) + k + 2
  have kc : ∀ {g : I3 (OL m k) → K}, g ∈ Y → ∀ x y : Lt m,
      g (.inl x, .inl (pt x), .inl x) - 2 * muG hm g (.inl x) =
        g (.inl y, .inl (pt y), .inl y) - 2 * muG hm g (.inl y) := by
    intro g hg x y
    obtain ⟨c, -, hc, -, -⟩ := exists_fresh2 hm [x.1, y.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    rw [ins_rel hd hY h2 hm hYK hz hz2 hg x (c, false) (fun e => hc.1 e.symm),
      ins_rel hd hY h2 hm hYK hz hz2 hg y (c, false) (fun e => hc.2 e.symm)]
  have P4 := fun {g : I3 (OL m k) → K} (hg : g ∈ Y) (x : Lt m) =>
    ins_c12 hd hY h2 hm hYK hz hz2 hg x
  suffices hκ : g (.inl w, .inl (pt w), .inl w) - 2 * muG hm g (.inl w) = 0 by
    linear_combination hκ
  by_cases hlam : lam = 0
  · have := P4 hg w
    rw [show (2 * (m : K) + k + 2) = lam from rfl, hlam, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  · set a : Lt m := (⟨0, by omega⟩, false)
    set b : Lt m := (⟨1, by omega⟩, false)
    set c : Lt m := (⟨2, by omega⟩, false)
    set p : Lt m := (⟨3, by omega⟩, false)
    have hab : a.1 ≠ b.1 := by simp [a, b, Fin.ext_iff]
    have hpa : p.1 ≠ a.1 := by simp [a, p, Fin.ext_iff]
    have hpb : p.1 ≠ b.1 := by simp [b, p, Fin.ext_iff]
    have hpc : p.1 ≠ c.1 := by simp [c, p, Fin.ext_iff]
    have hca : c.1 ≠ a.1 := by simp [a, c, Fin.ext_iff]
    have hcb : c.1 ≠ b.1 := by simp [b, c, Fin.ext_iff]
    have ncl : ∀ x y : Lt m, x.1 ≠ y.1 → ∀ s, (Sum.inl x : OL m k) ≠ .inl (y.1, s) :=
      fun x y h s e => h (by rw [Sum.inl.injEq] at e; rw [e])
    have hGm := pres_xR hd hY h2 hab g hg
    set G := kr (xR d a b) (xR d a b) (xR d a b) *ᵥ g with hGdef
    -- `μ_a(G) = μ_a + μ_b` and `μ_c(G) = μ_c`
    have hGa : muG hm G (.inl a) = muG hm g (.inl a) + muG hm g (.inl b) := by
      rw [← ins_pairH hd hY h2 hm hYK hz hz2 hGm p (.inl a) (ncl a p (Ne.symm hpa)), hGdef,
        kr_eval3 (rowId_xR (nL hpa) (nL (b := pt b) hpb))
          (rowId_xR (nL (a := pt p) hpa) (nL (a := pt p) (b := pt b) hpb)), sum_xR]
      have a1 : (Sum.inl a : OL m k) ≠ .inl (pt b) := nL hab
      simp only [a1, ite_true, ite_false, sub_zero]
      rw [ins_pairH hd hY h2 hm hYK hz hz2 hg p (.inl a) (ncl a p (Ne.symm hpa)),
        ins_pairH hd hY h2 hm hYK hz hz2 hg p (.inl b) (ncl b p (Ne.symm hpb))]
    have hGc : muG hm G (.inl c) = muG hm g (.inl c) := by
      rw [← ins_pairH hd hY h2 hm hYK hz hz2 hGm p (.inl c) (ncl c p (Ne.symm hpc)), hGdef,
        kr_eval0 (rowId_xR (nL hpa) (nL (b := pt b) hpb))
          (rowId_xR (nL (a := pt p) hpa) (nL (a := pt p) (b := pt b) hpb))
          (rowId_xR (nL hca) (nL (b := pt b) hcb)),
        ins_pairH hd hY h2 hm hYK hz hz2 hg p (.inl c) (ncl c p (Ne.symm hpc))]
    have q1 := P4 hg a
    have q2 := P4 hg b
    have q3 := P4 hg c
    have q4 := P4 hGm a
    have q5 := P4 hGm c
    have k1 := kc hg a b
    have k2 := kc hg a c
    have k3 := kc hGm a c
    have k4 := kc hg a w
    change lam * _ + _ = 0 at q1 q2 q3 q4 q5
    rw [hGa] at q4
    rw [hGc] at q5
    rw [hGa, hGc] at k3
    -- `μ_a = μ_b = μ_c` and `μ_a + μ_b = μ_c`
    have r1 : lam * (muG hm g (.inl a) - muG hm g (.inl b)) = 0 := by
      linear_combination q1 - q2 - 2 * k1
    have r2 : lam * (muG hm g (.inl a) - muG hm g (.inl c)) = 0 := by
      linear_combination q1 - q3 - 2 * k2
    have r3 : lam * (muG hm g (.inl a) + muG hm g (.inl b) - muG hm g (.inl c)) = 0 := by
      linear_combination q4 - q5 - 2 * k3
    have s1 := (mul_eq_zero.1 r1).resolve_left hlam
    have s2 := (mul_eq_zero.1 r2).resolve_left hlam
    have s3 := (mul_eq_zero.1 r3).resolve_left hlam
    have hμ : muG hm g (.inl a) = 0 := by linear_combination s1 + s3 - s2
    have hκa : g (.inl a, .inl (pt a), .inl a) - 2 * muG hm g (.inl a) = 0 := by
      rw [hμ, mul_zero, zero_add] at q1
      have := (mul_eq_zero.1 q1).resolve_left h2
      rw [hμ]; exact this
    rw [← k4]; exact hκa

/-- **The insertion case**: an `Ω`-invariant `Y ≤ KG` without values at three hyperbolic
letters without partners lies in the image of `insG` (`3 = 0`, nine hyperbolic classes). -/
theorem ins_caseG (h3 : (3 : K) = 0) : ∀ y ∈ Y, y ∈ LinearMap.range (insG d : (OL m k → K) →ₗ[K] _) := by
  intro g hg
  have hm2 : 2 ≤ m := by omega
  have hG : ∀ {g : I3 (OL m k) → K}, g ∈ Y → g ∈ Gam := fun hg =>
    ins_gam hYK hg
  refine ⟨muG hm g, ?_⟩
  set μ := muG hm g
  have hgs := gam_vals (hG hg)
  funext ⟨x, y, z⟩
  by_cases hdiag : x = y ∧ y = z
  · obtain ⟨rfl, rfl⟩ := hdiag
    rw [insG_apply, mem_ker_diagL.1 (hYK hg).1.2]
    linear_combination (Hm d x x * μ x) * h3
  refine triple_cases_rep (fun x y z => insG d μ (x, y, z) = g (x, y, z))
    (fun x y z h => by rw [insG_12, h, (hgs _ _ _).2.1])
    (fun x y z h => by rw [insG_23, h, (hgs _ _ _).1]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y z hdiag
  · intro a b c hab hac hbc
    rw [hz g hg a b c hab hac hbc, insG_apply]
    simp [Hm_ll, ne_pt_of_fst_ne (Ne.symm hab), ne_pt_of_fst_ne (Ne.symm hac),
      ne_pt_of_fst_ne (Ne.symm hbc)]
  · intro a b hab
    rw [hz2 g hg a b hab, insG_apply]
    simp [Hm_ll, ne_pt_of_fst_ne (Ne.symm hab), ne_pt]
  · intro a b hab z
    rw [ins_one hd hY h2 hm hz hz2 hg a b (Or.inl hab) z, insG_apply]
    simp [Hm_ll, Hm_lr, ne_pt_of_fst_ne (Ne.symm hab)]
  · intro a z
    rw [ins_one hd hY h2 hm hz hz2 hg a a (Or.inr rfl) z, insG_apply]
    simp [Hm_ll, Hm_lr, ne_pt]
  · intro a w hw
    rw [ins_pairH hd hY h2 hm hYK hz hz2 hg a w hw, insG_apply,
      Hm_ne (x := .inl a) (y := w) (hw (pt a).2),
      Hm_ne (x := .inl (pt a)) (y := w) (by rw [ptO_inl, pt_pt]; exact hw a.2)]
    simp [Hm_ll]
    rfl
  · intro a
    rw [← (hgs _ _ _).1, ins_kappa hd hY h2 hm hYK hz hz2 hg a, insG_apply]
    simp [Hm_ll, ne_pt]
    ring
  · intro a w z hwz
    rw [ins_two hd hY h2 hm hYK hz hz2 hg a w z hwz, insG_apply]
    simp [Hm_lr, Hm_rr, Ne.symm hwz]
  · intro z w hw
    rw [ins_pairZ hd hY h2 hm hYK hz hz2 hg z w hw, insG_apply,
      Hm_ne (x := .inr z) (y := w) hw]
    simp [Hm_rr]
    left; rfl
  · intro u w z huw huz hwz
    rw [ins_three hd hY h2 hm hYK hz hz2 hg u w z huw huz hwz, insG_apply]
    simp [Hm_rr, Ne.symm huw, Ne.symm huz, Ne.symm hwz]

end Ins

end GroupIso.W20Ax
