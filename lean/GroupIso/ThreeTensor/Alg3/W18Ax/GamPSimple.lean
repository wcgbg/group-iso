import GroupIso.ThreeTensor.Alg3.W18Ax.AltSimple

/-!
# Simplicity of `Γ³V` modulo the Frobenius twist for the symplectic cube in characteristic three

`gamP_simple`: for `Sp_{2m}(K)` (`m ≥ 3`) over a field with `3 = 0`, the invariant tensors with zero
diagonal `GamP` (the kernel of the diagonal `Γ³V → V^{[1]}`) are a simple module. This is the type
`ω₁ + ω₂` of `cubic:detection` ("In `Γ³V`, the multiplicities at `b, c` are both one. The
weight `b` forces `ω₁+ω₂`; its one-dimensional Levi middle weight exhausts weight `c`. Thus `Γ³V`
has exactly that type outside the quadratic list") for the symplectic groups, proved without
weights:

* `conc_sym`: a nonzero invariant subspace contains a basic symmetric tensor at three letters of
  distinct classes (three long root elements; for values at two classes one or two short root
  elements first, using `2 ≠ 0`; for values at one class one more short root element);
* `allSym`: signed permutations and three more root-element computations give every basic
  symmetric tensor `symT e_x e_y e_z`;
* `gamP_le_span`: these span `GamP`, through a preimage under `cyc` in `Tp`.
-/

namespace GroupIso.W18Ax

open GroupIso.W14Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Root elements at special triples -/

theorem kr_xS_eval_B {c a d : Lt m} (hca : c.1 ≠ a.1) (hcd : c.1 ≠ d.1) (had : a.1 ≠ d.1)
    (y : I3 (Lt m) → K) :
    (kr (xS c a) (xS c a) (xS c a) *ᵥ y) (c, a, d) = y (c, a, d) + y (a, a, d) := by
  have h1 : d ≠ c := ne_of_cls (Ne.symm hcd)
  have h2 : d ≠ pt a := ne_of_cls (Ne.symm had)
  have h3 : a ≠ c := ne_of_cls (Ne.symm hca)
  have h4 : a ≠ pt a := ne_pt a
  have h5 : c ≠ pt a := ne_of_cls hca
  rw [kr_xS_apply]
  simp only [sum_one_add_rv, h1, h2, h3, h4, h5, ite_true, ite_false]
  ring

theorem kr_xS_eval_D {c a : Lt m} (hca : c.1 ≠ a.1) (y : I3 (Lt m) → K) :
    (kr (xS c a) (xS c a) (xS c a) *ᵥ y) (c, a, pt a) =
      y (c, a, pt a) - sg c * sg a * y (c, a, pt c) +
        (y (a, a, pt a) - sg c * sg a * y (a, a, pt c)) := by
  have h3 : a ≠ c := ne_of_cls (Ne.symm hca)
  have h4 : a ≠ pt a := ne_pt a
  have h5 : c ≠ pt a := ne_of_cls hca
  have h6 : pt a ≠ c := ne_of_cls (Ne.symm hca)
  rw [kr_xS_apply]
  simp only [sum_one_add_rv, h3, h4, h5, h6, ite_true, ite_false]
  ring

/-! ## Concentrating on a basic symmetric tensor -/

/-- A value at three letters of distinct classes gives a basic symmetric tensor. -/
theorem conc_symA {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hYG : Y ≤ Gam)
    {y : I3 (Lt m) → K} (hy : y ∈ Y) {a b c : Lt m} (hD : DistC a b c) (hv : y (a, b, c) ≠ 0) :
    symT (ev (pt a) : Lt m → K) (ev (pt b)) (ev (pt c)) ∈ Y := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := hD
  obtain ⟨g, hgY, v₁, v₂, v₃, hval⟩ := lowerL3 hY (c₁ := pt a) (c₂ := pt b) (c₃ := pt c)
    h₁₂ h₁₃ h₂₃ hy
  rw [pt_pt, pt_pt, pt_pt] at hval
  have he := sym_eq_of_supportL (ne_of_cls (a := pt a) (b := pt b) h₁₂)
    (ne_of_cls (a := pt a) (b := pt c) h₁₃) (ne_of_cls (a := pt b) (b := pt c) h₂₃) (hYG hgY)
    v₁ v₂ v₃
  rw [hval] at he
  rw [he] at hgY
  exact mem_of_smul_memL hv hgY

/-- `HasD Y`: some vector of `Y` has a nonzero value at three letters of distinct classes. -/
def HasD (Y : Submodule K (I3 (Lt m) → K)) : Prop :=
  ∃ y ∈ Y, ∃ a b c, DistC a b c ∧ y (a, b, c) ≠ 0

theorem hasD_of_B (hm : 3 ≤ m) {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y)
    {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m} (had : a.1 ≠ d.1) (hv : y (a, a, d) ≠ 0) :
    HasD Y := by
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 d.1
  set c : Lt m := (k, false)
  have hca : c.1 ≠ a.1 := hk1
  have hcd : c.1 ≠ d.1 := hk2
  refine ⟨_, Y.sub_mem (hY _ (isSp_xS hca) y hy) hy, c, a, d, ⟨hca, hcd, had⟩, ?_⟩
  rw [Pi.sub_apply, kr_xS_eval_B hca hcd had]
  simpa using hv

theorem hasD_of_C (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) (hYG : Y ≤ Gam) {y : I3 (Lt m) → K} (hy : y ∈ Y) {a d : Lt m}
    (had : a.1 ≠ d.1) (hv : y (a, pt a, d) ≠ 0) : HasD Y := by
  by_cases hD : HasD Y
  · exact hD
  have h0 : ∀ z ∈ Y, ∀ a b c, DistC a b c → z (a, b, c) = 0 := fun z hz a b c hD' =>
    by_contra fun hne => hD ⟨z, hz, a, b, c, hD', hne⟩
  exfalso
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 d.1
  set c : Lt m := (k, false)
  have hca : c.1 ≠ a.1 := hk1
  have hcd : c.1 ≠ d.1 := hk2
  have hca' : (pt c).1 ≠ a.1 := hk1
  have hcd' : (pt c).1 ≠ d.1 := hk2
  have e1 := h0 _ (Y.sub_mem (hY _ (isSp_xS hca) y hy) hy) c (pt a) d ⟨hca, hcd, had⟩
  have e2 := h0 _ (Y.sub_mem (hY _ (isSp_xS hca') y hy) hy) (pt c) (pt a) d ⟨hca', hcd', had⟩
  rw [Pi.sub_apply, kr_xS_eval_a hca hcd had] at e1
  rw [Pi.sub_apply, kr_xS_eval_a hca' hcd' had] at e2
  rw [h0 y hy a (pt c) d ⟨Ne.symm hca, had, hcd⟩] at e1
  rw [h0 y hy a (pt (pt c)) d ⟨Ne.symm hca, had, hcd⟩] at e2
  rw [pt_pt, sg_pt] at e2
  have hs : y (pt c, c, d) = y (c, pt c, d) := (gam_vals (hYG hy) c (pt c) d).2.1
  rw [hs] at e2
  apply hv
  have : (2 : K) * y (a, pt a, d) = 0 := by linear_combination e1 + e2
  exact (mul_eq_zero.1 this).resolve_left h2

theorem hasD_of_E (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) (hYG : Y ≤ Gam) {y : I3 (Lt m) → K} (hy : y ∈ Y)
    (hB : ∀ a d, a.1 ≠ d.1 → y (a, a, d) = 0) (hC : ∀ a d, a.1 ≠ d.1 → y (a, pt a, d) = 0)
    {a : Lt m} (hv : y (a, a, pt a) ≠ 0) : HasD Y := by
  obtain ⟨k, hk⟩ := exists_other_cls (by omega : 2 ≤ m) a.1
  set c : Lt m := (k, false)
  have hca : c.1 ≠ a.1 := hk
  set y' := kr (xS c a) (xS c a) (xS c a) *ᵥ y - y
  have hy' : y' ∈ Y := Y.sub_mem (hY _ (isSp_xS hca) y hy) hy
  have hv' : y' (a, pt a, c) ≠ 0 := by
    rw [(gam_vals (hYG hy') c a (pt a)).2.2.1]
    simp only [y', Pi.sub_apply, kr_xS_eval_D hca]
    have z1 : y (c, a, pt c) = 0 := by
      rw [(gam_vals (hYG hy) c (pt c) a).1]; exact hC c a hca
    have z2 : y (a, a, pt c) = 0 := hB a (pt c) (Ne.symm hca)
    rw [z1, z2]
    simpa using hv
  exact hasD_of_C hm h2 hY hYG hy' (Ne.symm hca) hv'

/-- A symmetric tensor with zero diagonal vanishing at the triples of the four special shapes is
zero. -/
theorem gam_zero_of {h : I3 (Lt m) → K} (hG : h ∈ Gam) (hdiag : ∀ a, h (a, a, a) = 0)
    (hD : ∀ a b c, DistC a b c → h (a, b, c) = 0) (hB : ∀ a d, a.1 ≠ d.1 → h (a, a, d) = 0)
    (hC : ∀ a d, a.1 ≠ d.1 → h (a, pt a, d) = 0) (hE : ∀ a, h (a, a, pt a) = 0) : h = 0 := by
  funext ⟨x, y, z⟩
  rw [Pi.zero_apply]
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with e | e
    · rw [← e]
      by_cases hz : z.1 = x.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2]; exact hdiag x
        · rw [e2]; exact hE x
      · exact hB x z (Ne.symm hz)
    · rw [e]
      by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, (gam_vals hG y y (pt y)).2.2.2.1]; exact hE y
        · rw [e2, (gam_vals hG (pt y) (pt y) y).1]
          have := hE (pt y)
          rwa [pt_pt] at this
      · have := hC (pt y) z (fun e' => hz (e'.symm.trans rfl))
        rwa [pt_pt] at this
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with e | e
      · have hzy : z.1 ≠ y.1 := e ▸ hxy
        rw [e, (gam_vals hG z z y).1]; exact hB z y hzy
      · have hzy : (pt z).1 ≠ y.1 := e ▸ hxy
        rw [e, (gam_vals hG (pt z) z y).1]
        have := hC (pt z) y hzy
        rwa [pt_pt] at this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with e | e
        · have hzx : z.1 ≠ x.1 := fun h' => hxz (h'.symm.trans (congrArg Prod.fst e).symm |>.symm
            |>.symm.trans (by rw [e]))
          rw [e, (gam_vals hG z z x).2.2.2.1]; exact hB z x hzx
        · have hzx : (pt z).1 ≠ x.1 := fun h' => hxz (h'.symm.trans rfl)
          rw [e, (gam_vals hG (pt z) z x).2.2.2.1]
          have := hC (pt z) x hzx
          rwa [pt_pt] at this
      · exact hD x y z ⟨hxy, hxz, hyz⟩

/-- **A nonzero invariant subspace of `GamP` contains a basic symmetric tensor at three letters of
distinct classes.** -/
theorem conc_sym (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) (hYG : Y ≤ GamP) {y : I3 (Lt m) → K} (hy : y ∈ Y) (hne : y ≠ 0) :
    ∃ a b c, DistC a b c ∧ symT (ev a : Lt m → K) (ev b) (ev c) ∈ Y := by
  have hYG' : Y ≤ Gam := hYG.trans inf_le_left
  suffices hD : HasD Y by
    obtain ⟨z, hz, a, b, c, hDc, hv⟩ := hD
    exact ⟨pt a, pt b, pt c, distC_pt hDc, conc_symA hY hYG' hz hDc hv⟩
  by_contra hD
  have h0 : ∀ a b c, DistC a b c → y (a, b, c) = 0 := fun a b c hD' =>
    by_contra fun hv => hD ⟨y, hy, a, b, c, hD', hv⟩
  have hB : ∀ a d, a.1 ≠ d.1 → y (a, a, d) = 0 := fun a d had =>
    by_contra fun hv => hD (hasD_of_B hm hY hy had hv)
  have hC : ∀ a d, a.1 ≠ d.1 → y (a, pt a, d) = 0 := fun a d had =>
    by_contra fun hv => hD (hasD_of_C hm h2 hY hYG' hy had hv)
  have hE : ∀ a, y (a, a, pt a) = 0 := fun a =>
    by_contra fun hv => hD (hasD_of_E hm h2 hY hYG' hy hB hC hv)
  exact hne (gam_zero_of (hYG' hy) (fun a => mem_ker_diagL.1 (hYG hy).2 a) h0 hB hC hE)


/-! ## Generation -/

section Gen

variable {Y : Submodule K (I3 (Lt m) → K)}

theorem gen_aad (hm : 3 ≤ m) (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → symT (ev a : Lt m → K) (ev b) (ev c) ∈ Y)
    {a d : Lt m} (had : a.1 ≠ d.1) : symT (ev a : Lt m → K) (ev a) (ev d) ∈ Y := by
  obtain ⟨k, hk1, hk2⟩ := exists_third_cls hm a.1 d.1
  set b : Lt m := (k, false)
  have hab : a.1 ≠ b.1 := Ne.symm hk1
  have hdb : d.1 ≠ b.1 := Ne.symm hk2
  have h1 := hY _ (isSp_xS hab) _ (hall a b d ⟨hab, had, Ne.symm hdb⟩)
  rw [kr_symT, xS_ev_other (ne_of_cls hab) (ne_pt a), xS_ev_a hab,
    xS_ev_other (ne_of_cls hdb) (ne_of_cls (Ne.symm had)), symT_add2] at h1
  have := Y.sub_mem h1 (hall a b d ⟨hab, had, Ne.symm hdb⟩)
  rwa [add_sub_cancel_left] at this

theorem gen_apd (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → symT (ev a : Lt m → K) (ev b) (ev c) ∈ Y)
    {a d : Lt m} (had : a.1 ≠ d.1) : symT (ev a : Lt m → K) (ev (pt a)) (ev d) ∈ Y := by
  have h1 := hY _ (isSp_yL (pt a)) _ (gen_aad hm hY hall had)
  have hd : d ≠ pt (pt a) := by rw [pt_pt]; exact ne_of_cls (Ne.symm had)
  have hy : (yL (pt a) : Matrix (Lt m) (Lt m) K) *ᵥ ev a = ev a + ev (pt a) := by
    have := yL_ev_pt (K := K) (pt a)
    rwa [pt_pt] at this
  rw [kr_symT, hy, yL_ev_other hd] at h1
  rw [symT_add1, symT_add2, symT_add2, symT_swap12 (ev (pt a))] at h1
  have h3 := gen_aad hm hY hall (a := pt a) (d := d) had
  have h4 : (2 : K) • symT (ev a : Lt m → K) (ev (pt a)) (ev d) ∈ Y := by
    have := Y.sub_mem (Y.sub_mem h1 (gen_aad hm hY hall had)) h3
    convert this using 1
    rw [symT_swap12 (ev (pt a)) (ev a) (ev d), two_smul]; abel
  exact mem_of_smul_memL h2 h4

theorem gen_aapa (hm : 3 ≤ m) (h2 : (2 : K) ≠ 0) (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → symT (ev a : Lt m → K) (ev b) (ev c) ∈ Y)
    (a : Lt m) : symT (ev a : Lt m → K) (ev a) (ev (pt a)) ∈ Y := by
  obtain ⟨k, hk⟩ := exists_other_cls (by omega : 2 ≤ m) a.1
  set d : Lt m := (k, false)
  have had : a.1 ≠ d.1 := Ne.symm hk
  have hS : symT (ev d : Lt m → K) (ev a) (ev (pt a)) ∈ Y := by
    rw [symT_swap13, symT_swap12]; exact gen_apd hm h2 hY hall had
  have h1 := hY _ (isSp_xS had) _ hS
  rw [kr_symT, xS_ev_a had, xS_ev_other (ne_of_cls had) (ne_pt a), xS_ev_pta had] at h1
  rw [symT_add1, sub_eq_add_neg, ← neg_smul, symT_add3, symT_add3, symT_smul3,
    symT_smul3] at h1
  have e1 : symT (ev d : Lt m → K) (ev a) (ev (pt d)) ∈ Y := by
    rw [symT_swap23]; exact gen_apd hm h2 hY hall (Ne.symm had)
  have e2 : symT (ev a : Lt m → K) (ev a) (ev (pt d)) ∈ Y := gen_aad hm hY hall had
  have := Y.sub_mem (Y.sub_mem (Y.sub_mem h1 hS) (Y.smul_mem (-(sg a * sg d)) e1))
    (Y.smul_mem (-(sg a * sg d)) e2)
  convert this using 1
  abel

theorem symT_triple (u : Lt m → K) : symT u u u = (6 : K) • t3 u u u := by
  simp only [symT]
  module

/-- **Every basic symmetric tensor** (`3 = 0`, `m ≥ 3`). -/
theorem allSym (hm : 3 ≤ m) (h3 : (3 : K) = 0) (hY : SpInv Y)
    (hall : ∀ a b c, DistC a b c → symT (ev a : Lt m → K) (ev b) (ev c) ∈ Y) (x y z : Lt m) :
    symT (ev x : Lt m → K) (ev y) (ev z) ∈ Y := by
  have h2 := two_ne_zero_of3 h3
  have h6 : (6 : K) = 0 := by linear_combination 2 * h3
  by_cases hxy : x.1 = y.1
  · rcases eq_or_eq_pt hxy with e | e
    · rw [← e]
      by_cases hz : z.1 = x.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, symT_triple, h6, zero_smul]; exact Y.zero_mem
        · rw [e2]; exact gen_aapa hm h2 hY hall x
      · exact gen_aad hm hY hall (Ne.symm hz)
    · rw [e]
      by_cases hz : z.1 = y.1
      · rcases eq_or_eq_pt hz with e2 | e2
        · rw [e2, symT_swap13]; exact gen_aapa hm h2 hY hall y
        · rw [e2, symT_swap23]
          have := gen_aapa hm h2 hY hall (pt y)
          rwa [pt_pt] at this
      · have := gen_apd hm h2 hY hall (a := pt y) (d := z) (fun e' => hz (e'.symm.trans rfl))
        rwa [pt_pt] at this
  · by_cases hxz : x.1 = z.1
    · rcases eq_or_eq_pt hxz with e | e
      · have hzy : z.1 ≠ y.1 := e ▸ hxy
        rw [e, symT_swap23]; exact gen_aad hm hY hall hzy
      · have hzy : (pt z).1 ≠ y.1 := e ▸ hxy
        rw [e, symT_swap23]
        have := gen_apd hm h2 hY hall hzy
        rwa [pt_pt] at this
    · by_cases hyz : y.1 = z.1
      · rcases eq_or_eq_pt hyz with e | e
        · rw [e, symT_swap13]; exact gen_aad hm hY hall (fun h' => hxz h'.symm)
        · rw [e, symT_swap13]; exact gen_apd hm h2 hY hall (fun h' => hxz h'.symm)
      · exact hall x y z ⟨hxy, hxz, hyz⟩

end Gen

/-! ## `GamP` is spanned by the basic symmetric tensors -/

theorem rk_eq_iff {x y : Lt m} : rk x = rk y ↔ x = y := ⟨rk_inj, fun h => h ▸ rfl⟩

/-- The weights of a preimage under `cyc`. -/
def wQ (ι : I3 (Lt m)) : K :=
  if ι.2.1 = ι.2.2 then (if ι.1 = ι.2.1 then 0 else 1)
  else (if rk ι.1 < rk ι.2.1 ∧ rk ι.1 < rk ι.2.2 then 1 else 0)

theorem wQ_sw (i j k : Lt m) : (wQ (i, k, j) : K) = wQ (i, j, k) := by
  unfold wQ
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [hjk, show ¬k = j from Ne.symm hjk, ↓reduceIte, and_comm]

/-- **An invariant tensor with zero diagonal is `cyc` of a tensor in `Tp`.** -/
theorem gamP_cyc {f : I3 (Lt m) → K} (hf : f ∈ GamP) :
    ∃ g ∈ (Tp : Submodule K (I3 (Lt m) → K)), cyc g = f := by
  have hf' := mem_Gam.1 hf.1
  have hd := mem_ker_diagL.1 hf.2
  refine ⟨fun ι => wQ ι * f ι, mem_Tp.2 fun i j k => ?_, ?_⟩
  · rw [hf'.1 i j k, wQ_sw]
  · funext ⟨i, j, k⟩
    simp only [cyc_apply]
    have e2 : f (k, i, j) = f (i, j, k) := hf'.2 i j k
    have e3 : f (j, k, i) = f (i, j, k) := (hf'.2 j k i).symm
    rw [e2, e3]
    by_cases hall : i = j ∧ j = k
    · obtain ⟨rfl, rfl⟩ := hall
      rw [hd]; ring
    unfold wQ
    have hne : ¬(rk i = rk j ∧ rk j = rk k) := fun h =>
      hall ⟨rk_inj h.1, rk_inj h.2⟩
    simp only [← rk_eq_iff]
    split_ifs <;> first | omega | ring1

theorem sw_t3 {L : Type*} [Fintype L] [DecidableEq L] (u v w : L → K) :
    sw (t3 u v w) = t3 u w v := by
  funext ⟨i, j, k⟩
  simp only [sw_apply, t3_apply]
  ring

theorem cyc_t3_pair {L : Type*} [Fintype L] [DecidableEq L] (u v w : L → K) :
    cyc (t3 u v w + t3 u w v) = symT u v w := by
  funext ⟨i, j, k⟩
  simp only [cyc_apply, Pi.add_apply, t3_apply, symT]
  ring

theorem sum_t3_ev {L : Type*} [Fintype L] [DecidableEq L] (g : I3 L → K) :
    ∑ ι, g ι • t3 (ev ι.1 : L → K) (ev ι.2.1) (ev ι.2.2) = g := by
  conv_rhs => rw [← Finset.univ_sum_single g]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ => ?_
  rw [← bv_eq_t3]
  funext ⟨i, j, k⟩
  simp only [Pi.smul_apply, smul_eq_mul, bv, Pi.single_apply]
  split_ifs <;> simp

/-- **`GamP` is spanned by the basic symmetric tensors** (`2 ≠ 0`). -/
theorem gamP_le_span (h2 : (2 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hall : ∀ x y z, symT (ev x : Lt m → K) (ev y) (ev z) ∈ Y) :
    (GamP : Submodule K (I3 (Lt m) → K)) ≤ Y := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := gamP_cyc hf
  have hsw : sw g = g := by
    funext ⟨i, j, k⟩
    exact (mem_Tp.1 hg) i j k
  have e1 : ∑ ι, g ι • t3 (ev ι.1 : Lt m → K) (ev ι.2.2) (ev ι.2.1) = g := by
    conv_rhs => rw [← hsw, ← sum_t3_ev g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [map_smul, sw_t3]
  have key : (2 : K) • cyc g =
      ∑ ι, g ι • symT (ev ι.1 : Lt m → K) (ev ι.2.1) (ev ι.2.2) := by
    have : (2 : K) • g = ∑ ι, g ι • (t3 (ev ι.1 : Lt m → K) (ev ι.2.1) (ev ι.2.2) +
        t3 (ev ι.1) (ev ι.2.2) (ev ι.2.1)) := by
      simp only [smul_add, Finset.sum_add_distrib, sum_t3_ev, e1, two_smul]
    rw [← map_smul, this, map_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [map_smul, cyc_t3_pair]
  have hmem : (2 : K) • cyc g ∈ Y := by
    rw [key]
    exact Y.sum_mem fun ι _ => Y.smul_mem _ (hall _ _ _)
  exact mem_of_smul_memL h2 hmem

/-- **`GamP` is simple** for `Sp_{2m}(K)`, `m ≥ 3`, `3 = 0` (the type `ω₁ + ω₂` of `cubic:detection`). -/
theorem gamP_simple (hm : 3 ≤ m) (h3 : (3 : K) = 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) (hYG : Y ≤ GamP) : Y = ⊥ ∨ Y = GamP := by
  by_cases hb : Y = ⊥
  · exact Or.inl hb
  right
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have h2 := two_ne_zero_of3 h3
  obtain ⟨a, b, c, hD, hs⟩ := conc_sym hm h2 hY hYG hy hne
  have hall : ∀ a' b' c', DistC a' b' c' → symT (ev a' : Lt m → K) (ev b') (ev c') ∈ Y :=
    fun a' b' c' hD' => weyl_symT hY hD.1 hD.2.1 hD.2.2 hD'.1 hD'.2.1 hD'.2.2 hs
  exact le_antisymm hYG (gamP_le_span h2 (allSym hm h3 hY hall))

end GroupIso.W18Ax
