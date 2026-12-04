import GroupIso.ThreeTensor.Alg3.W22Ax.KAGen

/-!
# `KA / AA` is simple for `SU(σ, Hs ι)`

`ka_simple`: in the standard unitary coordinates of `W22Ax/Std.lean`, a subspace `Y` of the mixed
product `V ⊗ V ⊗ V^*` with `AA ≤ Y ≤ KA` (`GroupIso.W17Ax.KA`: alternating in the natural positions
with zero contraction; `AA`: its intersection with the insertion of `V`) invariant under
`SU(σ, Hs ι)` is `AA` or `KA`. This is the composition type `ω₂ + ω_{n-1}` of `cubic:highest-weight-setup`,
the only type outside the quadratic list for `p = 2` (`cubic:mixed-powers`) and the alternating
summand of `cubic:mixed-powers` for odd `p`, for the special unitary groups over every finite
field (in particular `F_4` and `F_9`). Proof (as `GroupIso.W17Ax.simpleA` for `SL_n(K)`, with root
elements of `SU`):

* if some vector of `Y` has a nonzero value at three distinct letters, `Y` contains a basic tensor
  of three distinct classes (`conc_mixed`), hence all basic tensors with distinct letters
  (`gen_allM`) and the differences `e_i ∧ e_k ⊗ e_k^* - e_i ∧ e_j ⊗ e_j^*` (`delta_all`, by a short
  root element and by a root element through the anisotropic letter), which generate `KA`
  (`genKA`);
* otherwise the values `y(i, m, m)` do not depend on `m` (`const_all`), so `Y ≤ AA`.

All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax
  Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## Chaining a relation through fresh letters -/

section Chain

variable {ι : Fin n → Fin n} (hι : Function.Involutive ι)
  (hfix : ∀ z w, ι z = z → ι w = w → z = w) (hn : 64 ≤ n) (i : Fin n)
  (R : Fin n → Fin n → Prop) (hrefl : ∀ m, R m m) (hsymm : ∀ m e, R m e → R e m)
  (htrans : ∀ m e f, R m e → R e f → R m f)
include hι hfix hn hrefl hsymm htrans

theorem chain_hyp (hH : ∀ m e, ι m ≠ m → ι e ≠ e → m ≠ e → m ≠ ι e → i ≠ m → i ≠ e → R m e) :
    ∀ m e, ι m ≠ m → ι e ≠ e → m ≠ i → e ≠ i → R m e := by
  obtain ⟨d, hd, l1, i1⟩ := exists_fresh hι hfix [i] (by simp; omega)
  obtain ⟨d', hd', l2, i2⟩ := exists_fresh hι hfix [i, d] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1 l2 i2
  obtain ⟨_, _⟩ := l2
  obtain ⟨_, _⟩ := i2
  have toD : ∀ m, ι m ≠ m → m ≠ i → R m d := by
    intro m hm hmi
    by_cases e1 : m = d
    · rw [e1]; exact hrefl d
    by_cases e2 : m = ι d
    · subst e2
      exact htrans _ d' _ (hH _ _ hm hd' (by w22neq hι) (by w22neq hι) (by w22neq hι)
        (by w22neq hι)) (hH _ _ hd' hd (by w22neq hι) (by w22neq hι) (by w22neq hι) (by w22neq hι))
    exact hH m d hm hd e1 e2 (Ne.symm hmi) (by w22neq hι)
  intro m e hm he hmi hei
  exact htrans _ d _ (toD m hm hmi) (hsymm _ _ (toD e he hei))

theorem chain_all (hH : ∀ m e, ι m ≠ m → ι e ≠ e → m ≠ e → m ≠ ι e → i ≠ m → i ≠ e → R m e)
    (hZ : (∀ m e, ι m ≠ m → ι e ≠ e → m ≠ i → e ≠ i → R m e) →
      ∀ m, ι m = m → m ≠ i → ∃ e, ι e ≠ e ∧ e ≠ i ∧ R m e) :
    ∀ m e, m ≠ i → e ≠ i → R m e := by
  have hh := chain_hyp hι hfix hn i R hrefl hsymm htrans hH
  have toH : ∀ m, m ≠ i → ∃ e, ι e ≠ e ∧ e ≠ i ∧ R m e := by
    intro m hmi
    by_cases hm : ι m = m
    · exact hZ hh m hm hmi
    · exact ⟨m, hm, hmi, hrefl m⟩
  intro m e hmi hei
  obtain ⟨m', hm', hm'i, h1⟩ := toH m hmi
  obtain ⟨e', he', he'i, h2⟩ := toH e hei
  exact htrans _ _ _ h1 (htrans _ _ _ (hh m' e' hm' he' hm'i he'i) (hsymm _ _ h2))

end Chain

/-! ## The differences -/

section Delta

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
  (hb : ∀ p q r : Fin n, p ≠ q → r ≠ p → r ≠ q → bt (ev p : Fin n → K) (ev q) (ev r) ∈ Y)
include hσ hι hY hb

theorem delta1 {i j k : Fin n} (hj : ι j ≠ j) (hk : ι k ≠ k) (hkj : k ≠ j) (hkj' : k ≠ ι j)
    (hij : i ≠ j) (hik : i ≠ k) (hik' : i ≠ ι k) :
    bt (ev i : Fin n → K) (ev k) (ev k) - bt (ev i) (ev j) (ev j) ∈ Y := by
  have hx := hY _ (ug_xS hσ hι (1 : K) hk hj hkj.symm) _ (hb i j k hij (Ne.symm hik) hkj)
  rw [kr_bt, dl_xS hι hσ, xS_ev, xS_ev, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
    single_mulVec_ev, single_mulVec_ev] at hx
  have e1 : (i = j) = False := eq_false hij
  have e2 : (i = ι k) = False := eq_false hik'
  have e3 : (j = ι k) = False := eq_false (by w22neq hι)
  have e4 : (k = ι j) = False := eq_false hkj'
  simp only [e1, e2, e3, e4, ↓reduceIte, one_smul] at hx
  have := Y.add_mem (Y.sub_mem hx (hb i j k hij (Ne.symm hik) hkj))
    (hb i k j hik (Ne.symm hij) (Ne.symm hkj))
  convert this using 1
  simp only [bt, t3_add_left, t3_add_mid, t3_add_right, t3_sub_right,
    t3_zero_right, add_zero, sub_zero]
  module

include hσ1 in
theorem delta_z {i k z : Fin n} (hk : ι k ≠ k) (hz : ι z = z) (hik : i ≠ k) (hik' : i ≠ ι k)
    (hiz : i ≠ z) : bt (ev i : Fin n → K) (ev z) (ev z) - bt (ev i) (ev (ι k)) (ev (ι k)) ∈ Y := by
  have hkz : k ≠ z := fun e => hk (by rw [e, hz])
  have hikz : ι k ≠ z := fun e => hk (by
    have h1 : k = z := by rw [← hι k, e, hz]
    rw [e, h1])
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hb1 := hb i (ι k) z hik' (Ne.symm hiz) (Ne.symm hikz)
  have hx := hY _ (ug_xZ hσ hι ha₀ hk hz) _ hb1
  rw [kr_bt, dl_xZ hι hσ _ _ _ _ hz, xZ_ev, xZ_ev, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec, Matrix.sub_mulVec, single_mulVec_ev, single_mulVec_ev,
    single_mulVec_ev] at hx
  have e1 : (i = ι k) = False := eq_false hik'
  have e2 : (i = z) = False := eq_false hiz
  have e3 : (ι k = z) = False := eq_false hikz
  have e4 : (z = k) = False := eq_false (Ne.symm hkz)
  simp only [e1, e2, e3, e4, ↓reduceIte, one_smul] at hx
  have := Y.add_mem (Y.add_mem (Y.sub_mem (Y.sub_mem hx hb1)
      (Y.smul_mem a₀ (hb i k z hik (Ne.symm hiz) (Ne.symm hkz))))
    (Y.smul_mem a₀ (hb i k (ι k) hik (Ne.symm hik') hk)))
    (hb i z (ι k) hiz (Ne.symm hik') hikz)
  convert this using 1
  simp only [bt, t3_add_left, t3_add_mid, t3_add_right, t3_sub_right,
    t3_smul_left, t3_smul_mid, t3_zero_right,
    add_zero, sub_zero]
  module

end Delta

section DeltaAll

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
  (hb : ∀ p q r : Fin n, p ≠ q → r ≠ p → r ≠ q → bt (ev p : Fin n → K) (ev q) (ev r) ∈ Y)
include hσ hσ1 hι hfix hn hY hb

/-- **All the differences** `e_i ∧ e_k ⊗ e_k^* - e_i ∧ e_j ⊗ e_j^*`. -/
theorem delta_all {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    bt (ev i : Fin n → K) (ev k) (ev k) - bt (ev i) (ev j) (ev j) ∈ Y := by
  refine chain_all hι hfix hn i (fun m e => bt (ev i : Fin n → K) (ev m) (ev m) -
      bt (ev i) (ev e) (ev e) ∈ Y) (fun m => by simp) (fun m e h => by
      rw [← neg_sub]; exact Y.neg_mem h) (fun m e f h1 h2 => by
      have := Y.add_mem h1 h2; rwa [sub_add_sub_cancel] at this) ?_ ?_ k j (Ne.symm hik)
    (Ne.symm hij)
  · intro m e hm he hme hme' him hie
    by_cases h : i = ι m
    · have := delta1 hσ hι hY hb (i := i) (j := m) (k := e) hm he (Ne.symm hme)
        (by w22neq hι) him hie (by subst h; exact iota_ne hι hme)
      rw [← neg_sub]; exact Y.neg_mem this
    · exact delta1 hσ hι hY hb he hm hme hme' hie him h
  · intro hh m hm hmi
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [i, m] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, _⟩ := l1
    obtain ⟨_, _⟩ := i1
    exact ⟨ι k, hyp_iota hι hk, by w22neq hι,
      delta_z hσ hσ1 hι hY hb hk hm (by w22neq hι) (by w22neq hι) (Ne.symm hmi)⟩

end DeltaAll

/-! ## Generation of `KA` -/

open W17Ax in
/-- **`KA` is generated by the basic tensors with distinct letters and the differences**
(`GroupIso.W17Ax.genA` with the differences as a hypothesis). -/
theorem genKA (hn : 8 ≤ n) {M : Submodule K (Idx n → K)}
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → bm (-1 : K) (i, j, k) ∈ M)
    (hd : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → bm (-1 : K) (i, k, k) - bm (-1) (i, j, j) ∈ M) :
    KA ≤ M := by
  classical
  intro f hf
  obtain ⟨hA, hcon⟩ := hf
  obtain ⟨hanti, hdiag⟩ := mem_Alt.1 hA
  have hcon' : ∀ i, ∑ m, f (i, m, m) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hcon) i
  set c : Idx n → K := fun ι => if ι.1 < ι.2.1 ∧ ι.2.2 ≠ ι.1 ∧ ι.2.2 ≠ ι.2.1 then f ι else 0
    with hc
  have h1 : ∑ ι, c ι • bm (-1) ι ∈ M := M.sum_mem fun ι _ => by
    by_cases hι : ι.1 < ι.2.1 ∧ ι.2.2 ≠ ι.1 ∧ ι.2.2 ≠ ι.2.1
    · simp only [c, hι]
      exact M.smul_mem _ (hb _ _ _ (ne_of_lt hι.1) (Ne.symm hι.2.1) (Ne.symm hι.2.2))
    · simp only [c, hι, ↓reduceIte, zero_smul]
      exact M.zero_mem
  choose m₀ hm₀ using fun i : Fin n => exists_not_mem [i] (by simp; omega)
  have hm₀' : ∀ i, m₀ i ≠ i := fun i h => hm₀ i (by simp [h])
  have h2 : ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) ∈ M :=
    M.sum_mem fun i _ => M.sum_mem fun m _ => by
      by_cases hmi : m = i
      · subst hmi; rw [hdiag, zero_smul]; exact M.zero_mem
      by_cases hm : m = m₀ i
      · subst hm; rw [sub_self, smul_zero]; exact M.zero_mem
      exact M.smul_mem _ (hd i (m₀ i) m (Ne.symm (hm₀' i)) (Ne.symm hmi) (Ne.symm hm))
  have h2' : ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) =
      ∑ i, ∑ m, f (i, m, m) • bm (-1 : K) (i, m, m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcon', zero_smul, sub_zero]
  have key : f = ∑ ι, c ι • bm (-1) ι +
      ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) := by
    rw [h2']
    funext ⟨x, y, z⟩
    rw [Pi.add_apply, sum_smul_bm_apply, sum2_bm_apply]
    simp only [c]
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp [hdiag]
      · simp [hdiag, hxz]
    by_cases hyz : y = z
    · subst hyz
      simp [hxy, Ne.symm hxy]
    by_cases hxz : x = z
    · subst hxz
      simp [hxy, Ne.symm hxy, hanti x y x]
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt_of_gt h, hyz, hxz, Ne.symm hxz, Ne.symm hyz]
    · exact absurd h hxy
    · simp [h, not_lt_of_gt h, hyz, hxz, Ne.symm hxz, Ne.symm hyz, hanti y x z]
  rw [key]
  exact M.add_mem h1 h2

/-! ## The insertion case -/

section Const

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
  {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
  (hn : 64 ≤ n) {Y : Submodule K (I3 (Fin n) → K)} (hY : SUK σ ι Y)
  (hzero : ∀ y ∈ Y, ∀ a b c : Fin n, a ≠ b → c ≠ a → c ≠ b → y (a, b, c) = 0)
include hσ hι hY hzero

theorem const1 {y : I3 (Fin n) → K} (hy : y ∈ Y) {i j k : Fin n} (hj : ι j ≠ j) (hk : ι k ≠ k)
    (hkj : k ≠ j) (hkj' : k ≠ ι j) (hij : i ≠ j) (hik : i ≠ k) (hij' : i ≠ ι j) :
    y (i, j, j) = y (i, k, k) := by
  have hg := hzero _ (hY _ (ug_xS hσ hι (1 : K) hk hj hkj.symm) y hy) i k j hik (Ne.symm hij)
    (Ne.symm hkj)
  rw [dl_xS hι hσ, krM_eval23 (rowId_xS hik hij')] at hg
  have hin : ∀ v, ∑ t, (1 + (single (ι k) (ι j) (σ 1) - single j k (1 : K))) j t * y (i, v, t) =
      y (i, v, j) - 1 * y (i, v, k) := fun v =>
    sum_one_add_ss₂ _ _ (by w22neq hι) (fun t => y (i, v, t))
  simp only [hin] at hg
  rw [sum_xS_i 1 hkj', hzero y hy i k j hik (Ne.symm hij) (Ne.symm hkj),
    hzero y hy i j k hij (Ne.symm hik) hkj] at hg
  linear_combination hg

include hσ1 in
theorem const2 {y : I3 (Fin n) → K} (hy : y ∈ Y) {i k z : Fin n} (hk : ι k ≠ k) (hz : ι z = z)
    (hik : i ≠ k) (hik' : i ≠ ι k) (hiz : i ≠ z) (hkk : y (i, ι k, ι k) = y (i, k, k)) :
    y (i, z, z) = y (i, k, k) := by
  have hkz : k ≠ z := fun e => hk (by rw [e, hz])
  have hikz : ι k ≠ z := fun e => hk (by
    have h1 : k = z := by rw [← hι k, e, hz]
    rw [e, h1])
  obtain ⟨a₀, ha₀⟩ := exists_norm_comp hσ1 hσ 1
  have hg := hzero _ (hY _ (ug_xZ hσ hι ha₀ hk hz) y hy) i k (ι k) hik (Ne.symm hik') hk
  rw [dl_xZ hι hσ _ _ _ _ hz, krM_eval23 (rowId_xZ hik hiz)] at hg
  have hin : ∀ v, ∑ t, (1 + (single (ι k) k (σ a₀) - single (ι k) z (1 : K) + single z k (σ 1)))
      (ι k) t * y (i, v, t) = y (i, v, ι k) + σ a₀ * y (i, v, k) - y (i, v, z) := by
    intro v
    rw [sum_add_row, sum_one_row, sum_add_row, sum_sub_row, sum_single_row, sum_single_row,
      sum_single_row, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hikz)]
    ring
  simp only [hin] at hg
  rw [sum_xZ_k a₀ 1 hkz] at hg
  have z1 := hzero y hy i k (ι k) hik (Ne.symm hik') hk
  have z2 := hzero y hy i k z hik (Ne.symm hiz) (Ne.symm hkz)
  have z3 := hzero y hy i (ι k) k hik' (Ne.symm hik) (Ne.symm hk)
  have z4 := hzero y hy i (ι k) z hik' (Ne.symm hiz) (Ne.symm hikz)
  have z5 := hzero y hy i z (ι k) hiz (Ne.symm hik') hikz
  have z6 := hzero y hy i z k hiz (Ne.symm hik) hkz
  rw [map_one] at hg ha₀
  rw [z1, z2, z3, z4, z5, z6, hkk] at hg
  linear_combination hg - y (i, k, k) * ha₀

include hσ1 hfix hn in
/-- **The values `y(i, m, m)` do not depend on `m ≠ i`.** -/
theorem const_all {y : I3 (Fin n) → K} (hy : y ∈ Y) {i m m' : Fin n} (hmi : m ≠ i)
    (hm'i : m' ≠ i) : y (i, m, m) = y (i, m', m') := by
  refine chain_all hι hfix hn i (fun m e => y (i, m, m) = y (i, e, e)) (fun m => rfl)
    (fun m e h => h.symm) (fun m e f h1 h2 => h1.trans h2) ?_ ?_ m m' hmi hm'i
  · intro m e hm he hme hme' him hie
    by_cases h : i = ι e
    · exact const1 hσ hι hY hzero hy hm he (Ne.symm hme) (by w22neq hι) him hie
        (by subst h; exact iota_ne hι (Ne.symm hme))
    · exact const1 hσ hι hY hzero hy he hm hme hme' hie him h |>.symm
  · intro hh m hm hmi
    obtain ⟨k, hk, l1, i1⟩ := exists_fresh hι hfix [i, m] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at l1 i1
    obtain ⟨_, _⟩ := l1
    obtain ⟨_, _⟩ := i1
    exact ⟨k, hk, by w22neq hι, const2 hσ hσ1 hι hY hzero hy hk hm (by w22neq hι) (by w22neq hι)
      (Ne.symm hmi) (hh _ _ (hyp_iota hι hk) hk (by w22neq hι) (by w22neq hι))⟩

end Const

/-- **`KA / AA` is simple for `SU(σ, Hs ι)`** (the type `ω₂ + ω_{n-1}`, `cubic:mixed-powers`,
for the special unitary groups over every finite field). -/
theorem ka_simple {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K)
    {ι : Fin n → Fin n} (hι : Function.Involutive ι) (hfix : ∀ z w, ι z = z → ι w = w → z = w)
    (hn : 64 ≤ n) {X : Submodule K (Idx n → K)} (hX : SUInvM σ ι X) (hA : W17Ax.AA ≤ X)
    (hK : X ≤ W17Ax.KA) : X = W17Ax.AA ∨ X = W17Ax.KA := by
  classical
  have hY := suK_of hι hX
  have hYA : X ≤ (W17Ax.Alt : Submodule K (Idx n → K)) := le_trans hK inf_le_left
  by_cases hd : ∃ y ∈ X, ∃ a b c : Fin n, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ y (a, b, c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hab, hca, hcb, hne⟩ := hd
    obtain ⟨a', b', c', ht, hbt⟩ := conc_mixed hσ hσ1 hι hfix hn hY hYA hy hab hca hcb hne
    have hall := fun x y w (h : Tri ι x y w) => gen_triM hσ hι hfix hn hY ht hbt h
    have hb := fun p q r (h1 : p ≠ q) (h2 : r ≠ p) (h3 : r ≠ q) =>
      gen_allM hσ hσ1 hι hfix hn hY hall h1 h2 h3
    refine le_antisymm hK (genKA (by omega) (fun i j k hij hik hjk => ?_)
      (fun i j k hij hik hjk => ?_))
    · rw [bm_eq_bt]; exact hb i j k hij (Ne.symm hik) (Ne.symm hjk)
    · rw [bm_eq_bt, bm_eq_bt]
      exact delta_all hσ hσ1 hι hfix hn hY hb hij hik
  · left
    push Not at hd
    have hzero : ∀ y ∈ X, ∀ a b c : Fin n, a ≠ b → c ≠ a → c ≠ b → y (a, b, c) = 0 :=
      fun y hy a b c h1 h2 h3 => hd y hy a b c h1 h2 h3
    refine le_antisymm (fun y hy => ⟨hK hy, ?_⟩) hA
    obtain ⟨hanti, hdiag⟩ := W17Ax.mem_Alt.1 (hK hy).1
    have hconst : ∀ i m m', m ≠ i → m' ≠ i → y (i, m, m) = y (i, m', m') :=
      fun i m m' hmi hm'i => const_all hσ hσ1 hι hfix hn hY hzero hy hmi hm'i
    choose m₀ hm₀ using fun i : Fin n => exists_not_mem [i] (by simp; omega)
    have hm₀' : ∀ i, m₀ i ≠ i := fun i h => hm₀ i (by simp [h])
    refine ⟨fun i => y (i, m₀ i, m₀ i), ?_⟩
    funext ⟨x, w, z⟩
    rw [insS_apply]
    simp only
    by_cases hxw : x = w
    · subst hxw
      rw [hdiag]
      by_cases hxz : x = z <;> simp [hxz]
    by_cases hwz : w = z
    · subst hwz
      simp [hxw, hconst x (m₀ x) w (hm₀' x) (Ne.symm hxw)]
    by_cases hxz : x = z
    · subst hxz
      simp [hwz, hanti x w x, hconst w (m₀ w) x (hm₀' w) hxw]
    simp [hwz, hxz, hzero y hy x w z hxw (Ne.symm hxz) (Ne.symm hwz)]

end GroupIso.W22Ax
