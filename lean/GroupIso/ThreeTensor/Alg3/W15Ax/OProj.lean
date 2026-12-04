import GroupIso.ThreeTensor.Alg3.W15Ax.OLet

/-!
# Weights and weight projections on the orthogonal cube

Weights of the letters `OL m k = Lt m ⊕ Fin k` with respect to the split torus of the hyperbolic
part: `wzO (inl a) = wz a` (`±ε_i`), `wzO (inr z) = 0`; the weight of an index triple is the sum.

* The Cartan elements: `[R a b, R b a] + [R a b', R b' a] = 2 (E_{aa} - E_{a'a'})`
  (`cartan`); so an `Ω`-invariant subspace is stable under the diagonal operators of the weights
  modulo `p` (`pres_wt`).
* In characteristic `5` the weights `3ε_i` and `-2ε_i` agree modulo `p`. The diagonal isometry
  `tdg i = -1` on the `i`-th hyperbolic plane is then a commutator (`[hs a 2, swp i] = hs a 4`,
  and `4 = -1`), and it separates them by parity (`pres_tdg`).
* Two weights of the cube that agree modulo `p ≥ 5`, and in parity when `p = 5`, agree
  (`wtO_eq_of`): the coordinates of a weight of the cube lie in `[-3, 3]`.
* Hence the weight projections preserve `Ω`-invariant subspaces (`pres_prjO`, `prjO_mem`), and
  root vectors shift weights by their roots (`supp_dv_R`).

This is the weight separation of the highest-weight construction of `cubic:detection` for the groups `Ω(Q)` in characteristic `p > 3`. All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-! ## Weights -/

/-- The weight of a letter. -/
def wzO : OL m k → Fin m → ℤ
  | .inl a => wz a
  | .inr _ => 0

/-- The weight of an index triple. -/
def wtO (ι : I3 (OL m k)) (i : Fin m) : ℤ := wzO ι.1 i + wzO ι.2.1 i + wzO ι.2.2 i

@[simp] theorem wzO_inl (a : Lt m) : wzO (.inl a : OL m k) = wz a := rfl
@[simp] theorem wzO_inr (z : Fin k) : wzO (.inr z : OL m k) = 0 := rfl

theorem wzO_ptO (x : OL m k) : wzO (ptO x) = -wzO x := by
  cases x with
  | inl a => simp [wz_pt]
  | inr z => simp

theorem abs_wzO_le (x : OL m k) (i : Fin m) : |wzO x i| ≤ 1 := by
  cases x with
  | inl a =>
    simp only [wzO_inl, wz]
    split_ifs <;> simp
  | inr z => simp

theorem abs_wtO_le (ι : I3 (OL m k)) (i : Fin m) : |wtO ι i| ≤ 3 := by
  unfold wtO
  have h1 := abs_wzO_le ι.1 i
  have h2 := abs_wzO_le ι.2.1 i
  have h3 := abs_wzO_le ι.2.2 i
  calc |wzO ι.1 i + wzO ι.2.1 i + wzO ι.2.2 i| ≤ |wzO ι.1 i + wzO ι.2.1 i| + |wzO ι.2.2 i| :=
        abs_add_le _ _
    _ ≤ |wzO ι.1 i| + |wzO ι.2.1 i| + |wzO ι.2.2 i| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 3 := by linarith

/-! ## Products of matrix units and the Cartan elements -/

theorem single_mul_single' (x y z w : OL m k) :
    (single x y (1 : K) * single z w 1 : Matrix (OL m k) (OL m k) K) =
      if y = z then single x w 1 else 0 := by
  by_cases h : y = z
  · subst h; simp [Matrix.single_mul_single_same]
  · simp [h, Matrix.single_mul_single_of_ne _ _ _ _ h]

theorem R_hh (a b : Lt m) :
    R d (.inl a : OL m k) (.inl b) = single (.inl a) (.inl b) 1 - single (.inl (pt b)) (.inl (pt a)) 1 :=
  by simp [R]

/-- The diagonal matrix of the `i`-th weight coordinate. -/
def hw (i : Fin m) : Matrix (OL m k) (OL m k) K := diagonal fun x => (wzO x i : K)

theorem hw_eq (i : Fin m) :
    (hw i : Matrix (OL m k) (OL m k) K) =
      single (.inl (i, false)) (.inl (i, false)) 1 - single (.inl (i, true)) (.inl (i, true)) 1 := by
  ext u v
  rw [hw, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases huv : u = v
  · subst huv
    rcases u with ⟨l, s⟩ | z
    · by_cases hl : l = i
      · subst hl; cases s <;> simp [wz]
      · have hl' : i ≠ l := Ne.symm hl
        simp [wz, hl, hl']
    · simp
  · have e1 : ¬(Sum.inl (i, false) = u ∧ Sum.inl (i, false) = v) := fun h =>
      huv (h.1.symm.trans h.2)
    have e2 : ¬(Sum.inl (i, true) = u ∧ Sum.inl (i, true) = v) := fun h =>
      huv (h.1.symm.trans h.2)
    simp only [huv, e1, e2, ite_false, sub_zero]

/-- **The Cartan element as a sum of commutators of root vectors.** -/
theorem cartan {i j : Fin m} (hij : j ≠ i) :
    R d (.inl (i, false) : OL m k) (.inl (j, false)) * R d (.inl (j, false)) (.inl (i, false)) -
        R d (.inl (j, false)) (.inl (i, false)) * R d (.inl (i, false)) (.inl (j, false)) +
      (R d (.inl (i, false) : OL m k) (.inl (j, true)) * R d (.inl (j, true)) (.inl (i, false)) -
        R d (.inl (j, true)) (.inl (i, false)) * R d (.inl (i, false)) (.inl (j, true))) =
      (2 : K) • hw i := by
  rw [hw_eq]
  simp only [R_hh, sub_mul, mul_sub, single_mul_single', pt]
  simp [hij, Ne.symm hij]
  module

theorem pres_wt {Y : Submodule K (I3 (OL m k) → K)} (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y)
    (h12 : (12 : K) ≠ 0) (hm : 2 ≤ m) (i : Fin m) :
    Pres Y (diagonal fun ι : I3 (OL m k) => (wtO ι i : K)) := by
  have h2 := two_ne_zero_of_12 h12
  obtain ⟨j, hj⟩ := exists_other hm i
  have hP : ∀ (x y : Lt m), x.1 ≠ y.1 → Pres Y (dv (R d (.inl x : OL m k) (.inl y))) :=
    fun x y h => pres_R_hh hd hY h12 h
  have e : (2 : K) • (diagonal fun ι : I3 (OL m k) => (wtO ι i : K)) =
      dv (R d (.inl (i, false) : OL m k) (.inl (j, false))) *
          dv (R d (.inl (j, false)) (.inl (i, false))) -
        dv (R d (.inl (j, false)) (.inl (i, false))) *
          dv (R d (.inl (i, false) : OL m k) (.inl (j, false))) +
      (dv (R d (.inl (i, false) : OL m k) (.inl (j, true))) *
          dv (R d (.inl (j, true)) (.inl (i, false))) -
        dv (R d (.inl (j, true)) (.inl (i, false))) *
          dv (R d (.inl (i, false) : OL m k) (.inl (j, true)))) := by
    rw [← dv_lie, ← dv_lie, ← dv_add, cartan hj, dv_smul, hw, dv_diagonal]
    congr 1
    funext ι
    simp [wtO]
  refine pres_of_smul h2 ?_
  rw [e]
  have hij : (i, false).1 ≠ (j, false).1 := fun h => hj h.symm
  have hij' : (i, false).1 ≠ (j, true).1 := fun h => hj h.symm
  exact pres_add (pres_sub (pres_mul (hP _ _ hij) (hP _ _ (Ne.symm hij)))
    (pres_mul (hP _ _ (Ne.symm hij)) (hP _ _ hij)))
    (pres_sub (pres_mul (hP _ _ hij') (hP _ _ (Ne.symm hij')))
    (pres_mul (hP _ _ (Ne.symm hij')) (hP _ _ hij')))

/-! ## The parity element in characteristic five -/

/-- `ptO` on the `i`-th class, identity elsewhere. -/
def sw (i : Fin m) (x : OL m k) : OL m k := if clO x = .inl i then ptO x else x

theorem sw_sw (i : Fin m) (x : OL m k) : sw i (sw i x) = x := by
  unfold sw
  by_cases h : clO x = .inl i
  · simp [h]
  · simp [h]

theorem sw_ptO (i : Fin m) (x : OL m k) : sw i (ptO x) = ptO (sw i x) := by
  unfold sw
  by_cases h : clO x = .inl i
  · simp [h]
  · simp [h]

theorem gs_sw (i : Fin m) (x : OL m k) : gs d (sw i x) = gs d x := by
  unfold sw; split_ifs <;> simp

/-- The permutation matrix of `sw i`. -/
def swp (i : Fin m) : Matrix (OL m k) (OL m k) K := Matrix.of fun u v => if u = sw i v then 1 else 0

theorem swp_mul_apply (i : Fin m) (M : Matrix (OL m k) (OL m k) K) (u v : OL m k) :
    (swp i * M : Matrix (OL m k) (OL m k) K) u v = M (sw i u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sw i u)]
  · simp [swp, sw_sw]
  · intro b _ hb
    have : ¬u = sw i b := fun h => hb (by rw [h, sw_sw])
    simp [swp, this]
  · simp

theorem mul_swp_apply (i : Fin m) (M : Matrix (OL m k) (OL m k) K) (u v : OL m k) :
    (M * swp i : Matrix (OL m k) (OL m k) K) u v = M u (sw i v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sw i v)]
  · simp [swp]
  · intro b _ hb
    simp [swp, hb]
  · simp

theorem swp_mul_swp (i : Fin m) : (swp i : Matrix (OL m k) (OL m k) K) * swp i = 1 := by
  ext u v
  rw [swp_mul_apply, Matrix.one_apply]
  simp only [swp, Matrix.of_apply]
  by_cases h : u = v
  · subst h; simp
  · have : ¬sw i u = sw i v := fun e => h (by rw [← sw_sw i u, e, sw_sw])
    simp [h, this]

theorem isO_swp (i : Fin m) : IsO d (swp i : Matrix (OL m k) (OL m k) K) := by
  unfold IsO
  ext u v
  rw [mul_swp_apply, Matrix.mul_apply, Finset.sum_eq_single (sw i u)]
  · simp only [Matrix.transpose_apply, swp, Matrix.of_apply, ite_true, one_mul, Go_apply,
      gs_sw]
    have : sw i v = ptO (sw i u) ↔ v = ptO u := by
      rw [← sw_ptO]; constructor
      · intro h; rw [← sw_sw i v, h, sw_sw]
      · intro h; rw [h]
    simp only [this]
  · intro b _ hb
    simp [swp, hb]
  · simp

theorem diag_swp_diag_swp (i : Fin m) (D₁ D₂ : OL m k → K) :
    diagonal D₁ * swp i * diagonal D₂ * swp i = diagonal fun u => D₁ u * D₂ (sw i u) := by
  ext u v
  rw [mul_swp_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, swp]
  simp only [Matrix.of_apply, Matrix.diagonal_apply, sw_sw]
  by_cases h : u = v
  · subst h; simp
  · simp [h]

/-- The diagonal isometry `-1` on the `i`-th hyperbolic plane. -/
def tdg (i : Fin m) : Matrix (OL m k) (OL m k) K :=
  diagonal fun x => if clO x = .inl i then -1 else 1

theorem tdg_eq_comm [CharP K 5] (i : Fin m) :
    (hs (i, false) 2 : Matrix (OL m k) (OL m k) K) * swp i * hs (i, false) 2⁻¹ * swp i = tdg i := by
  have h4 : (4 : K) = -1 := by
    have : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
    linear_combination this
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (5 : K) = 2 * 2 + 1 := by norm_num
    rw [h] at this
    have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
    rw [h5] at this; norm_num at this
  rw [hs, hs, diag_swp_diag_swp, tdg]
  congr 1
  funext u
  rcases u with ⟨l, s⟩ | z
  · by_cases hl : l = i
    · subst hl
      cases s
      · simp [sw, pt]
        linear_combination h4
      · simp [sw, pt]
        rw [← mul_inv, show (2 : K) * 2 = 4 by norm_num, h4, inv_neg, inv_one]
    · simp [sw, hl, pt]
  · simp [sw]

theorem pres_tdg [CharP K 5] {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) (i : Fin m) :
    Pres Y (kr (tdg i) (tdg i) (tdg i : Matrix (OL m k) (OL m k) K)) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (5 : K) = 2 * 2 + 1 := by norm_num
    rw [h] at this
    have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
    rw [h5] at this; norm_num at this
  rw [← tdg_eq_comm]
  exact hY _ _ _ _ (isO_hs h2) (isO_swp i) (hs_mul_hs h2) (swp_mul_swp i)

theorem kr_tdg (i : Fin m) :
    kr (tdg i) (tdg i) (tdg i : Matrix (OL m k) (OL m k) K) =
      diagonal fun ι : I3 (OL m k) => (-1 : K) ^ (wtO ι i) := by
  have hs : ∀ x : OL m k, (if clO x = .inl i then (-1 : K) else 1) = (-1 : K) ^ (wzO x i) := by
    intro x
    rcases x with ⟨l, s⟩ | z
    · by_cases hl : l = i
      · subst hl; cases s <;> simp [wz]
      · simp [wz, hl]
    · simp
  ext ι κ
  simp only [kr_apply, tdg, Matrix.diagonal_apply]
  by_cases h : ι = κ
  · subst h
    simp only [ite_true, hs, wtO]
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    ring
  · obtain ⟨x, y, z⟩ := ι
    obtain ⟨x', y', z'⟩ := κ
    simp only [Prod.mk.injEq, not_and_or] at h
    rcases h with h | h | h <;> simp [h]

/-! ## Weight separation and the projections -/

/-- **Weight separation** (`p ≥ 5`): weights of the cube that agree modulo `p`, and in parity when
`p = 5`, agree. -/
theorem wtO_eq_of {p : ℕ} [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) {ι κ : I3 (OL m k)}
    (h : ∀ i, (wtO ι i : K) = (wtO κ i : K))
    (hpar : p = 5 → ∀ i, (-1 : K) ^ (wtO ι i) = (-1 : K) ^ (wtO κ i)) : wtO ι = wtO κ := by
  funext i
  have hd : (p : ℤ) ∣ wtO ι i - wtO κ i := by
    have := h i
    rw [← sub_eq_zero, ← Int.cast_sub] at this
    exact (CharP.intCast_eq_zero_iff K p _).1 this
  have b1 := abs_wtO_le ι i
  have b2 := abs_wtO_le κ i
  rw [abs_le] at b1 b2
  obtain ⟨c, hc⟩ := hd
  by_cases hp : p = 5
  · subst hp
    push_cast at hc
    have hcases : c = 0 ∨ c = 1 ∨ c = -1 := by
      have : (5 : ℤ) * c ≤ 6 := by linarith
      have : -6 ≤ (5 : ℤ) * c := by linarith
      omega
    rcases hcases with rfl | rfl | rfl
    · linarith
    · exfalso
      have e := hpar rfl i
      have hi : wtO ι i = wtO κ i + 5 := by linarith
      rw [hi, zpow_add₀ (by norm_num)] at e
      have h2 : (2 : K) ≠ 0 := by
        intro h0
        have : (5 : K) = 2 * 2 + 1 := by norm_num
        rw [h0] at this
        have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
        rw [h5] at this; norm_num at this
      have hne : ((-1 : K) ^ wtO κ i) ≠ 0 := zpow_ne_zero _ (by norm_num)
      have : ((-1 : K) ^ (5 : ℤ)) = -1 := by norm_num
      rw [this] at e
      apply h2
      have : (-1 : K) ^ wtO κ i * 2 = 0 := by linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left hne
    · exfalso
      have e := hpar rfl i
      have hi : wtO κ i = wtO ι i + 5 := by linarith
      rw [hi, zpow_add₀ (by norm_num)] at e
      have h2 : (2 : K) ≠ 0 := by
        intro h0
        have : (5 : K) = 2 * 2 + 1 := by norm_num
        rw [h0] at this
        have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
        rw [h5] at this; norm_num at this
      have hne : ((-1 : K) ^ wtO ι i) ≠ 0 := zpow_ne_zero _ (by norm_num)
      have : ((-1 : K) ^ (5 : ℤ)) = -1 := by norm_num
      rw [this] at e
      apply h2
      have : (-1 : K) ^ wtO ι i * 2 = 0 := by linear_combination e
      exact (mul_eq_zero.1 this).resolve_left hne
  · have hp7 : (7 : ℤ) ≤ p := by
      have : p ≠ 6 := fun h => by
        have := (Fact.out : p.Prime); rw [h] at this; exact absurd this (by decide)
      have : 7 ≤ p := by omega
      exact_mod_cast this
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with hlt | hgt
      · have : (p : ℤ) * c ≤ -p := by nlinarith
        linarith
      · have : (p : ℤ) ≤ p * c := by nlinarith
        linarith
    subst this
    linarith

/-- The projection onto the weight space of weight `μ`. -/
def prjO (μ : Fin m → ℤ) : Matrix (I3 (OL m k)) (I3 (OL m k)) K :=
  diagonal fun ι => if wtO ι = μ then 1 else 0

theorem prjO_mulVec (μ : Fin m → ℤ) (f : I3 (OL m k) → K) :
    (prjO μ : Matrix (I3 (OL m k)) (I3 (OL m k)) K) *ᵥ f =
      fun ι => if wtO ι = μ then f ι else 0 := by
  funext ι
  simp [prjO, Matrix.mulVec_diagonal]

section Pres

variable {p : ℕ} [Fact p.Prime] [CharP K p] {Y : Submodule K (I3 (OL m k) → K)}

/-- The joint condition of the weight operators at the coordinate `i`. -/
def WCond (p : ℕ) (μ : Fin m → ℤ) (ι : I3 (OL m k)) (i : Fin m) : Prop :=
  (wtO ι i : K) = (μ i : K) ∧ (p = 5 → (-1 : K) ^ (wtO ι i) = (-1 : K) ^ (μ i))

/-- The diagonal entry of the product of the weight operators at the coordinate `i`. -/
noncomputable def eW (p : ℕ) (μ : Fin m → ℤ) (ι : I3 (OL m k)) (i : Fin m) : K :=
  (1 - ((wtO ι i - μ i : ℤ) : K) ^ (p - 1)) *
    (if p = 5 then (2 : K)⁻¹ * (1 + (-1 : K) ^ (μ i) * (-1 : K) ^ (wtO ι i)) else 1)

theorem neg_one_zpow_cases (z : ℤ) : (-1 : K) ^ z = 1 ∨ (-1 : K) ^ z = -1 := by
  rcases Int.even_or_odd z with h | h
  · left; exact h.neg_one_zpow
  · right; exact h.neg_one_zpow

open Classical in
theorem eW_eq (h2 : (2 : K) ≠ 0) (μ : Fin m → ℤ) (ι : I3 (OL m k)) (i : Fin m) :
    eW (K := K) p μ ι i = if WCond (K := K) p μ ι i then 1 else 0 := by
  unfold eW WCond
  rw [intCast_pow_pred (p := p)]
  have hc : ((wtO ι i - μ i : ℤ) : K) = 0 ↔ (wtO ι i : K) = (μ i : K) := by
    push_cast; exact sub_eq_zero
  have hne : (1 : K) ≠ -1 := by intro h; apply h2; linear_combination h
  by_cases h1 : (wtO ι i : K) = (μ i : K)
  · have h1' : ((wtO ι i - μ i : ℤ) : K) = 0 := hc.2 h1
    by_cases hp : p = 5
    · rcases neg_one_zpow_cases (K := K) (wtO ι i) with a | a <;>
        rcases neg_one_zpow_cases (K := K) (μ i) with b | b <;>
        simp [h1, h1', hp, a, b, hne, hne.symm] <;> field_simp <;> norm_num
    · simp [h1, h1', hp]
  · have h1' : ¬((wtO ι i : K) - (μ i : K) = 0) := fun h => h1 (sub_eq_zero.1 h)
    simp [h1, h1']

open Classical in
theorem pres_prjS (hd : ∀ z, d z ≠ 0) (hY : OmInv d Y) (h12 : (12 : K) ≠ 0) (hm : 2 ≤ m)
    (μ : Fin m → ℤ) (S : Finset (Fin m)) :
    Pres Y (diagonal fun ι : I3 (OL m k) => ∏ i ∈ S, eW (K := K) p μ ι i) := by
  classical
  have h2 := two_ne_zero_of_12 h12
  induction S using Finset.induction_on with
  | empty => simpa using (pres_one (Y := Y))
  | insert i S hi ih =>
    -- the parity factor
    have hpar : Pres Y (diagonal fun ι : I3 (OL m k) =>
        if p = 5 then (2 : K)⁻¹ * (1 + (-1 : K) ^ (μ i) * (-1 : K) ^ (wtO ι i)) else 1) := by
      by_cases hp : p = 5
      · subst hp
        have e : (diagonal fun ι : I3 (OL m k) => if (5 : ℕ) = 5 then
              (2 : K)⁻¹ * (1 + (-1 : K) ^ (μ i) * (-1 : K) ^ (wtO ι i)) else 1) =
            (2 : K)⁻¹ • (1 + ((-1 : K) ^ (μ i)) • kr (tdg i) (tdg i) (tdg i)) := by
          rw [kr_tdg]
          ext ι κ
          by_cases h : ι = κ
          · subst h; simp
          · simp [h]
        rw [e]
        exact pres_smul _ (pres_add pres_one (pres_smul _ (pres_tdg hY i)))
      · simpa [hp] using (pres_one (Y := Y))
    have e : (diagonal fun ι : I3 (OL m k) => ∏ j ∈ insert i S, eW (K := K) p μ ι j) =
        ((1 - (diagonal (fun ι : I3 (OL m k) => (wtO ι i : K)) - (μ i : K) • 1) ^ (p - 1)) *
          diagonal fun ι : I3 (OL m k) =>
            if p = 5 then (2 : K)⁻¹ * (1 + (-1 : K) ^ (μ i) * (-1 : K) ^ (wtO ι i)) else 1) *
          diagonal fun ι : I3 (OL m k) => ∏ j ∈ S, eW (K := K) p μ ι j := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.diagonal_pow,
        ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext ι
      rw [Finset.prod_insert hi]
      simp only [Pi.pow_apply, eW]
      push_cast
      ring
    rw [e]
    exact pres_mul (pres_mul (pres_sub pres_one (pres_pow (pres_sub (pres_wt hd hY h12 hm i)
      (pres_smul _ pres_one)) _)) hpar) ih

/-- **Weight projections preserve `Ω`-invariant subspaces** (`p ≥ 5`). -/
theorem pres_prjO (hd : ∀ z, d z ≠ 0) (hp5 : 5 ≤ p) (hY : OmInv d Y) (h12 : (12 : K) ≠ 0)
    (hm : 2 ≤ m) (κ : I3 (OL m k)) : Pres Y (prjO (wtO κ)) := by
  classical
  have h2 := two_ne_zero_of_12 h12
  have := pres_prjS (p := p) hd hY h12 hm (wtO κ) Finset.univ
  unfold prjO
  convert this using 2
  funext ι
  simp only [eW_eq h2]
  by_cases h : wtO ι = wtO κ
  · have : ∀ i, WCond (K := K) p (wtO κ) ι i := fun i => by
      refine ⟨by rw [h], fun _ => by rw [h]⟩
    simp [h, this]
  · have : ¬∀ i, WCond (K := K) p (wtO κ) ι i := fun h' =>
      h (wtO_eq_of hp5 (fun i => (h' i).1) (fun hp i => (h' i).2 hp))
    push Not at this
    obtain ⟨i, hi⟩ := this
    simp only [h, ite_false]
    rw [eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem prjO_mem (hd : ∀ z, d z ≠ 0) (hp5 : 5 ≤ p) (hY : OmInv d Y) (h12 : (12 : K) ≠ 0)
    (hm : 2 ≤ m) (κ : I3 (OL m k)) {f : I3 (OL m k) → K} (hf : f ∈ Y) :
    (fun ι => if wtO ι = wtO κ then f ι else 0) ∈ Y := by
  rw [← prjO_mulVec]; exact pres_prjO hd hp5 hY h12 hm κ f hf

end Pres

/-- The weight decomposition `f = Σ_μ prj_μ f`. -/
theorem sum_prjO (f : I3 (OL m k) → K) :
    ∑ μ ∈ Finset.univ.image (wtO (m := m) (k := k)),
      (fun ι => if wtO ι = μ then f ι else 0) = f := by
  funext ι
  rw [Finset.sum_apply]
  rw [Finset.sum_ite_eq (Finset.univ.image wtO) (wtO ι)]
  simp

/-! ## Weight vectors and root vectors -/

/-- `f` is supported on the weight space of weight `μ`. -/
def SuppO (μ : Fin m → ℤ) (f : I3 (OL m k) → K) : Prop := ∀ ι, wtO ι ≠ μ → f ι = 0

/-- **A derivation shifting letter weights by `δ` shifts the weights of the cube by `δ`.** -/
theorem suppO_dv {X : Matrix (OL m k) (OL m k) K} {δ : Fin m → ℤ}
    (hX : ∀ x u, X x u ≠ 0 → wzO x = wzO u + δ) {μ : Fin m → ℤ} {f : I3 (OL m k) → K}
    (hf : SuppO μ f) : SuppO (μ + δ) (dv X *ᵥ f) := by
  intro ι hι
  obtain ⟨x, y, z⟩ := ι
  rw [dv_apply]
  have key : ∀ (a b : OL m k) (κ κ' : I3 (OL m k)), wtO κ' = wtO κ + (wzO a - wzO b) →
      wtO κ' ≠ μ + δ → X a b ≠ 0 → f κ = 0 := by
    intro a b κ κ' he hne hab
    refine hf κ fun h => hne ?_
    rw [he, h, hX a b hab]; funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have s1 : ∑ u, X x u * f (u, y, z) = 0 := Finset.sum_eq_zero fun u _ => by
    by_cases hxu : X x u = 0
    · rw [hxu, zero_mul]
    · rw [key x u (u, y, z) (x, y, z) (by funext i; simp only [wtO, Pi.add_apply, Pi.sub_apply]; ring) hι hxu,
        mul_zero]
  have s2 : ∑ v, X y v * f (x, v, z) = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hxu : X y v = 0
    · rw [hxu, zero_mul]
    · rw [key y v (x, v, z) (x, y, z) (by funext i; simp only [wtO, Pi.add_apply, Pi.sub_apply]; ring) hι hxu,
        mul_zero]
  have s3 : ∑ t, X z t * f (x, y, t) = 0 := Finset.sum_eq_zero fun t _ => by
    by_cases hxu : X z t = 0
    · rw [hxu, zero_mul]
    · rw [key z t (x, y, t) (x, y, z) (by funext i; simp only [wtO, Pi.add_apply, Pi.sub_apply]; ring) hι hxu,
        mul_zero]
  rw [s1, s2, s3]; ring

theorem R_shift (x y : OL m k) :
    ∀ u v, (R d x y : Matrix (OL m k) (OL m k) K) u v ≠ 0 → wzO u = wzO v + (wzO x - wzO y) := by
  intro u v huv
  rw [R_apply] at huv
  by_cases h1 : x = u ∧ y = v
  · obtain ⟨rfl, rfl⟩ := h1; abel
  by_cases h2 : ptO y = u ∧ ptO x = v
  · obtain ⟨rfl, rfl⟩ := h2; rw [wzO_ptO, wzO_ptO]; abel
  · simp [h1, h2] at huv

theorem suppO_dv_R (x y : OL m k) {μ : Fin m → ℤ} {f : I3 (OL m k) → K} (hf : SuppO μ f) :
    SuppO (μ + (wzO x - wzO y)) (dv (R d x y) *ᵥ f) :=
  suppO_dv (R_shift x y) hf

end GroupIso.W15Ax
