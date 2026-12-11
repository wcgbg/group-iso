import GroupIso.Classical.P6bOddImg.SignTensor
import GroupIso.Cited.Textbook.Taylor92
import GroupIso.Classical.Alg.Wall
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Generation of `Ω(Q)` by local elements (helper for `tensor:odd-cubic-cohomology`)

`tensor:odd-cubic-cohomology`, `p` odd. In an orthogonal basis `P` with coordinate norms `d_i = Q(P e_i)`,
the polar form is `2 β` with `β(x, y) = Σ_i d_i x_i y_i` (`polar_mulVec`).

* **Reflections on at most three coordinates generate the isometries of `β`**
  (`isom_mem_closure`, `tensor:odd-cubic-cohomology`), when both square classes occur among the `d_i`. A vector
  of norm `d_t` is moved to `e_t` by reducing its support (`exists_move`): a block of at most three
  coordinates containing both square classes, meeting the support twice, with anisotropic
  restriction (`exists_block`; a coordinate of the other class is added when the support lies in
  one class, which is needed for `p = 3` when the values `d_i v_i²` on the support are equal), has
  an axis `c e_k` of the same norm (`exists_axis`), and equal norms are exchanged by one or two
  reflections (`exists_swap`). Induction on the coordinates outside which the isometry is the
  identity, keeping both classes until two coordinates remain. Only one coordinate of each square
  class is needed.
* **The Schreier generators** (`omega_gens`, `tensor:odd-cubic-cohomology`): a reflection has determinant `-1`
  (`det_conjRefl`) and spinor norm `Q(v)` (`isSquare_wallDet_refl`). By [Taylor92, Thm 11.51]
  (`Cited.taylor92_omega_odd`) and the multiplicativity of the spinor norm
  (`Cited.taylor92_spinor_mul`), `1, r₀, r₁, r₀ r₁` (coordinate reflections of the two square
  classes) is a transversal of `Ω(Q)` in `O(Q)`, and the generators `t s t'⁻¹` are supported on at
  most `3 + 2` coordinates (`isLocal_mul`, `isLocal_inv`).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open Matrix

section DiagRefl

variable {K : Type} [Field K] {n : ℕ} (d : Fin n → K)

/-- The diagonal symmetric bilinear form `β(x, y) = Σ_i d_i x_i y_i`. -/
def dβ (x y : Fin n → K) : K := ∑ i, d i * x i * y i

theorem dβ_comm (x y : Fin n → K) : dβ d x y = dβ d y x := by
  simp only [dβ]; exact Finset.sum_congr rfl fun i _ => by ring

theorem dβ_add_left (x y z : Fin n → K) : dβ d (x + y) z = dβ d x z + dβ d y z := by
  simp only [dβ, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dβ_add_right (x y z : Fin n → K) : dβ d x (y + z) = dβ d x y + dβ d x z := by
  rw [dβ_comm, dβ_add_left, dβ_comm d y, dβ_comm d z]

theorem dβ_smul_left (c : K) (x y : Fin n → K) : dβ d (c • x) y = c * dβ d x y := by
  simp only [dβ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dβ_smul_right (c : K) (x y : Fin n → K) : dβ d x (c • y) = c * dβ d x y := by
  rw [dβ_comm, dβ_smul_left, dβ_comm]

theorem dβ_neg_left (x y : Fin n → K) : dβ d (-x) y = -dβ d x y := by
  rw [show -x = (-1 : K) • x by simp, dβ_smul_left]; ring

theorem dβ_sub_left (x y z : Fin n → K) : dβ d (x - y) z = dβ d x z - dβ d y z := by
  rw [sub_eq_add_neg, dβ_add_left, dβ_neg_left, ← sub_eq_add_neg]

theorem dβ_sub_right (x y z : Fin n → K) : dβ d x (y - z) = dβ d x y - dβ d x z := by
  rw [dβ_comm, dβ_sub_left, dβ_comm d y, dβ_comm d z]

theorem dβ_single_right (x : Fin n → K) (j : Fin n) :
    dβ d x (Pi.single j 1) = d j * x j := by
  simp only [dβ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- The reflection `x ↦ x - (2 β(x, w) / β(w, w)) w`. -/
def reflMat (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) K) i j - 2 / dβ d w w * w i * (d j * w j)

theorem reflMat_mulVec (w x : Fin n → K) :
    reflMat d w *ᵥ x = x - (2 * dβ d x w / dβ d w w) • w := by
  ext i
  simp only [reflMat, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dβ, Finset.mul_sum]
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {d}

theorem reflMat_mulVec_self {w : Fin n → K} (hw : dβ d w w ≠ 0) :
    reflMat d w *ᵥ w = -w := by
  rw [reflMat_mulVec, mul_div_assoc, div_self hw, mul_one, two_smul]; abel

theorem dβ_reflMat_left {w : Fin n → K} (hw : dβ d w w ≠ 0) (x : Fin n → K) :
    dβ d (reflMat d w *ᵥ x) w = -dβ d x w := by
  rw [reflMat_mulVec, dβ_sub_left, dβ_smul_left]
  field_simp
  ring

theorem reflMat_mul_self {w : Fin n → K} (hw : dβ d w w ≠ 0) : reflMat d w * reflMat d w = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, reflMat_mulVec d w (reflMat d w *ᵥ x),
    dβ_reflMat_left hw, reflMat_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem dβ_reflMat {w : Fin n → K} (hw : dβ d w w ≠ 0) (x y : Fin n → K) :
    dβ d (reflMat d w *ᵥ x) (reflMat d w *ᵥ y) = dβ d x y := by
  rw [reflMat_mulVec, reflMat_mulVec, dβ_sub_left, dβ_sub_right, dβ_sub_right, dβ_smul_left,
    dβ_smul_left, dβ_smul_right, dβ_smul_right, dβ_comm d w y]
  field_simp
  ring

/-- The reflection as an element of `GL`. -/
def reflGL {w : Fin n → K} (hw : dβ d w w ≠ 0) : GL (Fin n) K :=
  ⟨reflMat d w, reflMat d w, reflMat_mul_self hw, reflMat_mul_self hw⟩

theorem reflGL_val {w : Fin n → K} (hw : dβ d w w ≠ 0) :
    (reflGL hw : Matrix (Fin n) (Fin n) K) = reflMat d w := rfl


variable (d)

open scoped _root_.Classical in
/-- The support of a coordinate vector. -/
noncomputable def vsupp (v : Fin n → K) : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0

/-- Reflections in vectors supported on at most three coordinates. -/
def RS : Set (GL (Fin n) K) :=
  {r | ∃ w, ∃ hw : dβ d w w ≠ 0, (vsupp w).card ≤ 3 ∧ r = reflGL hw}

/-- `h` is the identity on the coordinates outside `T` (columns `j ∉ T` are `e_j`). -/
def FixOut (T : Finset (Fin n)) (h : GL (Fin n) K) : Prop :=
  ∀ i, ∀ j ∉ T, (h : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j

/-- `h` preserves `β`. -/
def Isom (h : GL (Fin n) K) : Prop :=
  ∀ x y, dβ d ((h : Matrix (Fin n) (Fin n) K) *ᵥ x) ((h : Matrix (Fin n) (Fin n) K) *ᵥ y) = dβ d x y

/-- A product of local reflections, preserving `β`, the identity outside `T`. -/
def Good (T : Finset (Fin n)) (h : GL (Fin n) K) : Prop :=
  h ∈ Subgroup.closure (RS d) ∧ Isom d h ∧ FixOut T h

variable {d}

theorem good_mul {T : Finset (Fin n)} {g h : GL (Fin n) K} (hg : Good d T g) (hh : Good d T h) :
    Good d T (g * h) := by
  refine ⟨mul_mem hg.1 hh.1, fun x y => ?_, fun i j hj => ?_⟩
  · simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hg.2.1, hh.2.1]
  · rw [Units.val_mul, Matrix.mul_apply]
    simp only [hh.2.2 _ j hj, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hg.2.2 i j hj, Matrix.one_apply]

theorem good_mono {T T' : Finset (Fin n)} (hT : T ⊆ T') {h : GL (Fin n) K} (hh : Good d T h) :
    Good d T' h :=
  ⟨hh.1, hh.2.1, fun i j hj => hh.2.2 i j fun h' => hj (hT h')⟩

theorem good_one (T : Finset (Fin n)) : Good d T 1 :=
  ⟨one_mem _, fun x y => by simp, fun i j _ => rfl⟩

theorem card_vsupp_le {v : Fin n → K} {B : Finset (Fin n)} (hv : ∀ j ∉ B, v j = 0) :
    (vsupp v).card ≤ B.card :=
  Finset.card_le_card fun j hj => by
    by_contra h
    simp only [vsupp, Finset.mem_filter] at hj
    exact hj.2 (hv j h)

theorem good_refl {B : Finset (Fin n)} (hB : B.card ≤ 3) {w : Fin n → K} (hwB : ∀ j ∉ B, w j = 0)
    (hw : dβ d w w ≠ 0) : Good d B (reflGL hw) := by
  refine ⟨Subgroup.subset_closure ⟨w, hw, (card_vsupp_le hwB).trans hB, rfl⟩, dβ_reflMat hw,
    fun i j hj => ?_⟩
  simp [reflGL_val, reflMat, hwB j hj]

theorem fixOut_mulVec {B : Finset (Fin n)} {h : GL (Fin n) K} (hh : FixOut B h)
    {u : Fin n → K} (hu : ∀ j ∈ B, u j = 0) : (h : Matrix (Fin n) (Fin n) K) *ᵥ u = u := by
  ext i
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ B
    · rw [hu i hi, mul_zero]
    · rw [hh i i hi, Matrix.one_apply_eq, one_mul]
  · intro j _ hji
    by_cases hj : j ∈ B
    · rw [hu j hj, mul_zero]
    · rw [hh i j hj, Matrix.one_apply_ne (Ne.symm hji), zero_mul]
  · simp

/-- **Equal norms are exchanged** (`tensor:odd-cubic-cohomology`): by `r_{w-u}` when `w - u` is anisotropic,
otherwise by `r_{w+u}` followed by `r_u` (`β(w+u, w+u) = 4 β(w, w)`). -/
theorem exists_swap (h2 : (2 : K) ≠ 0) {B : Finset (Fin n)} (hB : B.card ≤ 3) {w u : Fin n → K}
    (hwB : ∀ j ∉ B, w j = 0) (huB : ∀ j ∉ B, u j = 0) (hwu : dβ d w w = dβ d u u)
    (hu : dβ d u u ≠ 0) : ∃ h, Good d B h ∧ (h : Matrix (Fin n) (Fin n) K) *ᵥ w = u := by
  by_cases hm : dβ d (w - u) (w - u) = 0
  · have hp : dβ d (w + u) (w + u) ≠ 0 := by
      have e : dβ d (w + u) (w + u) = 4 * dβ d u u - dβ d (w - u) (w - u) := by
        simp only [dβ_add_left, dβ_add_right, dβ_sub_left, dβ_sub_right, dβ_comm d u w, hwu]
        ring
      rw [e, hm, sub_zero]
      exact mul_ne_zero (by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2) hu
    refine ⟨reflGL hu * reflGL hp, good_mul (good_refl hB huB hu)
      (good_refl hB (fun j hj => by simp [hwB j hj, huB j hj]) hp), ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, reflGL_val, reflGL_val, reflMat_mulVec d (w + u) w]
    have e : 2 * dβ d w (w + u) / dβ d (w + u) (w + u) = 1 := by
      rw [div_eq_one_iff_eq hp]
      simp only [dβ_add_left, dβ_add_right, dβ_comm d u w, hwu]
      ring
    rw [e, one_smul, show w - (w + u) = -u by abel, Matrix.mulVec_neg, reflMat_mulVec_self hu,
      neg_neg]
  · refine ⟨reflGL hm, good_refl hB (fun j hj => by simp [hwB j hj, huB j hj]) hm, ?_⟩
    rw [reflGL_val, reflMat_mulVec]
    have e : 2 * dβ d w (w - u) / dβ d (w - u) (w - u) = 1 := by
      rw [div_eq_one_iff_eq hm]
      simp only [dβ_sub_left, dβ_sub_right, dβ_comm d u w, hwu]
      ring
    rw [e, one_smul]
    abel


/-- `v` restricted to the coordinates in `B`. -/
def restr (v : Fin n → K) (B : Finset (Fin n)) : Fin n → K :=
  open scoped _root_.Classical in fun i => if i ∈ B then v i else 0

theorem dβ_restr (v : Fin n → K) (B : Finset (Fin n)) :
    dβ d (restr v B) (restr v B) = ∑ i ∈ B, d i * v i * v i := by
  classical
  simp only [dβ, restr]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)) (fun i hi => by
    simp [(Finset.mem_filter.1 hi).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

theorem dβ_eq_sum_vsupp (v : Fin n → K) : dβ d v v = ∑ i ∈ vsupp v, d i * v i * v i := by
  classical
  simp only [dβ, vsupp]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp_all

theorem mem_vsupp {v : Fin n → K} {i : Fin n} : i ∈ vsupp v ↔ v i ≠ 0 := by
  classical
  simp [vsupp]

/-- **An axis of the right square class** (`tensor:odd-cubic-cohomology`): if `a` is a nonzero square and `b`
a nonsquare in a finite field, every `q ≠ 0` is `c² a` or `c² b`. -/
theorem exists_axis [Fintype K] {a b q : K} (ha : IsSquare a) (ha0 : a ≠ 0) (hb : ¬IsSquare b)
    (hq : q ≠ 0) : ∃ k ∈ ({a, b} : Set K), ∃ c : K, c ≠ 0 ∧ q = c * c * k := by
  classical
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  have key : ∀ k, k ≠ 0 → IsSquare (q / k) → ∃ c : K, c ≠ 0 ∧ q = c * c * k := by
    rintro k hk ⟨c, hc⟩
    refine ⟨c, fun h => ?_, ?_⟩
    · rw [h, mul_zero, div_eq_zero_iff] at hc
      exact hc.elim hq hk
    · rw [← hc, div_mul_cancel₀ q hk]
  by_cases h1 : IsSquare (q / a)
  · exact ⟨a, by simp, key a ha0 h1⟩
  · refine ⟨b, by simp, key b hb0 ?_⟩
    by_contra h2
    have e1 := (quadraticChar_neg_one_iff_not_isSquare (F := K)).2 h1
    have e2 := (quadraticChar_neg_one_iff_not_isSquare (F := K)).2 h2
    have ea := (quadraticChar_one_iff_isSquare (F := K) ha0).2 ha
    have eb := (quadraticChar_neg_one_iff_not_isSquare (F := K)).2 hb
    have m1 : quadraticChar K (q / a * a) = quadraticChar K (q / a) * quadraticChar K a :=
      map_mul _ _ _
    have m2 : quadraticChar K (q / b * b) = quadraticChar K (q / b) * quadraticChar K b :=
      map_mul _ _ _
    rw [div_mul_cancel₀ q ha0] at m1
    rw [div_mul_cancel₀ q hb0] at m2
    rw [e1, ea] at m1
    rw [e2, eb] at m2
    rw [m1] at m2
    norm_num at m2


/-- The axis step on a block containing both square classes. -/
theorem exists_axis_block [Fintype K] (hd : ∀ i, d i ≠ 0) {B : Finset (Fin n)} {i₀ j₀ : Fin n}
    (hi₀ : i₀ ∈ B) (hj₀ : j₀ ∈ B) (hsq : IsSquare (d i₀)) (hns : ¬IsSquare (d j₀)) {q : K}
    (hq : q ≠ 0) : ∃ k ∈ B, ∃ c : K, c ≠ 0 ∧ q = c * c * d k := by
  obtain ⟨k, hk, c, hc, hqc⟩ := exists_axis hsq (hd i₀) hns hq
  rcases hk with rfl | hk
  · exact ⟨i₀, hi₀, c, hc, hqc⟩
  · rw [Set.mem_singleton_iff] at hk
    exact ⟨j₀, hj₀, c, hc, hk ▸ hqc⟩

/-- **A block reducing the support** (`tensor:odd-cubic-cohomology`): for `v` supported in `T` with at least
two nonzero coordinates and `β(v, v) ≠ 0`, where `T` contains both square classes, some block
`B ⊆ T` of at most three coordinates meets the support of `v` twice, and the restriction of `v`
to `B` has norm `c² d_k` for some `k ∈ B`, `c ≠ 0`. -/
theorem exists_block [Fintype K] (h2 : (2 : K) ≠ 0) (hd : ∀ i, d i ≠ 0) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card → (∃ i ∈ T, IsSquare (d i)) ∧ ∃ j ∈ T, ¬IsSquare (d j))
    {v : Fin n → K} (hvT : ∀ j ∉ T, v j = 0) (hv2 : 2 ≤ (vsupp v).card) (hvv : dβ d v v ≠ 0) :
    ∃ B ⊆ T, B.card ≤ 3 ∧ (∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0) ∧
      ∃ k ∈ B, ∃ c : K, c ≠ 0 ∧ dβ d (restr v B) (restr v B) = c * c * d k := by
  classical
  set S := vsupp v
  set x : Fin n → K := fun i => d i * v i * v i
  have hx0 : ∀ i ∈ S, x i ≠ 0 := fun i hi =>
    mul_ne_zero (mul_ne_zero (hd i) (mem_vsupp.1 hi)) (mem_vsupp.1 hi)
  have hST : S ⊆ T := fun i hi => by
    by_contra h; exact mem_vsupp.1 hi (hvT i h)
  have hvv' : ∑ i ∈ S, x i ≠ 0 := by rwa [← dβ_eq_sum_vsupp]
  obtain ⟨hTsq, hTns⟩ := hT (hv2.trans (Finset.card_le_card hST))
  -- a third support coordinate when a pair sums to zero
  have third : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j = 0 → ∃ l ∈ S, l ≠ i ∧ l ≠ j := by
    intro i hi j hj hij h0
    by_contra hcon
    push Not at hcon
    have hS : S = {i, j} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hl; by_contra h'; push Not at h'; exact h'.2 (hcon l hl h'.1)
      · rintro (rfl | rfl) <;> assumption
    apply hvv'
    rw [hS, Finset.sum_pair hij, h0]
  have sum2 : ∀ i j, i ≠ j → ∑ l ∈ ({i, j} : Finset (Fin n)), d l * v l * v l = x i + x j :=
    fun i j hij => Finset.sum_pair hij
  have sum3 : ∀ i j l, i ≠ j → l ≠ i → l ≠ j →
      ∑ m ∈ ({i, j, l} : Finset (Fin n)), d m * v m * v m = x i + x j + x l := by
    intro i j l hij hli hlj
    rw [Finset.sum_insert (by simp [hij, hli.symm]), Finset.sum_pair (Ne.symm hlj), add_assoc]
  have card3 : ∀ i j l : Fin n, ({i, j, l} : Finset (Fin n)).card ≤ 3 := fun i j l =>
    (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le j {l}; simp only [Finset.card_singleton] at this; omega)
  by_cases hcross : ∃ i ∈ S, ∃ j ∈ S, IsSquare (d i) ∧ ¬IsSquare (d j)
  · obtain ⟨i, hi, j, hj, hsi, hsj⟩ := hcross
    have hij : i ≠ j := fun h => hsj (h ▸ hsi)
    by_cases h0 : x i + x j = 0
    · obtain ⟨l, hl, hli, hlj⟩ := third i hi j hj hij h0
      have hq : x i + x j + x l ≠ 0 := by rw [h0, zero_add]; exact hx0 l hl
      obtain ⟨k, hk, c, hc, hqc⟩ := exists_axis_block hd (B := {i, j, l}) (by simp) (by simp)
        hsi hsj hq
      refine ⟨{i, j, l}, ?_, card3 i j l, ⟨i, by simp, j, by simp, hij, mem_vsupp.1 hi,
        mem_vsupp.1 hj⟩, k, hk, c, hc, by rw [dβ_restr, sum3 i j l hij hli hlj, hqc]⟩
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> exact hST ‹_›
    · obtain ⟨k, hk, c, hc, hqc⟩ := exists_axis_block hd (B := {i, j}) (by simp) (by simp)
        hsi hsj h0
      refine ⟨{i, j}, ?_, (Finset.card_pair hij).le.trans (by norm_num),
        ⟨i, by simp, j, by simp, hij, mem_vsupp.1 hi, mem_vsupp.1 hj⟩, k, hk, c, hc,
        by rw [dβ_restr, sum2 i j hij, hqc]⟩
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact hST ‹_›
  · push Not at hcross
    -- a pair in the support with nonzero sum
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hv2
    have hpair : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ x i + x j ≠ 0 := by
      by_cases h0 : x a + x b = 0
      · obtain ⟨l, hl, hla, hlb⟩ := third a ha b hb hab h0
        by_cases h1 : x a + x l = 0
        · refine ⟨b, hb, l, hl, Ne.symm hlb, fun h2' => ?_⟩
          have : (2 : K) * x a = 0 := by linear_combination h0 + h1 - h2'
          exact hx0 a ha ((mul_eq_zero.1 this).resolve_left h2)
        · exact ⟨a, ha, l, hl, Ne.symm hla, h1⟩
      · exact ⟨a, ha, b, hb, hab, h0⟩
    obtain ⟨i, hi, j, hj, hij, hq⟩ := hpair
    have hclass : ∀ m ∈ S, (IsSquare (d m) ↔ IsSquare (d i)) := fun m hm =>
      ⟨fun h => by_contra fun h' => h' (hcross m hm i hi h), fun h => by_contra fun h' =>
        h' (hcross i hi m hm h)⟩
    have hrest : ∀ m, m ∉ S → ∑ l ∈ ({i, j, m} : Finset (Fin n)), d l * v l * v l = x i + x j := by
      intro m hm
      have hmi : m ≠ i := fun h => hm (h ▸ hi)
      have hmj : m ≠ j := fun h => hm (h ▸ hj)
      have hvm : v m = 0 := by by_contra h; exact hm (mem_vsupp.2 h)
      rw [sum3 i j m hij hmi hmj]
      simp [x, hvm]
    have hsub : ∀ m ∈ T, ({i, j, m} : Finset (Fin n)) ⊆ T := fun m hm l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hST hi
      · exact hST hj
      · exact hm
    by_cases hsi : IsSquare (d i)
    · obtain ⟨m, hm, hsm⟩ := hTns
      have hmS : m ∉ S := fun h => hsm ((hclass m h).2 hsi)
      obtain ⟨k, hk, c, hc, hqc⟩ := exists_axis_block hd (B := {i, j, m}) (by simp) (by simp)
        hsi hsm hq
      exact ⟨{i, j, m}, hsub m hm, card3 i j m, ⟨i, by simp, j, by simp, hij, mem_vsupp.1 hi,
        mem_vsupp.1 hj⟩, k, hk, c, hc, by rw [dβ_restr, hrest m hmS, hqc]⟩
    · obtain ⟨m, hm, hsm⟩ := hTsq
      have hmS : m ∉ S := fun h => hsi ((hclass m h).1 hsm)
      obtain ⟨k, hk, c, hc, hqc⟩ := exists_axis_block hd (B := {i, j, m}) (by simp) (by simp)
        hsm hsi hq
      exact ⟨{i, j, m}, hsub m hm, card3 i j m, ⟨i, by simp, j, by simp, hij, mem_vsupp.1 hi,
        mem_vsupp.1 hj⟩, k, hk, c, hc, by rw [dβ_restr, hrest m hmS, hqc]⟩


theorem fixOut_iff {T : Finset (Fin n)} {g : GL (Fin n) K} :
    FixOut T g ↔ ∀ j ∉ T, (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  classical
  constructor
  · intro h j hj
    ext i
    rw [mulVec_single_one, Matrix.col_apply, h i j hj, Matrix.one_apply, Pi.single_apply]
  · intro h i j hj
    have := congrFun (h j hj) i
    rw [mulVec_single_one, Matrix.col_apply, Pi.single_apply] at this
    rw [this, Matrix.one_apply]

theorem dβ_single_single (i j : Fin n) :
    dβ d (Pi.single i 1) (Pi.single j 1) = if i = j then d i else 0 := by
  classical
  rw [dβ_single_right]
  by_cases h : i = j
  · subst h; simp
  · simp [Ne.symm h, h]

theorem dβ_single_self (i : Fin n) : dβ d (Pi.single i 1) (Pi.single i 1) = d i := by
  rw [dβ_single_single]; simp

/-- **Moving a vector of norm `d_t` to `e_t`** (`tensor:odd-cubic-cohomology`) by local reflections inside
`T`, by induction on the support. -/
theorem exists_move [Fintype K] (h2 : (2 : K) ≠ 0) (hd : ∀ i, d i ≠ 0) {T : Finset (Fin n)}
    (hT : 2 ≤ T.card → (∃ i ∈ T, IsSquare (d i)) ∧ ∃ j ∈ T, ¬IsSquare (d j)) {t : Fin n}
    (ht : t ∈ T) : ∀ s, ∀ v : Fin n → K, (vsupp v).card = s → (∀ j ∉ T, v j = 0) →
      dβ d v v = d t → ∃ h, Good d T h ∧ (h : Matrix (Fin n) (Fin n) K) *ᵥ v = Pi.single t 1 := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro v hs hvT hvv
  have hvv0 : dβ d v v ≠ 0 := hvv ▸ hd t
  have het : dβ d (Pi.single t 1) (Pi.single t 1) = d t := by rw [dβ_single_single]; simp
  by_cases hs2 : 2 ≤ s
  · obtain ⟨B, hBT, hB3, ⟨i, hi, j, hj, hij, hvi, hvj⟩, k, hk, c, hc, hwc⟩ :=
      exists_block h2 hd hT hvT (hs ▸ hs2) hvv0
    set w := restr v B
    set u : Fin n → K := c • Pi.single k 1
    have hwB : ∀ l ∉ B, w l = 0 := fun l hl => by simp [w, restr, hl]
    have huB : ∀ l ∉ B, u l = 0 := fun l hl => by
      simp [u, show l ≠ k from fun h => hl (h ▸ hk)]
    have huu : dβ d u u = c * c * d k := by
      rw [dβ_smul_left, dβ_smul_right, dβ_single_single]; simp; ring
    have hdk : d k ≠ 0 := hd k
    obtain ⟨h₁, hh₁, hh₁w⟩ := exists_swap h2 hB3 hwB huB (by rw [hwc, huu])
      (by rw [huu]; exact mul_ne_zero (mul_ne_zero hc hc) hdk)
    set v' := (h₁ : Matrix (Fin n) (Fin n) K) *ᵥ v
    have hv' : v' = u + (v - w) := by
      have e : v = w + (v - w) := by abel
      simp only [v']
      conv_lhs => rw [e]
      rw [Matrix.mulVec_add, hh₁w, fixOut_mulVec hh₁.2.2 (fun l hl => by simp [w, restr, hl])]
    have hsupp : vsupp v' ⊆ insert k (vsupp v \ B) := by
      intro l hl
      rw [mem_vsupp, hv'] at hl
      simp only [Finset.mem_insert, Finset.mem_sdiff, mem_vsupp]
      by_cases hlk : l = k
      · exact Or.inl hlk
      · right
        by_cases hlB : l ∈ B
        · exfalso; apply hl; simp [u, w, restr, hlB, hlk]
        · refine ⟨fun h0 => hl ?_, hlB⟩
          simp [u, w, restr, hlB, hlk, h0]
    have hcard : (vsupp v').card < s := by
      have h1 := Finset.card_le_card hsupp
      have h2' := Finset.card_insert_le k (vsupp v \ B)
      have h3 := Finset.card_sdiff_add_card_inter (vsupp v) B
      have h4 : 2 ≤ (vsupp v ∩ B).card := by
        refine Finset.one_lt_card.2 ⟨i, ?_, j, ?_, hij⟩ <;>
          simp only [Finset.mem_inter, mem_vsupp] <;> tauto
      omega
    have hv'T : ∀ l ∉ T, v' l = 0 := fun l hl => by
      have hlB : l ∉ B := fun h => hl (hBT h)
      rw [hv']
      simp [u, w, restr, hlB, show l ≠ k from fun h => hlB (h ▸ hk), hvT l hl]
    have hv'v' : dβ d v' v' = d t := by rw [hh₁.2.1, hvv]
    obtain ⟨h₂, hh₂, hh₂v⟩ := ih _ hcard v' rfl hv'T hv'v'
    refine ⟨h₂ * h₁, good_mul hh₂ (good_mono hBT hh₁), ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hh₂v]
  · interval_cases s
    · exfalso
      apply hvv0
      rw [dβ_eq_sum_vsupp, Finset.card_eq_zero.1 hs, Finset.sum_empty]
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hs
      have hkv : v k ≠ 0 := mem_vsupp.1 (hk ▸ Finset.mem_singleton_self k)
      have hkT : k ∈ T := by by_contra h; exact hkv (hvT k h)
      have hvB : ∀ l ∉ ({k, t} : Finset (Fin n)), v l = 0 := fun l hl => by
        by_contra h
        have : l ∈ vsupp v := mem_vsupp.2 h
        rw [hk] at this
        exact hl (by simp [Finset.mem_singleton.1 this])
      obtain ⟨h, hh, hhv⟩ := exists_swap (u := Pi.single t 1) h2
        ((Finset.card_insert_le _ _).trans (by simp)) hvB (fun l hl => by
          have : l ≠ t := fun h' => hl (by simp [h'])
          simp [this]) (hvv.trans het.symm) (het ▸ hd t)
      refine ⟨h, good_mono (fun l hl => ?_) hh, hhv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hkT
      · exact ht

/-- **Generation by local reflections** (`tensor:odd-cubic-cohomology`): for a diagonal form `β` with both
square classes among the `d_i`, every isometry is a product of reflections in vectors supported on
at most three coordinates. Induction on the coordinates `T` outside which `g` is the identity;
`T` keeps both classes until it has at most two elements. -/
theorem isom_mem_closure [Fintype K] (h2 : (2 : K) ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hsq : ∃ i, IsSquare (d i)) (hns : ∃ j, ¬IsSquare (d j)) (g : GL (Fin n) K)
    (hg : Isom d g) : g ∈ Subgroup.closure (RS d) := by
  classical
  suffices H : ∀ m, ∀ T : Finset (Fin n), T.card = m →
      (2 ≤ T.card → (∃ i ∈ T, IsSquare (d i)) ∧ ∃ j ∈ T, ¬IsSquare (d j)) →
      ∀ g : GL (Fin n) K, Isom d g → FixOut T g → g ∈ Subgroup.closure (RS d) by
    obtain ⟨i, hi⟩ := hsq
    obtain ⟨j, hj⟩ := hns
    exact H _ Finset.univ rfl (fun _ => ⟨⟨i, Finset.mem_univ _, hi⟩, j, Finset.mem_univ _, hj⟩) g hg
      (fun i j hj => absurd (Finset.mem_univ j) hj)
  intro m
  induction m with
  | zero =>
    intro T hT _ g _ hgT
    rw [Finset.card_eq_zero] at hT
    subst hT
    have : g = 1 := Units.ext (Matrix.ext fun i j => hgT i j (Finset.notMem_empty j))
    rw [this]; exact one_mem _
  | succ m ih =>
    intro T hT hcond g hg hgT
    -- a coordinate whose removal keeps both classes
    obtain ⟨t, ht, hcond'⟩ : ∃ t ∈ T, 2 ≤ (T.erase t).card →
        (∃ i ∈ T.erase t, IsSquare (d i)) ∧ ∃ j ∈ T.erase t, ¬IsSquare (d j) := by
      by_cases h3 : 3 ≤ T.card
      · obtain ⟨⟨i, hiT, hi⟩, j, hjT, hj⟩ := hcond (by omega)
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        by_cases hi' : ∃ i' ∈ T, i' ≠ i ∧ IsSquare (d i')
        · obtain ⟨i', hi'T, hi'i, hi'⟩ := hi'
          exact ⟨i, hiT, fun _ => ⟨⟨i', Finset.mem_erase.2 ⟨hi'i, hi'T⟩, hi'⟩, j,
            Finset.mem_erase.2 ⟨Ne.symm hij, hjT⟩, hj⟩⟩
        by_cases hj' : ∃ j' ∈ T, j' ≠ j ∧ ¬IsSquare (d j')
        · obtain ⟨j', hj'T, hj'j, hj'⟩ := hj'
          exact ⟨j, hjT, fun _ => ⟨⟨i, Finset.mem_erase.2 ⟨hij, hiT⟩, hi⟩, j',
            Finset.mem_erase.2 ⟨hj'j, hj'T⟩, hj'⟩⟩
        exfalso
        push Not at hi' hj'
        have : T ⊆ {i, j} := fun l hl => by
          by_cases hl' : IsSquare (d l)
          · by_contra h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; push Not at h
            exact h.1 (by_contra fun h' => (hi' l hl h') hl' |>.elim)
          · by_contra h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; push Not at h
            exact h.2 (by_contra fun h' => hl' (hj' l hl h'))
        have := Finset.card_le_card this
        have := Finset.card_insert_le i {j}
        simp at this
        omega
      · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
        exact ⟨t, ht, fun h => by rw [Finset.card_erase_of_mem ht] at h; omega⟩
    set v := (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single t 1
    have hcol : ∀ l ∉ T, (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single l 1 = Pi.single l 1 :=
      fixOut_iff.1 hgT
    have hvT : ∀ l ∉ T, v l = 0 := fun l hl => by
      have h1 := hg (Pi.single t 1) (Pi.single l 1)
      have htl : t ≠ l := fun h => hl (h ▸ ht)
      rw [hcol l hl, dβ_single_single, dβ_single_right] at h1
      simp only [htl, ite_false] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hd l)
    have hvv : dβ d v v = d t := by rw [hg, dβ_single_single]; simp
    obtain ⟨h, hh, hhv⟩ := exists_move h2 hd hcond ht _ v rfl hvT hvv
    have hg' : h * g ∈ Subgroup.closure (RS d) := by
      refine ih (T.erase t) (by rw [Finset.card_erase_of_mem ht]; omega) hcond' (h * g)
        (fun x y => by simp only [Units.val_mul, ← Matrix.mulVec_mulVec]; rw [hh.2.1, hg])
        (fixOut_iff.2 fun l hl => ?_)
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      by_cases hlt : l = t
      · subst hlt; exact hhv
      · have hlT : l ∉ T := fun h' => hl (Finset.mem_erase.2 ⟨hlt, h'⟩)
        rw [hcol l hlT]
        exact fixOut_iff.1 hh.2.2 l hlT
    have : g = h⁻¹ * (h * g) := by group
    rw [this]
    exact mul_mem (inv_mem hh.1) hg'

end DiagRefl


section Transfer

variable {K : Type} [Field K] {n : ℕ}

theorem mulVec_eq_sum_colv (P : GL (Fin n) K) (x : Fin n → K) :
    (P : Matrix (Fin n) (Fin n) K) *ᵥ x = ∑ i, x i • colv P i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin n → K) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], Matrix.mulVec_smul]

/-- In an orthogonal basis `P`, the polar form is `2 β` for `d_i = Q(P e_i)`. -/
theorem polar_mulVec (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (x y : Fin n → K) :
    QuadraticMap.polar Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ x)
      ((P : Matrix (Fin n) (Fin n) K) *ᵥ y) = 2 * dβ (fun i => Q (colv P i)) x y := by
  rw [← QuadraticMap.polarBilin_apply_apply, mulVec_eq_sum_colv, mulVec_eq_sum_colv, map_sum]
  simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply]
  rw [dβ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hP j i hji]; ring) (by simp),
    QuadraticMap.polar_self]
  ring

theorem Q_mulVec (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (x : Fin n → K) :
    Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ x) = dβ (fun i => Q (colv P i)) x x := by
  have h := polar_mulVec Q P hP x x
  rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ h2 h

theorem mulVec_inv_mulVec (P : GL (Fin n) K) (x : Fin n → K) :
    (P : Matrix (Fin n) (Fin n) K) *ᵥ (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-- The coordinate norms are nonzero. -/
theorem Q_colv_ne_zero (Q : QuadraticForm K (Fin n → K))
    (hQ : (ClForm.orthogonal Q).Valid) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) (i : Fin n) :
    Q (colv P i) ≠ 0 := by
  intro h0
  have hz : colv P i = 0 := hQ.1 _ fun y => by
    rw [QuadraticMap.polarBilin_apply_apply, ← mulVec_inv_mulVec P y, colv,
      polar_mulVec Q P hP, dβ_comm, dβ_single_right, h0]
    ring
  have := congrArg (fun v => ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) hz
  simp only [colv, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this
  simpa using congrFun this i

/-- An isometry of `Q`, in the basis `P`, preserves `β`. -/
theorem isom_conj (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) {g : GL (Fin n) K}
    (hg : g ∈ oG Q) : Isom (fun i => Q (colv P i)) (P⁻¹ * g * P) := by
  intro x y
  have hpol := Alg.polar_isometry hg ((P : Matrix (Fin n) (Fin n) K) *ᵥ x)
    ((P : Matrix (Fin n) (Fin n) K) *ᵥ y)
  have e : ∀ z, (P : Matrix (Fin n) (Fin n) K) *ᵥ ((P⁻¹ * g * P : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ z =
      (g : Matrix (Fin n) (Fin n) K) *ᵥ ((P : Matrix (Fin n) (Fin n) K) *ᵥ z) := fun z => by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, mulVec_inv_mulVec]
  have h := polar_mulVec Q P hP (((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x)
    (((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ y)
  rw [e, e, hpol, polar_mulVec Q P hP] at h
  exact (mul_left_cancel₀ h2 h).symm


/-- A reflection `x ↦ x - (b_Q(x, v)/Q(v)) v` is an isometry. -/
theorem refl_mem_oG (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K} {v : Fin n → K}
    (hv : Q v ≠ 0) (hg : ∀ x, (g : Matrix (Fin n) (Fin n) K) *ᵥ x =
      x - (QuadraticMap.polar Q x v / Q v) • v) : g ∈ oG Q := by
  intro x
  rw [hg, sub_eq_add_neg, ← neg_smul]
  have e : Q (x + (-(QuadraticMap.polar Q x v / Q v)) • v) =
      Q x + Q ((-(QuadraticMap.polar Q x v / Q v)) • v) +
        QuadraticMap.polar Q x ((-(QuadraticMap.polar Q x v / Q v)) • v) := by
    simp only [QuadraticMap.polar]; ring
  rw [e, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem det_reflMat (d : Fin n → K) {w : Fin n → K} (hw : dβ d w w ≠ 0) :
    (reflMat d w).det = -1 := by
  set A : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => w i
  set B : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j => 2 / dβ d w w * (d j * w j)
  have e : reflMat d w = 1 - A * B := by
    ext i j
    simp only [reflMat, A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply,
      Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [e, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  have e2 : (B * A) 0 0 = 2 := by
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [show (∑ j, 2 / dβ d w w * (d j * w j) * w j) = 2 / dβ d w w * dβ d w w by
      rw [dβ, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    field_simp
  rw [Matrix.sub_apply, e2, Matrix.one_apply_eq]
  norm_num

/-- The conjugate `P r_w P⁻¹` is the reflection of `Q` in `P w`. -/
theorem conjRefl_mulVec (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0) {w : Fin n → K}
    (hw : dβ (fun i => Q (colv P i)) w w ≠ 0) (x : Fin n → K) :
    ((P * reflGL hw * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x =
      x - (QuadraticMap.polar Q x ((P : Matrix (Fin n) (Fin n) K) *ᵥ w) /
        Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ w)) • ((P : Matrix (Fin n) (Fin n) K) *ᵥ w) := by
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec, reflGL_val, reflMat_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_inv_mulVec]
  congr 2
  rw [Q_mulVec h2 Q P hP]
  conv_rhs => rw [← mulVec_inv_mulVec P x, polar_mulVec Q P hP]

theorem conjRefl_isLocal (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K) {w : Fin n → K}
    (hw : dβ (fun i => Q (colv P i)) w w ≠ 0) : IsLocal P (vsupp w) (P * reflGL hw * P⁻¹) := by
  intro i j hij
  have e : P⁻¹ * (P * reflGL hw * P⁻¹) * P = reflGL hw := by group
  rw [e, reflGL_val]
  rcases hij with hi | hj
  · have : w i = 0 := by by_contra h; exact hi (mem_vsupp.2 h)
    simp [reflMat, this]
  · have : w j = 0 := by by_contra h; exact hj (mem_vsupp.2 h)
    simp [reflMat, this]

theorem det_conjRefl (Q : QuadraticForm K (Fin n → K)) (P : GL (Fin n) K) {w : Fin n → K}
    (hw : dβ (fun i => Q (colv P i)) w w ≠ 0) :
    Matrix.GeneralLinearGroup.det (P * reflGL hw * P⁻¹) = -1 := by
  rw [map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, reflGL_val, det_reflMat _ hw, Units.val_neg,
    Units.val_one]


/-- The polar form in matrix form: `b_Q(x, y) = x ⬝ (B y)`. -/
theorem polar_eq_dot (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    QuadraticMap.polar Q x y =
      x ⬝ᵥ (LinearMap.toMatrix₂' K (QuadraticMap.polarBilin Q) *ᵥ y) := by
  rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix',
    QuadraticMap.polarBilin_apply_apply]

/-- **The spinor norm of a reflection** (`tensor:odd-cubic-cohomology`): the Wall form of
`x ↦ x - (b_Q(x, v)/Q(v)) v` on `im(I - g) = K v` has the square class of `Q(v)`. -/
theorem isSquare_wallDet_refl [Fintype K] (Q : QuadraticForm K (Fin n → K))
    (hQ : (ClForm.orthogonal Q).Valid) {g : GL (Fin n) K} {v : Fin n → K} (hv : Q v ≠ 0)
    (hg : ∀ x, (g : Matrix (Fin n) (Fin n) K) *ᵥ x = x - (QuadraticMap.polar Q x v / Q v) • v) :
    IsSquare (wallDet Q g) ↔ IsSquare (Q v) := by
  classical
  have hgO := refl_mem_oG Q hv hg
  set B := LinearMap.toMatrix₂' K (QuadraticMap.polarBilin Q)
  obtain ⟨j₀, hj₀⟩ : ∃ j, QuadraticMap.polar Q (Pi.single j 1) v ≠ 0 := by
    by_contra h
    push Not at h
    have hBv : B *ᵥ v = 0 := funext fun j => by
      have := h j
      rwa [polar_eq_dot, single_one_dotProduct] at this
    apply hv
    have : v = 0 := hQ.2 v fun x => by
      rw [QuadraticMap.polarBilin_apply_apply, polar_eq_dot, hBv, dotProduct_zero]
    rw [this, QuadraticMap.map_zero]
  set c := QuadraticMap.polar Q (Pi.single j₀ 1) v / Q v
  have hc : c ≠ 0 := div_ne_zero hj₀ hv
  have hcol : ∀ j, (1 - (g : Matrix (Fin n) (Fin n) K)).col j =
      (QuadraticMap.polar Q (Pi.single j 1) v / Q v) • v := fun j => by
    rw [← mulVec_single_one, Matrix.sub_mulVec, Matrix.one_mulVec, hg]; abel
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, QuadraticMap.map_zero])
  rw [Alg.isSquare_wallDet_iff hgO B (polar_eq_dot Q) (r := 1) (fun _ => j₀)]
  · rw [Matrix.det_fin_one, Matrix.of_apply, Matrix.mul_apply]
    have e : ∑ k, B j₀ k * (1 - (g : Matrix (Fin n) (Fin n) K)) k j₀ =
        QuadraticMap.polar Q (Pi.single j₀ 1) v * c := by
      rw [polar_eq_dot, single_one_dotProduct]
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.col_apply (1 - (g : Matrix (Fin n) (Fin n) K)) j₀ k, hcol j₀]
      simp only [Pi.smul_apply, smul_eq_mul, c, B]
      ring
    rw [e]
    have e2 : QuadraticMap.polar Q (Pi.single j₀ 1) v * c =
        QuadraticMap.polar Q (Pi.single j₀ 1) v * (Q v)⁻¹ * QuadraticMap.polar Q (Pi.single j₀ 1) v := by
      simp only [c]; ring
    rw [e2, Alg.isSquare_mul_self_mul_iff hj₀, isSquare_inv]
  · rw [linearIndependent_unique_iff]
    change (1 - (g : Matrix (Fin n) (Fin n) K)).col j₀ ≠ 0
    rw [hcol j₀]
    exact smul_ne_zero hc hv0
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨Pi.single j₀ 1, by rw [Matrix.toLin'_apply, mulVec_single_one]⟩
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hg, sub_sub_cancel]
      have : v = c⁻¹ • (1 - (g : Matrix (Fin n) (Fin n) K)).col j₀ := by
        rw [hcol j₀, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

end Transfer

section Local

variable {K : Type} [Field K] {n : ℕ}

theorem isLocal_mono {P : GL (Fin n) K} {B B' : Finset (Fin n)} (hB : B ⊆ B') {g : GL (Fin n) K}
    (hg : IsLocal P B g) : IsLocal P B' g := fun i j hij =>
  hg i j (hij.imp (fun h h' => h (hB h')) (fun h h' => h (hB h')))

theorem isLocal_mul {P : GL (Fin n) K} {B : Finset (Fin n)} {g h : GL (Fin n) K}
    (hg : IsLocal P B g) (hh : IsLocal P B h) : IsLocal P B (g * h) := by
  intro i j hij
  have e : P⁻¹ * (g * h) * P = (P⁻¹ * g * P) * (P⁻¹ * h * P) := by group
  rw [e, Units.val_mul, Matrix.mul_apply]
  rcases hij with hi | hj
  · simp only [hg i _ (Or.inl hi), Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hh i j (Or.inl hi)
  · simp only [hh _ j (Or.inr hj), Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hg i j (Or.inr hj), Matrix.one_apply]

theorem isLocal_inv {P : GL (Fin n) K} {B : Finset (Fin n)} {g : GL (Fin n) K}
    (hg : IsLocal P B g) : IsLocal P B g⁻¹ := by
  intro i j hij
  have e : P⁻¹ * g⁻¹ * P = (P⁻¹ * g * P)⁻¹ := by group
  rw [e]
  rcases hij with hi | hj
  · have hX : ∀ k, ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i k =
        (1 : Matrix (Fin n) (Fin n) K) i k := fun k => hg i k (Or.inl hi)
    have h1 : (((P⁻¹ * g * P) * (P⁻¹ * g * P)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j =
        (1 : Matrix (Fin n) (Fin n) K) i j := by rw [mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, Matrix.mul_apply] at h1
    simp only [hX, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at h1
    rw [h1, Matrix.one_apply]
  · have hX : ∀ k, ((P⁻¹ * g * P : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k j =
        (1 : Matrix (Fin n) (Fin n) K) k j := fun k => hg k j (Or.inr hj)
    have h1 : (((P⁻¹ * g * P)⁻¹ * (P⁻¹ * g * P) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j =
        (1 : Matrix (Fin n) (Fin n) K) i j := by rw [inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, Matrix.mul_apply] at h1
    simp only [hX, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    rw [h1, Matrix.one_apply]

theorem isLocal_one (P : GL (Fin n) K) (B : Finset (Fin n)) : IsLocal P B 1 := fun i j _ => by
  simp

end Local

section Schreier

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

omit [Fintype K] in
theorem two_ne_zero_of_charP {p : ℕ} [CharP K p] (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  rcases (Nat.dvd_prime Nat.prime_two).1 h' with h1 | h1
  · subst h1
    exact one_ne_zero ((CharP.cast_eq_zero_iff K 1 1).2 dvd_rfl ▸ Nat.cast_one.symm)
  · exact hp h1

open scoped _root_.Classical in
/-- **Generation of `Ω(Q)` by elements on at most five coordinates** (`tensor:odd-cubic-cohomology`), from
the generation of `O(Q)` by reflections on at most three coordinates (`isom_mem_closure`, in the
basis `P`), `Ω(Q) = ker(det, sp)` ([Taylor92, Thm 11.51], `Cited.taylor92_omega_odd`) and the
multiplicativity of the spinor norm (`Cited.taylor92_spinor_mul`): with the transversal
`1, r₀, r₁, r₀ r₁` of coordinate reflections of the two square classes, a product
`s₁ ⋯ s_m ∈ Ω(Q)` of local reflections is the product of the Schreier generators
`t_{k-1} s_k t_k⁻¹`, each in `Ω(Q)` and supported on at most `3 + 2` coordinates. -/
theorem omega_gens {p : ℕ} [CharP K p] (hp : p ≠ 2)
    (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) (P : GL (Fin n) K)
    (hP : ∀ i j, i ≠ j → QuadraticMap.polar Q (colv P i) (colv P j) = 0)
    (hsq : ∃ i, IsSquare (Q (colv P i))) (hns : ∃ i, ¬IsSquare (Q (colv P i))) :
    ∀ g ∈ omegaG Q, g ∈ Subgroup.closure {g | g ∈ omegaG Q ∧ ∃ B : Finset (Fin n),
      B.card ≤ 5 ∧ IsLocal P B g} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp
  set d : Fin n → K := fun i => Q (colv P i)
  have hd : ∀ i, d i ≠ 0 := Q_colv_ne_zero Q hQ P hP
  set G5 : Set (GL (Fin n) K) :=
    {g | g ∈ omegaG Q ∧ ∃ B : Finset (Fin n), B.card ≤ 5 ∧ IsLocal P B g}
  set χ : GL (Fin n) K → Prop := fun g => IsSquare (wallDet Q g)
  have hmul : ∀ {g h}, g ∈ oG Q → h ∈ oG Q → (χ (g * h) ↔ (χ g ↔ χ h)) := fun hg hh =>
    Cited.taylor92_spinor_mul hp Q hQ hS hg hh
  have hχ1 : χ 1 := by
    have := hmul (one_mem (oG Q)) (one_mem (oG Q))
    rw [mul_one] at this
    exact this.2 Iff.rfl
  have hχinv : ∀ {g}, g ∈ oG Q → (χ g⁻¹ ↔ χ g) := fun {g} hg => by
    have := hmul hg (inv_mem hg)
    rw [mul_inv_cancel] at this
    exact (this.1 hχ1).symm
  have hΩ := Cited.taylor92_omega_odd hp Q hQ hS
  have hneg : (-1 : Kˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at this
    exact h2 (by linear_combination -this)
  -- the reflections of `Q` in the basis `P`
  set SQ : Set (GL (Fin n) K) := (fun r => P * r * P⁻¹) '' RS d
  have hSQ : ∀ s ∈ SQ, s ∈ oG Q ∧ Matrix.GeneralLinearGroup.det s = -1 ∧ s⁻¹ = s ∧
      ∃ B : Finset (Fin n), B.card ≤ 3 ∧ IsLocal P B s := by
    rintro _ ⟨_, ⟨w, hw, hw3, rfl⟩, rfl⟩
    have hQv : Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ w) ≠ 0 := by rw [Q_mulVec h2 Q P hP]; exact hw
    refine ⟨refl_mem_oG Q hQv (conjRefl_mulVec h2 Q P hP hw), det_conjRefl Q P hw, ?_,
      vsupp w, hw3, conjRefl_isLocal Q P hw⟩
    have : (reflGL hw)⁻¹ = reflGL hw := Units.ext rfl
    show (P * reflGL hw * P⁻¹)⁻¹ = P * reflGL hw * P⁻¹
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, this, mul_assoc]
  have hSQχ : ∀ {w : Fin n → K} (hw : dβ d w w ≠ 0),
      (χ (P * reflGL hw * P⁻¹) ↔ IsSquare (dβ d w w)) := fun {w} hw => by
    have hQv : Q ((P : Matrix (Fin n) (Fin n) K) *ᵥ w) ≠ 0 := by rw [Q_mulVec h2 Q P hP]; exact hw
    have := isSquare_wallDet_refl Q hQ hQv (conjRefl_mulVec h2 Q P hP hw)
    rwa [Q_mulVec h2 Q P hP] at this
  -- `O(Q)` is generated by `SQ`
  have hgen : ∀ g ∈ oG Q, g ∈ Subgroup.closure SQ := by
    intro g hg
    have h1 := isom_mem_closure h2 hd hsq hns _ (isom_conj h2 Q P hP hg)
    have key : ∀ x ∈ Subgroup.closure (RS d), P * x * P⁻¹ ∈ Subgroup.closure SQ := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy => exact Subgroup.subset_closure ⟨y, hy, rfl⟩
      | one => simp
      | mul a b _ _ ha hb =>
        have : P * (a * b) * P⁻¹ = (P * a * P⁻¹) * (P * b * P⁻¹) := by group
        rw [this]; exact mul_mem ha hb
      | inv a _ ha =>
        have : P * a⁻¹ * P⁻¹ = (P * a * P⁻¹)⁻¹ := by group
        rw [this]; exact inv_mem ha
    have := key _ h1
    rwa [show P * (P⁻¹ * g * P) * P⁻¹ = g by group] at this
  -- the transversal
  obtain ⟨i₀, hi₀⟩ := hsq
  obtain ⟨i₁, hi₁⟩ := hns
  have hw₀ : dβ d (Pi.single i₀ 1) (Pi.single i₀ 1) ≠ 0 := by
    rw [dβ_single_self]; exact hd i₀
  have hw₁ : dβ d (Pi.single i₁ 1) (Pi.single i₁ 1) ≠ 0 := by
    rw [dβ_single_self]; exact hd i₁
  have hvs : ∀ i : Fin n, (vsupp (Pi.single i (1 : K))).card ≤ 3 := fun i =>
    (card_vsupp_le (B := {i}) fun j hj => by
      simp [show j ≠ i from fun h => hj (by simp [h])]).trans (by simp)
  set r₀ := P * reflGL hw₀ * P⁻¹
  set r₁ := P * reflGL hw₁ * P⁻¹
  have hr₀ : r₀ ∈ SQ := ⟨_, ⟨_, hw₀, hvs i₀, rfl⟩, rfl⟩
  have hr₁ : r₁ ∈ SQ := ⟨_, ⟨_, hw₁, hvs i₁, rfl⟩, rfl⟩
  have hχr₀ : χ r₀ := (hSQχ hw₀).2 (by rw [dβ_single_self]; exact hi₀)
  have hχr₁ : ¬χ r₁ := fun h => hi₁ (by
    have := (hSQχ hw₁).1 h; rwa [dβ_single_self] at this)
  have hloc : ∀ (i : Fin n) (hw : dβ d (Pi.single i 1) (Pi.single i 1) ≠ 0), i ∈ ({i₀, i₁} : Finset (Fin n)) →
      IsLocal P {i₀, i₁} (P * reflGL hw * P⁻¹) := fun i hw hi =>
    isLocal_mono (fun j hj => by
      have hj' := mem_vsupp.1 hj
      have : j = i := by by_contra h; exact hj' (by simp [h])
      rw [this]; exact hi) (conjRefl_isLocal Q P hw)
  have hl₀ : IsLocal P {i₀, i₁} r₀ := hloc i₀ hw₀ (by simp)
  have hl₁ : IsLocal P {i₀, i₁} r₁ := hloc i₁ hw₁ (by simp)
  let rep : GL (Fin n) K → GL (Fin n) K := fun x =>
    if Matrix.GeneralLinearGroup.det x = 1 then (if χ x then 1 else r₀ * r₁)
    else (if χ x then r₀ else r₁)
  have hr₀O := (hSQ r₀ hr₀).1
  have hr₁O := (hSQ r₁ hr₁).1
  have hrd₀ := (hSQ r₀ hr₀).2.1
  have hrd₁ := (hSQ r₁ hr₁).2.1
  have hrep : ∀ x, (Matrix.GeneralLinearGroup.det x = 1 ∨ Matrix.GeneralLinearGroup.det x = -1) →
      rep x ∈ oG Q ∧ Matrix.GeneralLinearGroup.det (rep x) = Matrix.GeneralLinearGroup.det x ∧
      (χ (rep x) ↔ χ x) ∧ IsLocal P {i₀, i₁} (rep x) := by
    intro x hx
    by_cases h1 : Matrix.GeneralLinearGroup.det x = 1
    · by_cases hc : χ x
      · have hr : rep x = 1 := by simp [rep, h1, hc]
        rw [hr]
        exact ⟨one_mem _, by rw [map_one, h1], ⟨fun _ => hc, fun _ => hχ1⟩, isLocal_one P _⟩
      · have hr : rep x = r₀ * r₁ := by simp [rep, h1, hc]
        rw [hr]
        refine ⟨mul_mem hr₀O hr₁O, by rw [map_mul, hrd₀, hrd₁, h1]; simp, ?_,
          isLocal_mul hl₀ hl₁⟩
        rw [hmul hr₀O hr₁O]
        tauto
    · have h1' : Matrix.GeneralLinearGroup.det x = -1 := hx.resolve_left h1
      by_cases hc : χ x
      · have hr : rep x = r₀ := by simp [rep, h1, hc]
        rw [hr]
        exact ⟨hr₀O, by rw [hrd₀, h1'], ⟨fun _ => hc, fun _ => hχr₀⟩, hl₀⟩
      · have hr : rep x = r₁ := by simp [rep, h1, hc]
        rw [hr]
        exact ⟨hr₁O, by rw [hrd₁, h1'], ⟨fun h => absurd h hχr₁, fun h => absurd h hc⟩, hl₁⟩
  have hdet_mul : ∀ {x : GL (Fin n) K}, (Matrix.GeneralLinearGroup.det x = 1 ∨
      Matrix.GeneralLinearGroup.det x = -1) → ∀ s ∈ SQ, (Matrix.GeneralLinearGroup.det (x * s) = 1 ∨
      Matrix.GeneralLinearGroup.det (x * s) = -1) := fun {x} hx s hs => by
    rw [map_mul, (hSQ s hs).2.1]
    rcases hx with h | h <;> rw [h] <;> simp
  -- the Schreier generators
  have hstep : ∀ x ∈ oG Q, (Matrix.GeneralLinearGroup.det x = 1 ∨
      Matrix.GeneralLinearGroup.det x = -1) → ∀ s ∈ SQ, rep x * s * (rep (x * s))⁻¹ ∈ G5 := by
    intro x hxO hx s hs
    obtain ⟨hsO, hsd, -, B, hB, hsl⟩ := hSQ s hs
    obtain ⟨hrO, hrd, hrχ, hrl⟩ := hrep x hx
    obtain ⟨hrO', hrd', hrχ', hrl'⟩ := hrep (x * s) (hdet_mul hx s hs)
    have hγO : rep x * s * (rep (x * s))⁻¹ ∈ oG Q := mul_mem (mul_mem hrO hsO) (inv_mem hrO')
    refine ⟨?_, B ∪ {i₀, i₁}, (Finset.card_union_le _ _).trans (by
      have := Finset.card_insert_le i₀ {i₁}; simp only [Finset.card_singleton] at this; omega),
      isLocal_mul (isLocal_mul (isLocal_mono Finset.subset_union_right hrl)
        (isLocal_mono Finset.subset_union_left hsl))
        (isLocal_inv (isLocal_mono Finset.subset_union_right hrl'))⟩
    have hmem : rep x * s * (rep (x * s))⁻¹ ∈ detSpinKer Q := by
      refine ⟨hγO, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, hrd, hrd', map_mul, hsd]
        group
      · change χ _
        rw [hmul (mul_mem hrO hsO) (inv_mem hrO'), hmul hrO hsO, hχinv hrO', hrχ', hrχ,
          hmul hxO hsO]
    rw [← SetLike.mem_coe, hΩ]
    exact hmem
  have hind : ∀ x ∈ Subgroup.closure SQ, x ∈ oG Q ∧ (Matrix.GeneralLinearGroup.det x = 1 ∨
      Matrix.GeneralLinearGroup.det x = -1) ∧ x * (rep x)⁻¹ ∈ Subgroup.closure G5 := by
    intro x hx
    induction hx using Subgroup.closure_induction_right with
    | one =>
      refine ⟨one_mem _, Or.inl (map_one _), ?_⟩
      have hr : rep 1 = 1 := by simp [rep, hχ1]
      rw [hr, inv_one, mul_one]
      exact one_mem _
    | mul_right x _ s hs ih =>
      obtain ⟨hxO, hxd, hxc⟩ := ih
      refine ⟨mul_mem hxO (hSQ s hs).1, hdet_mul hxd s hs, ?_⟩
      have e : x * s * (rep (x * s))⁻¹ = (x * (rep x)⁻¹) * (rep x * s * (rep (x * s))⁻¹) := by
        group
      rw [e]
      exact mul_mem hxc (Subgroup.subset_closure (hstep x hxO hxd s hs))
    | mul_inv_cancel x _ s hs ih =>
      rw [(hSQ s hs).2.2.1]
      obtain ⟨hxO, hxd, hxc⟩ := ih
      refine ⟨mul_mem hxO (hSQ s hs).1, hdet_mul hxd s hs, ?_⟩
      have e : x * s * (rep (x * s))⁻¹ = (x * (rep x)⁻¹) * (rep x * s * (rep (x * s))⁻¹) := by
        group
      rw [e]
      exact mul_mem hxc (Subgroup.subset_closure (hstep x hxO hxd s hs))
  intro g hg
  have hg' : g ∈ detSpinKer Q := by rw [← hΩ]; exact hg
  obtain ⟨hgO, hgd, hgχ⟩ := hg'
  obtain ⟨-, -, hgc⟩ := hind g (hgen g hgO)
  have hgχ' : χ g := hgχ
  have hrep1 : rep g = 1 := by simp [rep, hgd, hgχ']
  rwa [hrep1, inv_one, mul_one] at hgc

end Schreier

end GroupIso.Classical.P6bOddImg
