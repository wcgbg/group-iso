import GroupIso.ThreeTensor.Alg3.W20Ax.Gen
import GroupIso.Classical.W4SqR.URoot

/-!
# Standard coordinates for the special unitary groups

Helpers (wave 22, key `Ax`) for the cubes of `SU(σ, H)` over `F_4` and `F_9` (`cubic:detection`). The letters are `Fin n` with an involution `ι`; the standard Hermitian Gram matrix
`Hs ι` has the entry `1` at `(x, ι x)` (hyperbolic pairs `{x, ι x}` and anisotropic letters
`ι z = z`). `UG σ ι h` says that `h` lies in `SU(σ, Hs ι)`. This file gives the root elements of
`SU(σ, Hs ι)` used for the simple layers of the cube:

* the long root elements `xL ι l a = 1 + l E_{a, ι a}` (`σ l = -l`, `a` hyperbolic);
* the short root elements `xS σ ι c i j = 1 + c E_{ij} - σ(c) E_{ι j, ι i}`;
* the root elements through an anisotropic letter
  `xZ σ ι a t k z = 1 + a E_{k, ι k} - σ(t) E_{k z} + t E_{z, ι k}` (`a + σ a + σ(t) t = 0`);

with their rows and columns, and fresh letters. All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- The standard Hermitian Gram matrix of an involution `ι`: the entry `1` at `(x, ι x)`. -/
def Hs (ι : Fin n → Fin n) : Matrix (Fin n) (Fin n) K := fun x y => if y = ι x then 1 else 0

/-- `h ∈ SU(σ, Hs ι)`. -/
def UG (σ : K ≃+* K) (ι : Fin n → Fin n) (h : Matrix (Fin n) (Fin n) K) : Prop :=
  ct σ h * Hs ι * h = Hs ι ∧ h.det = 1

/-- A subspace of the pure cube invariant under `SU(σ, Hs ι)`. -/
def SUInv (σ : K ≃+* K) (ι : Fin n → Fin n) (Y : Submodule K (I3 (Fin n) → K)) : Prop :=
  ∀ h, UG σ ι h → ∀ y ∈ Y, kr h h h *ᵥ y ∈ Y

/-- The long root element `1 + l E_{a, ι a}`. -/
def xL (ι : Fin n → Fin n) (l : K) (a : Fin n) : Matrix (Fin n) (Fin n) K :=
  1 + single a (ι a) l

/-- The short root element `1 + c E_{ij} - σ(c) E_{ι j, ι i}`. -/
def xS (σ : K ≃+* K) (ι : Fin n → Fin n) (c : K) (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  1 + (single i j c - single (ι j) (ι i) (σ c))

/-- The root element `1 + a E_{k, ι k} - σ(t) E_{k z} + t E_{z, ι k}` through `z`. -/
def xZ (σ : K ≃+* K) (ι : Fin n → Fin n) (a t : K) (k z : Fin n) : Matrix (Fin n) (Fin n) K :=
  1 + (single k (ι k) a - single k z (σ t) + single z (ι k) t)

section Basic

variable {ι : Fin n → Fin n} (hι : Function.Involutive ι)
include hι

theorem Hs_mul_single (x y : Fin n) (c : K) :
    Hs ι * single x y c = single (ι x) y c := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι p)]
  · simp only [Hs, ite_true, one_mul, Matrix.single_apply]
    have : (x = ι p) ↔ (ι x = p) := ⟨fun h => by rw [h, hι p], fun h => by rw [← h, hι x]⟩
    simp only [this]
  · intro v _ hv; simp [Hs, hv]
  · simp

omit hι in
theorem single_mul_Hs (x y : Fin n) (c : K) :
    single x y c * Hs ι = single x (ι y) c := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp only [Hs, Matrix.single_apply, and_true]
    by_cases h1 : x = p
    · subst h1
      have : (q = ι y) ↔ (ι y = q) := eq_comm
      simp [this]
    · simp [h1]
  · intro v _ hv; simp [Ne.symm hv]
  · simp

end Basic

theorem ct_sub' (σ : K ≃+* K) (M N : Matrix (Fin n) (Fin n) K) :
    ct σ (M - N) = ct σ M - ct σ N := by
  ext i j; simp

/-- `1 + N ∈ SU(σ, Hs ι)` from the first- and second-order conditions. -/
theorem ug_one_add {σ : K ≃+* K} {ι : Fin n → Fin n} {N : Matrix (Fin n) (Fin n) K}
    (h1 : ct σ N * Hs ι + Hs ι * N = 0) (h2 : ct σ N * Hs ι * N = 0) (hd : (1 + N).det = 1) :
    UG σ ι (1 + N) := by
  refine ⟨?_, hd⟩
  rw [ct_add, ct_one]
  have e : (1 + ct σ N) * Hs ι * (1 + N) =
      Hs ι + (ct σ N * Hs ι + Hs ι * N) + ct σ N * Hs ι * N := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e, h1, h2, add_zero, add_zero]

/-- `1 + N ∈ SU(σ, Hs ι)` from the combined condition. -/
theorem ug_one_add' {σ : K ≃+* K} {ι : Fin n → Fin n} {N : Matrix (Fin n) (Fin n) K}
    (h : ct σ N * Hs ι + Hs ι * N + ct σ N * Hs ι * N = 0) (hd : (1 + N).det = 1) :
    UG σ ι (1 + N) := by
  refine ⟨?_, hd⟩
  rw [ct_add, ct_one]
  have e : (1 + ct σ N) * Hs ι * (1 + N) =
      Hs ι + (ct σ N * Hs ι + Hs ι * N + ct σ N * Hs ι * N) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e, h, add_zero]

theorem det_one_add_single {i j : Fin n} (h : i ≠ j) (c : K) :
    (1 + single i j c : Matrix (Fin n) (Fin n) K).det = 1 :=
  Matrix.det_transvection_of_ne i j h c

section Roots

variable {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) {ι : Fin n → Fin n} (hι : Function.Involutive ι)

include hι in
/-- **Long root elements.** -/
theorem ug_xL {l : K} (hl : σ l = -l) {a : Fin n} (ha : ι a ≠ a) : UG σ ι (xL ι l a) := by
  refine ug_one_add ?_ ?_ (det_one_add_single (Ne.symm ha) l)
  · rw [ct_single, single_mul_Hs, Hs_mul_single hι, hl, ← Matrix.single_neg]
    exact neg_add_cancel _
  · rw [ct_single, single_mul_Hs, Matrix.single_mul_single_of_ne _ _ _ _ ha]

include hσ hι in
/-- **Short root elements.** -/
theorem ug_xS (c : K) {i j : Fin n} (hi : ι i ≠ i) (hj : ι j ≠ j) (hij : j ≠ i) :
    UG σ ι (xS σ ι c i j) := by
  have hii : ι i ≠ ι j := fun e => hij (hι.injective e).symm
  set N : Matrix (Fin n) (Fin n) K := single i j c - single (ι j) (ι i) (σ c)
  have hct : ct σ N = single j i (σ c) - single (ι i) (ι j) c := by
    simp only [N, ct_sub', ct_single, hσ]
  have e1 : ct σ N * Hs ι = single j (ι i) (σ c) - single (ι i) j c := by
    rw [hct]
    simp only [Matrix.sub_mul, single_mul_Hs, hι j]
  have e2 : Hs ι * N = single (ι i) j c - single j (ι i) (σ c) := by
    simp only [N, Matrix.mul_sub, Hs_mul_single hι, hι j]
  refine ug_one_add ?_ ?_ ?_
  · rw [e1, e2]; abel
  · rw [e1]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hi,
      Matrix.single_mul_single_of_ne _ _ _ _ hii,
      Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hj)]
    simp
  · have e : (1 + (single i j c - single (ι j) (ι i) (σ c)) : Matrix (Fin n) (Fin n) K) =
        (1 + single i j c) * (1 + single (ι j) (ι i) (-σ c)) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hj), ← Matrix.single_neg]
      abel
    change (1 + (single i j c - single (ι j) (ι i) (σ c)) : Matrix (Fin n) (Fin n) K).det = 1
    rw [e, Matrix.det_mul, det_one_add_single (Ne.symm hij), det_one_add_single hii.symm,
      one_mul]

include hσ hι in
/-- **Root elements through an anisotropic letter.** -/
theorem ug_xZ {a t : K} (hat : a + σ a + σ t * t = 0) {k z : Fin n} (hk : ι k ≠ k)
    (hz : ι z = z) : UG σ ι (xZ σ ι a t k z) := by
  have hkz : k ≠ z := fun e => hk (by rw [e, hz])
  have hkz' : ι k ≠ z := fun e => hk (by
    have h1 : k = z := by rw [← hι k, e, hz]
    rw [e, h1])
  set N : Matrix (Fin n) (Fin n) K := single k (ι k) a - single k z (σ t) + single z (ι k) t
  have hct : ct σ N = single (ι k) k (σ a) - single z k t + single (ι k) z (σ t) := by
    simp only [N, ct_sub', ct_add, ct_single, hσ]
  have e1 : ct σ N * Hs ι = single (ι k) (ι k) (σ a) - single z (ι k) t +
      single (ι k) z (σ t) := by
    rw [hct]
    simp only [Matrix.sub_mul, Matrix.add_mul, single_mul_Hs, hz]
  have e2 : Hs ι * N = single (ι k) (ι k) a - single (ι k) z (σ t) + single z (ι k) t := by
    simp only [N, Matrix.mul_sub, Matrix.mul_add, Hs_mul_single hι, hz]
  have e3 : ct σ N * Hs ι * N = single (ι k) (ι k) (σ t * t) := by
    rw [e1]
    simp only [N, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add]
    simp [Matrix.single_mul_single_of_ne, hk, hkz.symm, hkz', Matrix.single_mul_single_same]
  refine ug_one_add' ?_ ?_
  · rw [e3, e1, e2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply]
    have hp : p = ι k ∨ p = z ∨ (ι k ≠ p ∧ z ≠ p) := by tauto
    have hq : q = ι k ∨ q = z ∨ (ι k ≠ q ∧ z ≠ q) := by tauto
    rcases hp with rfl | rfl | ⟨hp1, hp2⟩ <;> rcases hq with rfl | rfl | ⟨hq1, hq2⟩ <;>
      clear e1 e2 e3 hct
    all_goals simp_all
    linear_combination hat
  · have e : (1 + N : Matrix (Fin n) (Fin n) K) = (1 + single k (ι k) (a + σ t * t)) *
        (1 + single k z (-σ t)) * (1 + single z (ι k) t) := by
      simp only [N, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      simp only [Matrix.single_mul_single_of_ne, hk, hkz', Matrix.single_mul_single_same, ne_eq,
          not_false_eq_true, Matrix.zero_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply]
      split_ifs <;> ring
    change (1 + N).det = 1
    rw [e, Matrix.det_mul, Matrix.det_mul, det_one_add_single (Ne.symm hk),
      det_one_add_single hkz, det_one_add_single (Ne.symm hkz'), one_mul, one_mul]

end Roots

/-! ## Rows, columns and basis vectors -/

section Rows

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem sum_add_row (A B : Matrix L L K) (x : L) (F : L → K) :
    ∑ u, (A + B) x u * F u = ∑ u, A x u * F u + ∑ u, B x u * F u := by
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq L] in
theorem sum_sub_row (A B : Matrix L L K) (x : L) (F : L → K) :
    ∑ u, (A - B) x u * F u = ∑ u, A x u * F u - ∑ u, B x u * F u := by
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem sum_one_row (x : L) (F : L → K) : ∑ u, (1 : Matrix L L K) x u * F u = F x := by
  simp [Matrix.one_apply]

theorem sum_single_row (a b x : L) (c : K) (F : L → K) :
    ∑ u, single a b c x u * F u = if a = x then c * F b else 0 := by
  by_cases h : a = x
  · subst h
    rw [Finset.sum_eq_single b]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · simp [h]

theorem single_mulVec_ev (a b w : L) (c : K) :
    single a b c *ᵥ (ev w : L → K) = if w = b then c • ev a else 0 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, ev, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.single_apply]
  by_cases h : w = b
  · subst h
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  · simp [h, Ne.symm h]

end Rows

/-- Rows of `1 + N`. -/
theorem rowId_one_add {L : Type*} [Fintype L] [DecidableEq L] {N : Matrix L L K} {x : L}
    (h : ∀ u, N x u = 0) : RowId (1 + N) x := fun u => by
  simp [Matrix.add_apply, Matrix.one_apply, h u]

section RootRows

variable {σ : K ≃+* K} {ι : Fin n → Fin n}

theorem rowId_xL {l : K} {a x : Fin n} (hx : x ≠ a) : RowId (xL ι l a) x :=
  rowId_one_add fun u => by simp [Ne.symm hx]

theorem rowId_xS {c : K} {i j x : Fin n} (h1 : x ≠ i) (h2 : x ≠ ι j) :
    RowId (xS σ ι c i j) x :=
  rowId_one_add fun u => by simp [Ne.symm h1, Ne.symm h2]

theorem rowId_xZ {a t : K} {k z x : Fin n} (h1 : x ≠ k) (h2 : x ≠ z) :
    RowId (xZ σ ι a t k z) x :=
  rowId_one_add fun u => by simp [Ne.symm h1, Ne.symm h2]

theorem col_xL {l : K} {a w : Fin n} (hw : w ≠ ι a) : ∀ x, x ≠ w → xL ι l a x w = 0 :=
  fun x hx => by simp [xL, Matrix.add_apply, hx,
    Ne.symm hw]

theorem col_xS {c : K} {i j w : Fin n} (h1 : w ≠ j) (h2 : w ≠ ι i) :
    ∀ x, x ≠ w → xS σ ι c i j x w = 0 := fun x hx => by
  simp [xS, Matrix.add_apply, hx, Ne.symm h1, Ne.symm h2]

theorem sum_xL_a (l : K) (a : Fin n) (F : Fin n → K) :
    ∑ u, xL ι l a a u * F u = F a + l * F (ι a) := by
  rw [xL, sum_add_row, sum_one_row, sum_single_row]
  simp

theorem sum_xS_i (c : K) {i j : Fin n} (h : i ≠ ι j) (F : Fin n → K) :
    ∑ u, xS σ ι c i j i u * F u = F i + c * F j := by
  rw [xS, sum_add_row, sum_one_row, sum_sub_row, sum_single_row, sum_single_row]
  simp [Ne.symm h]

theorem sum_xS_j (c : K) {i j : Fin n} (h : i ≠ ι j) (F : Fin n → K) :
    ∑ u, xS σ ι c i j (ι j) u * F u = F (ι j) - σ c * F (ι i) := by
  rw [xS, sum_add_row, sum_one_row, sum_sub_row, sum_single_row, sum_single_row]
  simp [h]
  ring

theorem sum_xZ_k (a t : K) {k z : Fin n} (h : k ≠ z) (F : Fin n → K) :
    ∑ u, xZ σ ι a t k z k u * F u = F k + a * F (ι k) - σ t * F z := by
  rw [xZ, sum_add_row, sum_one_row, sum_add_row, sum_sub_row, sum_single_row, sum_single_row,
    sum_single_row]
  simp [Ne.symm h]
  ring

theorem sum_xZ_z (a t : K) {k z : Fin n} (h : k ≠ z) (F : Fin n → K) :
    ∑ u, xZ σ ι a t k z z u * F u = F z + t * F (ι k) := by
  rw [xZ, sum_add_row, sum_one_row, sum_add_row, sum_sub_row, sum_single_row, sum_single_row,
    sum_single_row]
  simp [h]

theorem xS_ev (c : K) (i j w : Fin n) :
    xS σ ι c i j *ᵥ (ev w : Fin n → K) =
      ev w + ((if w = j then c • ev i else 0) - if w = ι i then σ c • ev (ι j) else 0) := by
  rw [xS, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, single_mulVec_ev,
    single_mulVec_ev]

theorem xZ_ev (a t : K) (k z w : Fin n) :
    xZ σ ι a t k z *ᵥ (ev w : Fin n → K) = ev w + ((if w = ι k then a • ev k else 0) -
      (if w = z then σ t • ev k else 0) + if w = ι k then t • ev z else 0) := by
  rw [xZ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
    single_mulVec_ev, single_mulVec_ev, single_mulVec_ev]

end RootRows

/-! ## Scalars and fresh letters -/

section Scalars

variable {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K)
include hσ1

theorem exists_moved : ∃ μ : K, σ μ ≠ μ := by
  by_contra h
  push Not at h
  exact hσ1 (RingEquiv.ext h)

theorem exists_skew (hσ : ∀ x, σ (σ x) = x) : ∃ l : K, l ≠ 0 ∧ σ l = -l := by
  obtain ⟨μ, hμ⟩ := exists_moved hσ1
  exact ⟨μ - σ μ, sub_ne_zero.2 (Ne.symm hμ), by rw [map_sub, hσ]; ring⟩

theorem exists_half (hσ : ∀ x, σ (σ x) = x) : ∃ θ : K, θ + σ θ = 1 := by
  obtain ⟨d₀, hd₀⟩ := GroupIso.Classical.P6bDerTr.exists_trace_ne hσ1
  refine ⟨d₀ / (d₀ + σ d₀), ?_⟩
  rw [map_div₀, map_add, hσ, add_comm (σ d₀), ← add_div, div_self hd₀]

/-- A scalar `a` with `a + σ a + σ t t = 0`. -/
theorem exists_norm_comp (hσ : ∀ x, σ (σ x) = x) (t : K) : ∃ a : K, a + σ a + σ t * t = 0 := by
  obtain ⟨θ, hθ⟩ := exists_half hσ1 hσ
  refine ⟨-(σ t * t * θ), ?_⟩
  rw [map_neg, map_mul, map_mul, hσ, mul_comm (σ t) t]
  linear_combination (-(σ t * t)) * hθ

theorem exists_c_ne {α : K} (β : K) (hα : α ≠ 0) : ∃ c : K, c * α - σ c * β ≠ 0 := by
  by_cases h1 : α - β = 0
  · obtain ⟨μ, hμ⟩ := exists_moved hσ1
    refine ⟨μ, ?_⟩
    have : β = α := by linear_combination -h1
    rw [this, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hμ)) hα
  · exact ⟨1, by rw [map_one, one_mul, one_mul]; exact h1⟩

theorem mem_of_forall_c {M : Type*} [AddCommGroup M] [Module K M] {Y : Submodule K M} {A B : M}
    (h : ∀ c : K, c • A - σ c • B ∈ Y) : A ∈ Y := by
  obtain ⟨μ, hμ⟩ := exists_moved hσ1
  have h1 := h 1
  have h2 := h μ
  rw [map_one, one_smul, one_smul] at h1
  have h3 : (σ μ - μ) • A ∈ Y := by
    convert Y.sub_mem (Y.smul_mem (σ μ) h1) h2 using 1
    module
  exact mem_of_smul_mem' (sub_ne_zero.2 hμ) h3

end Scalars

section Fresh

variable {ι : Fin n → Fin n} (hι : Function.Involutive ι)
  (hfix : ∀ z w, ι z = z → ι w = w → z = w)
include hι hfix

/-- **A fresh hyperbolic letter**: outside a list and with its partner outside the list. -/
theorem exists_fresh (l : List (Fin n)) (h : 2 * l.length + 2 ≤ n) :
    ∃ d, ι d ≠ d ∧ d ∉ l ∧ ι d ∉ l := by
  classical
  have hF : (Finset.univ.filter fun x : Fin n => ι x = x).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => hfix a b (Finset.mem_filter.1 ha).2
      (Finset.mem_filter.1 hb).2
  have hB : (l.toFinset ∪ l.toFinset.image ι ∪ Finset.univ.filter fun x => ι x = x).card <
      (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.card_union_le (l.toFinset ∪ l.toFinset.image ι)
      (Finset.univ.filter fun x : Fin n => ι x = x)
    have h2 := Finset.card_union_le l.toFinset (l.toFinset.image ι)
    have h3 := Finset.card_image_le (s := l.toFinset) (f := ι)
    have h4 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    omega
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or, not_exists, not_and] at hd
  exact ⟨d, hd.2, hd.1.1, fun h' => hd.1.2 (ι d) h' (hι d)⟩

end Fresh

end GroupIso.W22Ax
