import GroupIso.ThreeTensor.Alg3.W22Ax.Layers

/-!
# The mixed product `V ⊗ V ⊗ V^*` in standard unitary coordinates

* `dl σ ι h`: the matrix `(p, q) ↦ σ (h (ι p) (ι q))`; for `h ∈ SU(σ, Hs ι)` it is the dual
  matrix `(h⁻¹)ᵀ` (`inv_transpose_eq`), so `SU` acts on the mixed product by `kr h h (dl σ ι h)`
  (`actM_eq`); `dl` of a root element is again a sum of elementary matrices (`dl_xS`, `dl_xL`,
  `dl_xZ`);
* `VOffM p q g`: `g` vanishes at the triples with no natural letter `p` and dual letter `≠ q`;
* `bt u v w = u ⊗ v ⊗ w - v ⊗ u ⊗ w`, the basic tensors alternating in the natural positions;
* the torus elements `tor μ c d`.

Helpers for the simple layer `KA / AA` of the mixed product for the special unitary groups over
`F_4` and `F_9` (`cubic:mixed-powers`). All proved.
-/

namespace GroupIso.W22Ax

open GroupIso.W4SqR GroupIso.W11Ax GroupIso.W12Ax GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax
  Matrix

variable {K : Type} [Field K] {n : ℕ}

/-- The matrix `(p, q) ↦ σ (h (ι p) (ι q))`. -/
def dl (σ : K ≃+* K) (ι : Fin n → Fin n) (h : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun p q => σ (h (ι p) (ι q))

section Dl

variable {σ : K ≃+* K} {ι : Fin n → Fin n} (hι : Function.Involutive ι)

theorem dl_add (A B : Matrix (Fin n) (Fin n) K) : dl σ ι (A + B) = dl σ ι A + dl σ ι B := by
  ext p q; simp [dl]

theorem dl_sub (A B : Matrix (Fin n) (Fin n) K) : dl σ ι (A - B) = dl σ ι A - dl σ ι B := by
  ext p q; simp [dl]

include hι

theorem dl_one : dl σ ι (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext p q; simp [dl, Matrix.one_apply, hι.injective.eq_iff]

theorem dl_single (x y : Fin n) (c : K) :
    dl σ ι (single x y c) = single (ι x) (ι y) (σ c) := by
  ext p q
  simp only [dl, Matrix.of_apply, Matrix.single_apply]
  have e1 : (x = ι p) ↔ (ι x = p) := ⟨fun h => by rw [h, hι p], fun h => by rw [← h, hι x]⟩
  have e2 : (y = ι q) ↔ (ι y = q) := ⟨fun h => by rw [h, hι q], fun h => by rw [← h, hι y]⟩
  simp only [e1, e2]
  split_ifs <;> simp

theorem Hs_mul_Hs : (Hs ι * Hs ι : Matrix (Fin n) (Fin n) K) = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι p)]
  · have : (q = ι (ι p)) ↔ (p = q) := by rw [hι p]; exact eq_comm
    simp only [Hs, this, Matrix.one_apply]
    simp
  · intro v _ hv; simp [Hs, hv]
  · simp

/-- **The dual matrix of an element of `SU(σ, Hs ι)`.** -/
theorem inv_transpose_eq {h : Matrix (Fin n) (Fin n) K} (hh : UG σ ι h) : (h⁻¹)ᵀ = dl σ ι h := by
  have hinv : h⁻¹ = Hs ι * ct σ h * Hs ι := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (ct σ h), hh.1, Hs_mul_Hs hι]
  rw [hinv]
  ext p q
  simp only [Matrix.transpose_apply, Matrix.mul_apply, dl, Matrix.of_apply, ct_apply, Hs]
  rw [Finset.sum_eq_single (ι p)]
  · rw [Finset.sum_eq_single (ι q)]
    · simp [hι p]
    · intro v _ hv; simp [hv]
    · simp
  · intro v _ hv
    have : ¬(p = ι v) := fun e => hv (by rw [e, hι v])
    simp [this]
  · simp

theorem actM_eq {h : Matrix (Fin n) (Fin n) K} (hh : UG σ ι h) (f : Idx n → K) :
    actM h f = kr h h (dl σ ι h) *ᵥ f := by
  rw [← inv_transpose_eq hι hh]; rfl

variable (hσ : ∀ x, σ (σ x) = x)
include hσ

theorem dl_xS (c : K) (i j : Fin n) :
    dl σ ι (xS σ ι c i j) = 1 + (single (ι i) (ι j) (σ c) - single j i c) := by
  rw [xS, dl_add, dl_one hι, dl_sub, dl_single hι, dl_single hι, hι, hι, hσ]

omit hσ in
theorem dl_xL (l : K) (a : Fin n) : dl σ ι (xL ι l a) = 1 + single (ι a) a (σ l) := by
  rw [xL, dl_add, dl_one hι, dl_single hι, hι]

theorem dl_xZ (a t : K) (k z : Fin n) (hz : ι z = z) :
    dl σ ι (xZ σ ι a t k z) =
      1 + (single (ι k) k (σ a) - single (ι k) z t + single z k (σ t)) := by
  rw [xZ, dl_add, dl_one hι, dl_add, dl_sub, dl_single hι, dl_single hι, dl_single hι, hι, hz, hσ]

end Dl

/-! ## Vanishing off a pair of letters -/

section VOffM

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `g` vanishes at the triples without the natural letter `p` and with dual letter `≠ q`. -/
def VOffM (p q : L) (g : I3 L → K) : Prop :=
  ∀ κ : I3 L, κ.1 ≠ p → κ.2.1 ≠ p → κ.2.2 ≠ q → g κ = 0

omit [DecidableEq L] in
theorem krM_nested (A B C : Matrix L L K) (f : I3 L → K) (i j k : L) :
    (kr A B C *ᵥ f) (i, j, k) = ∑ u, A i u * ∑ v, B j v * ∑ t, C k t * f (u, v, t) := by
  rw [kr_apply3L]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ring

theorem krM_eval0 {M D : Matrix L L K} {i j k : L} (hi : RowId M i) (hj : RowId M j)
    (hk : RowId D k) (f : I3 L → K) : (kr M M D *ᵥ f) (i, j, k) = f (i, j, k) := by
  rw [krM_nested, sum_rowId hi]
  simp only [sum_rowId hj, sum_rowId hk]

theorem krM_eval1 {M D : Matrix L L K} {j k : L} (hj : RowId M j) (hk : RowId D k)
    (f : I3 L → K) (i : L) : (kr M M D *ᵥ f) (i, j, k) = ∑ u, M i u * f (u, j, k) := by
  rw [krM_nested]
  simp only [sum_rowId hj, sum_rowId hk]

theorem krM_eval2 {M D : Matrix L L K} {i k : L} (hi : RowId M i) (hk : RowId D k)
    (f : I3 L → K) (j : L) : (kr M M D *ᵥ f) (i, j, k) = ∑ v, M j v * f (i, v, k) := by
  rw [krM_nested, sum_rowId hi]
  simp only [sum_rowId hk]

theorem krM_eval3 {M D : Matrix L L K} {i j : L} (hi : RowId M i) (hj : RowId M j)
    (f : I3 L → K) (k : L) : (kr M M D *ᵥ f) (i, j, k) = ∑ t, D k t * f (i, j, t) := by
  rw [krM_nested, sum_rowId hi, sum_rowId hj]

theorem krM_eval12 {M D : Matrix L L K} {k : L} (hk : RowId D k) (f : I3 L → K) (i j : L) :
    (kr M M D *ᵥ f) (i, j, k) = ∑ u, M i u * ∑ v, M j v * f (u, v, k) := by
  rw [krM_nested]
  simp only [sum_rowId hk]

theorem krM_eval23 {M D : Matrix L L K} {i : L} (hi : RowId M i) (f : I3 L → K) (j k : L) :
    (kr M M D *ᵥ f) (i, j, k) = ∑ v, M j v * ∑ t, D k t * f (i, v, t) := by
  rw [krM_nested, sum_rowId hi]

theorem voffM_nop {M D : Matrix L L K} {p q : L} (hM : ∀ x, x ≠ p → RowId M x)
    (hD : ∀ x, x ≠ q → RowId D x) (g : I3 L → K) : VOffM p q (kr M M D *ᵥ g - g) := by
  rintro ⟨i, j, k⟩ h1 h2 h3
  rw [Pi.sub_apply, krM_eval0 (hM i h1) (hM j h2) (hD k h3), sub_self]

theorem voffM_kr {M D : Matrix L L K} {p q : L} (hM : ∀ x, x ≠ p → M x p = 0)
    (hD : ∀ x, x ≠ q → D x q = 0) {g : I3 L → K} (hg : VOffM p q g) :
    VOffM p q (kr M M D *ᵥ g) := by
  rintro ⟨i, j, k⟩ h1 h2 h3
  rw [krM_nested]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = p
  · rw [hu, hM i h1, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ => ?_)
  by_cases hv : v = p
  · rw [hv, hM j h2, zero_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  by_cases ht : t = q
  · rw [ht, hD k h3, zero_mul]
  rw [hg (u, v, t) hu hv ht, mul_zero]

omit [Fintype L] [DecidableEq L] in
theorem voffM_sub {p q : L} {g h : I3 L → K} (hg : VOffM p q g) (hh : VOffM p q h) :
    VOffM p q (g - h) := fun κ h1 h2 h3 => by rw [Pi.sub_apply, hg κ h1 h2 h3, hh κ h1 h2 h3,
      sub_zero]

/-- `u ⊗ v ⊗ w - v ⊗ u ⊗ w`. -/
def bt (u v w : L → K) : I3 L → K := t3 u v w - t3 v u w

omit [DecidableEq L] in
theorem kr_bt (A C : Matrix L L K) (u v w : L → K) :
    kr A A C *ᵥ bt u v w = bt (A *ᵥ u) (A *ᵥ v) (C *ᵥ w) := by
  simp only [bt, Matrix.mulVec_sub, kr_t3]

omit [Fintype L] [DecidableEq L] in
theorem bt_apply (u v w : L → K) (ι : I3 L) :
    bt u v w ι = u ι.1 * (v ι.2.1 * w ι.2.2) - v ι.1 * (u ι.2.1 * w ι.2.2) := rfl

omit [Fintype L] [DecidableEq L] in
theorem bt_swap (u v w : L → K) : bt v u w = -bt u v w := by simp only [bt]; abel

omit [Fintype L] [DecidableEq L] in
theorem bt_add1 (u u' v w : L → K) : bt (u + u') v w = bt u v w + bt u' v w := by
  simp only [bt, t3_add_left, t3_add_mid]; abel
omit [Fintype L] [DecidableEq L] in
theorem bt_add3 (u v w w' : L → K) : bt u v (w + w') = bt u v w + bt u v w' := by
  simp only [bt, t3_add_right]; abel

omit [Fintype L] in
theorem bt_ev_apply (x y z i j k : L) :
    bt (ev x : L → K) (ev y) (ev z) (i, j, k) =
      (if i = x ∧ j = y ∧ k = z then 1 else 0) - (if i = y ∧ j = x ∧ k = z then 1 else 0) := by
  simp only [bt_apply, ev, Pi.single_apply]
  split_ifs <;> simp_all

end VOffM

theorem bm_eq_bt (κ : Idx n) :
    (W17Ax.bm (-1 : K) κ : Idx n → K) = bt (ev κ.1) (ev κ.2.1) (ev κ.2.2) := by
  obtain ⟨a, b, c⟩ := κ
  funext ⟨i, j, k⟩
  rw [bt_ev_apply, W17Ax.bm_apply]
  simp only [Prod.mk.injEq]
  ring


end GroupIso.W22Ax
