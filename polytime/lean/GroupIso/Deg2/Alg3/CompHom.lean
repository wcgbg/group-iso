import GroupIso.Deg2.Alg3.Compress

/-!
# Compressed representations

`transport:factors-selected-summands-call`, `rewrite:step-evaluate`: a union of summands of an auxiliary module permuted by a subgroup
is a module for that subgroup; its matrices are the compressions of the old ones to the selected
coordinates (`transport:reset`).

* `compF M m sl`: the compression of `M` to the coordinates `sl 0, …, sl (m-1)`;
* `compF_mul`, `compF_one`: compression is multiplicative when the selected rows of the first
  factor vanish outside the selected columns;
* `compHom`: the compressed representations, for a family of selections whose rows are stable
  under the group (`RowStable`);
* `facComp_compHom`: the compressed representations satisfy `FacComp`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.GroupIsoSec.CohomAlg Matrix

section Comp

variable {K : Type*} [CommRing K]

/-- The compression of a square matrix to the coordinates `sl 0, …, sl (m - 1)`. -/
def compF {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (m : ℕ) (sl : ℕ → ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun a b => mv M (sl a) (sl b)

theorem mv_compF {n : ℕ} (M : Matrix (Fin n) (Fin n) K) {m : ℕ} (sl : ℕ → ℕ) {a b : ℕ}
    (ha : a < m) (hb : b < m) : mv (compF M m sl) a b = mv M (sl a) (sl b) := by
  rw [mv, dite_eq_left ⟨ha, hb⟩]; rfl

/-- The selected rows of `A` vanish outside the selected columns. -/
def RowSel {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (m : ℕ) (sl : ℕ → ℕ) : Prop :=
  ∀ a < m, ∀ l < n, mv A (sl a) l ≠ 0 → ∃ a' < m, l = sl a'

theorem compF_mul {n m : ℕ} {sl : ℕ → ℕ} (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b) {A : Matrix (Fin n) (Fin n) K}
    (hA : RowSel A m sl) (B : Matrix (Fin n) (Fin n) K) :
    compF (A * B) m sl = compF A m sl * compF B m sl := by
  ext a b
  simp only [compF, Matrix.of_apply, Matrix.mul_apply]
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt b b.2⟩, Matrix.mul_apply]
  let sF : Fin m → Fin n := fun a' => ⟨sl a', hlt a' a'.2⟩
  have hinjF : Function.Injective sF := fun x y h =>
    Fin.ext (hinj x x.2 y y.2 (congrArg Fin.val h))
  have h1 : ∑ l : Fin n, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ =
      ∑ l ∈ Finset.univ.image sF, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    by_contra hne
    obtain ⟨a', ha', he⟩ := hA a a.2 l l.2 (by
      rw [mv, dite_eq_left ⟨hlt a a.2, l.2⟩]
      exact left_ne_zero_of_mul hne)
    exact hl (Finset.mem_image.2 ⟨⟨a', ha'⟩, Finset.mem_univ _, Fin.ext he.symm⟩)
  rw [h1, Finset.sum_image fun x _ y _ h => hinjF h]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt a' a'.2⟩, mv, dite_eq_left ⟨hlt a' a'.2, hlt b b.2⟩]

theorem compF_one {n m : ℕ} {sl : ℕ → ℕ} (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b) :
    compF (1 : Matrix (Fin n) (Fin n) K) m sl = 1 := by
  ext a b
  simp only [compF, Matrix.of_apply, mv, dite_eq_left (And.intro (hlt a a.2) (hlt b b.2)),
    Matrix.one_apply, Fin.ext_iff]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right fun h' => h (Fin.ext (hinj a a.2 b b.2 h')),
      ite_eq_right fun h' => h (Fin.ext h')]

end Comp

section Hom

variable {K : Type*} [CommRing K] {G : Type*} [Group G] {d d' om : ℕ → ℕ} {sel : ℕ → ℕ → ℕ}

/-- The selected rows of every `ρ (om j) g` vanish outside the selected columns. -/
def RowStable (d d' om : ℕ → ℕ) (sel : ℕ → ℕ → ℕ)
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K) : Prop :=
  ∀ j g, RowSel (ρ (om j) g) (d' j) (sel j)

/-- **The compressed representations.** -/
def compHom (hs : SelLt d d' om sel) (hi : SelInj d' sel)
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (hρ : RowStable d d' om sel ρ) (j : ℕ) :
    G →* Matrix (Fin (d' j)) (Fin (d' j)) K where
  toFun g := compF (ρ (om j) g) (d' j) (sel j)
  map_one' := by rw [map_one]; exact compF_one (hs j) fun a ha b hb => hi j a b ha hb
  map_mul' g h := by
    rw [map_mul]; exact compF_mul (hs j) (fun a ha b hb => hi j a b ha hb) (hρ j g) _

theorem compHom_apply (hs : SelLt d d' om sel) (hi : SelInj d' sel)
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (hρ : RowStable d d' om sel ρ) (j : ℕ)
    (g : G) : compHom hs hi ρ hρ j g = compF (ρ (om j) g) (d' j) (sel j) := rfl

theorem inv_of_hom {n : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (g : G) : (φ g)⁻¹ = φ g⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])

/-- **The compressed representations satisfy `FacComp`.** -/
theorem facComp_compHom {p : ℕ} [Fact p.Prime] (hs : SelLt d d' om sel) (hi : SelInj d' sel)
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (hρ : RowStable d d' om sel ρ) (g : G) :
    FacComp d d' om sel (fun i => ρ i g) (fun j => compHom hs hi ρ hρ j g) := by
  intro j a b ha hb
  refine ⟨mv_compF _ _ ha hb, ?_⟩
  simp only
  rw [inv_of_hom, inv_of_hom, compHom_apply, mv_compF _ _ ha hb]

end Hom

end GroupIso.Deg2.Alg3
