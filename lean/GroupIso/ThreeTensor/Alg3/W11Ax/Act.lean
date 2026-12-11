import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.FieldTheory.Finite.Basic

/-!
# The tensor cube of the natural module in coordinates

Coordinates for the tensor cube `V ⊗ V ⊗ V` of the natural module `V = K^n` of `SL_n(K)`: functions
on index triples `Idx n = Fin n × Fin n × Fin n`, with `g` acting by the Kronecker cube
`g ⊗ₖ g ⊗ₖ g` (`act`). The *weight* of an index triple `ι` (`wt ι`, the number of occurrences of
each letter) is its weight for the diagonal torus: the weight `ε_i + ε_j + ε_k` of the basis tensor
`e_i ⊗ e_j ⊗ e_k` (`cubic:highest-weight-setup`, `cubic:weight-multiplicities`). This file computes the action of the three
kinds of elements used in `cubic:detection`: diagonal matrices (`act_diagonal`), the root
elements `1 + E_{ca}` (`act_transvection`) and permutation matrices (`act_permMatrix`).

This file supports the proof of the type-`A` pure cube in characteristic `p > 3`
(`GroupIso.W11Ax.cube_isCompl`, `W11Ax/Semisimple.lean`), part of the highest-weight construction
of `cubic:detection`.
-/

namespace GroupIso.W11Ax

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K] {n : ℕ}

/-- Index triples `(i, j, k)` of the basis tensors `e_i ⊗ (e_j ⊗ e_k)`. -/
abbrev Idx (n : ℕ) := Fin n × (Fin n × Fin n)

/-- The action of a matrix `h` on the tensor cube in coordinates: `h ⊗ₖ (h ⊗ₖ h)`. -/
noncomputable def act (h : Matrix (Fin n) (Fin n) K) : (Idx n → K) →ₗ[K] (Idx n → K) :=
  Matrix.mulVecLin (h ⊗ₖ (h ⊗ₖ h))

theorem act_apply (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) (ι : Idx n) :
    act h f ι = ∑ k₁, h ι.1 k₁ * ∑ k₂, h ι.2.1 k₂ * ∑ k₃, h ι.2.2 k₃ * f (k₁, k₂, k₃) := by
  simp only [act, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.mul_sum, mul_assoc]

theorem act_mul (g h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) :
    act (g * h) f = act g (act h f) := by
  simp only [act, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_kronecker_mul]

theorem act_one (f : Idx n → K) : act (1 : Matrix (Fin n) (Fin n) K) f = f := by
  simp [act]

/-! ## Weights -/

/-- The indicator `[i = l]`. -/
def ind (i l : Fin n) : ℕ := if i = l then 1 else 0

/-- The weight of an index triple: `wt ι l` is the number of positions of `ι` equal to `l`. -/
def wt (ι : Idx n) (l : Fin n) : ℕ := ind ι.1 l + ind ι.2.1 l + ind ι.2.2 l

theorem ind_le (i l : Fin n) : ind i l ≤ 1 := by unfold ind; split_ifs <;> omega

theorem wt_le (ι : Idx n) (l : Fin n) : wt ι l ≤ 3 := by
  have := ind_le ι.1 l; have := ind_le ι.2.1 l; have := ind_le ι.2.2 l
  unfold wt; omega

theorem wt_eq_zero {ι : Idx n} {l : Fin n} (h1 : ι.1 ≠ l) (h2 : ι.2.1 ≠ l) (h3 : ι.2.2 ≠ l) :
    wt ι l = 0 := by
  simp [wt, ind, h1, h2, h3]

/-- The projection onto the weight space of weight `μ`. -/
def prjW (μ : Fin n → ℕ) : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun f ι := if wt ι = μ then f ι else 0
  map_add' f g := by ext ι; split_ifs <;> simp_all
  map_smul' c f := by ext ι; split_ifs <;> simp_all

theorem prjW_apply (μ : Fin n → ℕ) (f : Idx n → K) (ι : Idx n) :
    prjW μ f ι = if wt ι = μ then f ι else 0 := rfl

/-- `f` is supported on the weight space of weight `μ`. -/
def SuppW (μ : Fin n → ℕ) (f : Idx n → K) : Prop := ∀ ι, wt ι ≠ μ → f ι = 0

theorem suppW_prjW (μ : Fin n → ℕ) (f : Idx n → K) : SuppW μ (prjW μ f) := fun ι h => by
  simp [prjW_apply, h]

theorem prjW_of_suppW {μ : Fin n → ℕ} {f : Idx n → K} (h : SuppW μ f) : prjW μ f = f := by
  ext ι
  rw [prjW_apply]
  split_ifs with h'
  · rfl
  · exact (h ι h').symm

/-- The weight decomposition `f = Σ_μ prjW μ f`. -/
theorem sum_prjW (f : Idx n → K) :
    ∑ μ ∈ Finset.univ.image (wt (n := n)), prjW μ f = f := by
  ext ι
  rw [Finset.sum_apply]
  simp only [prjW_apply]
  rw [Finset.sum_ite_eq (Finset.univ.image wt) (wt ι)]
  simp

/-! ## Row lemmas -/

theorem row_one (i : Fin n) (F : Fin n → K) : ∑ k, (1 : Matrix (Fin n) (Fin n) K) i k * F k = F i := by
  simp [Matrix.one_apply]

theorem row_transvection (c a i : Fin n) (F : Fin n → K) :
    ∑ k, transvection c a (1 : K) i k * F k = F i + if i = c then F a else 0 := by
  simp only [transvection, Matrix.add_apply, add_mul, Finset.sum_add_distrib, row_one]
  congr 1
  simp only [Matrix.single_apply]
  by_cases h : i = c
  · subst h
    simp
  · simp [Ne.symm h, h]

theorem row_diagonal (d : Fin n → K) (i : Fin n) (F : Fin n → K) :
    ∑ k, diagonal d i k * F k = d i * F i := by
  simp [Matrix.diagonal_apply]

theorem row_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) (F : Fin n → K) :
    ∑ k, σ.permMatrix K i k * F k = F (σ i) := by
  simp

/-! ## The three kinds of elements -/

theorem act_diagonal (d : Fin n → K) (f : Idx n → K) (ι : Idx n) :
    act (diagonal d) f ι = d ι.1 * (d ι.2.1 * (d ι.2.2 * f ι)) := by
  simp only [act_apply, row_diagonal]

theorem act_permMatrix (σ : Equiv.Perm (Fin n)) (f : Idx n → K) (ι : Idx n) :
    act (σ.permMatrix K) f ι = f (σ ι.1, σ ι.2.1, σ ι.2.2) := by
  simp only [act_apply, row_perm]

/-- The root element `1 + E_{ca}` (`e_a ↦ e_a + e_c`) on the tensor cube: replace any set of
positions holding `c` by `a` in the argument. -/
theorem act_transvection (c a : Fin n) (f : Idx n → K) (i₁ i₂ i₃ : Fin n) :
    act (transvection c a (1 : K)) f (i₁, i₂, i₃) =
      (f (i₁, i₂, i₃) + (if i₃ = c then f (i₁, i₂, a) else 0)) +
        (if i₂ = c then f (i₁, a, i₃) + (if i₃ = c then f (i₁, a, a) else 0) else 0) +
      (if i₁ = c then (f (a, i₂, i₃) + (if i₃ = c then f (a, i₂, a) else 0)) +
        (if i₂ = c then f (a, a, i₃) + (if i₃ = c then f (a, a, a) else 0) else 0) else 0) := by
  simp only [act_apply, row_transvection]

end GroupIso.W11Ax
