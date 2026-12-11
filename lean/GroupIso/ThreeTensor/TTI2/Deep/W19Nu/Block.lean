import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Merge
import GroupIso.Deg2.Alg3.CompHom
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Layers of a block triangular action as presented subquotients

For a basis `B` of `F^n` (with inverse `Bi`) whose first `l` vectors span a subspace invariant under
matrices `M σ` (so that `Bi M σ B` is block upper triangular), the top layer `F^n / L` and the
bottom layer `L` are presented subquotients (`W19Nu.SubPres`) with the actions of the diagonal
blocks of `Bi M σ B`, in the form `compF` used by the layer comparisons of Step G1 (`tensor:G1`, `W4Deep.rhoC`):

* `pres_top`: `U = F^n`, `π v = (Bi v)_{l ≤ i}`, action `compF (Bi M σ B) m (· + l)` with
  `m + l = n`;
* `pres_bot`: `U = {v | (Bi v)_i = 0 for i ≥ l}`, `π v = (Bi v)_{i < l}`, action
  `compF (Bi M σ B) l (· + 0)`.

Not a numbered environment.
-/

namespace GroupIso.W19Nu

open Matrix
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.Deg2.Alg3 (compF mv_compF)

variable {K ι : Type*} [Field K]

theorem mv_lt {a : ℕ} (A : Matrix (Fin a) (Fin a) K) {i j : ℕ} (hi : i < a) (hj : j < a) :
    mv A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [mv, hi, hj]

/-- A sum over `Fin n` whose terms vanish below `l` is a sum over the top `m = n - l` indices. -/
theorem sum_top {n l m : ℕ} (hm : m + l = n) (g : Fin n → K) (hz : ∀ c : Fin n, c.1 < l → g c = 0) :
    ∑ c, g c = ∑ j : Fin m, g ⟨j + l, by omega⟩ := by
  set G : ℕ → K := fun c => if h : c < n then g ⟨c, h⟩ else 0 with hG
  have h1 : ∑ c, g c = ∑ c ∈ Finset.range n, G c := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hG, c.2]
  have h2 : ∑ j : Fin m, g ⟨j + l, by omega⟩ = ∑ j ∈ Finset.range m, G (l + j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => G (l + j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : l + j.1 < n := by omega
    simp only [hG, this, ↓reduceDIte]
    congr 1
    ext; simp; omega
  rw [h1, h2, show n = l + m by omega, Finset.sum_range_add]
  have h3 : ∑ c ∈ Finset.range l, G c = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    simp only [hG]
    split_ifs with h
    · exact hz _ hc'
    · rfl
  rw [h3, zero_add]

/-- A sum over `Fin n` whose terms vanish from `l` on is a sum over the first `l` indices. -/
theorem sum_bot {n l : ℕ} (hl : l ≤ n) (g : Fin n → K) (hz : ∀ c : Fin n, l ≤ c.1 → g c = 0) :
    ∑ c, g c = ∑ j : Fin l, g ⟨j, by omega⟩ := by
  set G : ℕ → K := fun c => if h : c < n then g ⟨c, h⟩ else 0 with hG
  have h1 : ∑ c, g c = ∑ c ∈ Finset.range n, G c := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hG, c.2]
  have h2 : ∑ j : Fin l, g ⟨j, by omega⟩ = ∑ j ∈ Finset.range l, G j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => G j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : j.1 < n := by omega
    simp only [hG, this, ↓reduceDIte]
  rw [h1, h2, show n = l + (n - l) by omega, Finset.sum_range_add]
  have h3 : ∑ c ∈ Finset.range (n - l), G (l + c) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [hG]
    split_ifs with h
    · exact hz _ (by simp)
    · rfl
  rw [h3, add_zero]

/-- The top layer map `v ↦ (Bi v)_{l + i}`, `i < m`. -/
def topMap {n l m : ℕ} (hm : m + l = n) (Bi : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun v i := (Bi *ᵥ v) ⟨i + l, by omega⟩
  map_add' a b := by ext i; simp [mulVec_add]
  map_smul' c v := by ext i; simp [mulVec_smul]

/-- The bottom layer map `v ↦ (Bi v)_i`, `i < l`. -/
def botMap {n m : ℕ} (hl : m ≤ n) (Bi : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun v i := (Bi *ᵥ v) ⟨i, by omega⟩
  map_add' a b := by ext i; simp [mulVec_add]
  map_smul' c v := by ext i; simp [mulVec_smul]

/-- The bottom layer `L = {v | (Bi v)_i = 0 for i ≥ l}`. -/
def botSub {n : ℕ} (l : ℕ) (Bi : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) where
  carrier := {v | ∀ c : Fin n, l ≤ c.1 → (Bi *ᵥ v) c = 0}
  add_mem' ha hb c hc := by rw [mulVec_add, Pi.add_apply, ha c hc, hb c hc, add_zero]
  zero_mem' c _ := by simp
  smul_mem' a v hv c hc := by rw [mulVec_smul, Pi.smul_apply, hv c hc, smul_zero]

variable {n l : ℕ} {B Bi : Matrix (Fin n) (Fin n) K} (hBBi : B * Bi = 1)
  {M : ι → Matrix (Fin n) (Fin n) K}
  (htri : ∀ σ a b, b < l → l ≤ a → mv (Bi * M σ * B) a b = 0)
include hBBi htri

omit htri in
/-- `Bi (M v) = (Bi M B) (Bi v)`. -/
theorem conj_mulVec (σ : ι) (v : Fin n → K) : Bi *ᵥ (M σ *ᵥ v) = (Bi * M σ * B) *ᵥ (Bi *ᵥ v) := by
  simp only [mulVec_mulVec, Matrix.mul_assoc, hBBi, Matrix.mul_one]

omit htri in
theorem Bi_B : Bi * B = 1 := mul_eq_one_comm.1 hBBi

/-- **The top layer is a presented subquotient.** -/
theorem pres_top {m : ℕ} (hm : m + l = n) :
    SubPres (fun σ => toLin' (M σ)) (fun σ => toLin' (compF (Bi * M σ * B) m (· + l))) ⊤
      (topMap hm Bi) := by
  refine ⟨fun _ _ _ => Submodule.mem_top, fun x => ?_, fun σ v _ => ?_⟩
  · set w : Fin n → K := fun c => if h : l ≤ c.1 then x ⟨c - l, by omega⟩ else 0 with hw
    refine ⟨B *ᵥ w, Submodule.mem_top, ?_⟩
    ext i
    show (Bi *ᵥ (B *ᵥ w)) _ = x i
    rw [mulVec_mulVec, Bi_B hBBi, one_mulVec, hw]
    simp only [show l ≤ i.1 + l by omega, ↓reduceDIte]
    congr 1; ext; simp
  · ext i
    simp only [toLin'_apply]
    show (Bi *ᵥ (M σ *ᵥ v)) _ = _
    rw [conj_mulVec hBBi]
    simp only [mulVec, dotProduct]
    rw [sum_top hm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [compF, Matrix.of_apply]
      rw [mv_lt _ (by omega) (by omega)]
      rfl
    · intro c hc
      have := htri σ (i.1 + l) c.1 hc (by omega)
      rw [mv_lt _ (by omega) c.2] at this
      rw [this, zero_mul]

/-- **The bottom layer is a presented subquotient.** -/
theorem pres_bot {m : ℕ} (hl : m ≤ n) (hm : m = l) :
    SubPres (fun σ => toLin' (M σ)) (fun σ => toLin' (compF (Bi * M σ * B) m (· + 0)))
      (botSub l Bi) (botMap hl Bi) := by
  subst m
  refine ⟨fun σ v hv c hc => ?_, fun x => ?_, fun σ v hv => ?_⟩
  · show (Bi *ᵥ (toLin' (M σ) v)) c = 0
    rw [toLin'_apply, conj_mulVec hBBi]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d.1 < l
    · have := htri σ c.1 d.1 hd hc
      rw [mv_lt _ c.2 d.2] at this
      rw [this, zero_mul]
    · have : (Bi *ᵥ v) d = 0 := hv d (by omega)
      simp only [mulVec, dotProduct] at this
      rw [this, mul_zero]
  · set w : Fin n → K := fun c => if h : c.1 < l then x ⟨c, h⟩ else 0 with hw
    have hBw : Bi *ᵥ (B *ᵥ w) = w := by rw [mulVec_mulVec, Bi_B hBBi, one_mulVec]
    refine ⟨B *ᵥ w, fun c hc => ?_, ?_⟩
    · rw [hBw, hw]; simp only [show ¬ c.1 < l by omega, ↓reduceDIte]
    · ext i
      show (Bi *ᵥ (B *ᵥ w)) _ = x i
      rw [hBw, hw]; simp only [i.2, ↓reduceDIte]
  · ext i
    simp only [toLin'_apply]
    show (Bi *ᵥ (M σ *ᵥ v)) _ = _
    rw [conj_mulVec hBBi]
    simp only [mulVec, dotProduct]
    rw [sum_bot hl]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [compF, Matrix.of_apply]
      simp only [add_zero]
      rw [mv_lt _ (by omega) (by omega)]
      rfl
    · intro c hc
      have : (Bi *ᵥ v) c = 0 := hv c hc
      simp only [mulVec, dotProduct] at this
      rw [this, mul_zero]

end GroupIso.W19Nu
