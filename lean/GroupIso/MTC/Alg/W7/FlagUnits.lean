import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Matrix units of a quotient `∏_j Mat(a_j, K_j)`

`lem:obstruction-space-structure`. Let `π : S → ∏_j Mat(a_j, K_j)` be a surjective ring homomorphism with kernel
`J` (given as an additive map on the ambient ring, multiplicative on `S`), and `ε_j ∈ S` lifts of
the matrix units `e_11` of the factors.

* `prim_of_pi`: `ε_j` is *primitive modulo `J`*: if `x ε_j ∉ J` then `y x ε_j ≡ ε_j (mod J)` for
  some `y ∈ S` (the column `π(x ε_j)` is nonzero; a row matrix unit brings it back to `e_11`).
* `cover_of_pi`: `1 ≡ Σ_{j, r} u_{jr} ε_j v_{jr} (mod J)`, with `π(u_{jr}) = e_{r1}`,
  `π(v_{jr}) = e_{1r}` in the factor `j`.
-/

namespace GroupIso.W7MTC

open Matrix

variable {A : Type*} [Ring A] {t : ℕ} {K : Fin t → Type*} [∀ j, Field (K j)] {a : Fin t → ℕ}
  (ha : ∀ j, 0 < a j)

/-- The matrix unit `e_11` of the factor `j`. -/
def e11P (j : Fin t) : (j : Fin t) → Matrix (Fin (a j)) (Fin (a j)) (K j) :=
  Pi.single j (Matrix.single ⟨0, ha j⟩ ⟨0, ha j⟩ 1)

variable (S : Subring A) (J : Set A)
  (π : A →+ ((j : Fin t) → Matrix (Fin (a j)) (Fin (a j)) (K j)))
  (hmul : ∀ y ∈ S, ∀ z ∈ S, π (y * z) = π y * π z)
  (hsurj : ∀ w, ∃ y ∈ S, π y = w) (hker : ∀ y ∈ S, π y = 0 ↔ y ∈ J)

theorem pi_single_mul_pi_single (j : Fin t) (m m' : Matrix (Fin (a j)) (Fin (a j)) (K j)) :
    (Pi.single j m : (j : Fin t) → Matrix (Fin (a j)) (Fin (a j)) (K j)) * Pi.single j m' =
      Pi.single j (m * m') := by
  funext j'
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

theorem mul_pi_single (j : Fin t) (f : (j : Fin t) → Matrix (Fin (a j)) (Fin (a j)) (K j))
    (m : Matrix (Fin (a j)) (Fin (a j)) (K j)) :
    f * Pi.single j m = Pi.single j (f j * m) := by
  funext j'
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

include hmul hsurj hker in
/-- **Lifts of `e_11` are primitive modulo `J`.** -/
theorem prim_of_pi {j : Fin t} {ε : A} (hε : ε ∈ S) (hπε : π ε = e11P ha j) :
    ∀ x ∈ S, x * ε ∉ J → ∃ y ∈ S, y * x * ε - ε ∈ J := by
  classical
  intro x hx hxε
  have hxεS : x * ε ∈ S := S.mul_mem hx hε
  have hne : π (x * ε) ≠ 0 := fun h => hxε ((hker _ hxεS).1 h)
  rw [hmul _ hx _ hε, hπε, e11P, mul_pi_single] at hne
  have hcol : ∃ r, π x j r ⟨0, ha j⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have : π x j * Matrix.single ⟨0, ha j⟩ ⟨0, ha j⟩ (1 : K j) = 0 := by
      ext r c
      by_cases hc : c = ⟨0, ha j⟩
      · subst hc; simp [hall r]
      · exact mul_single_apply_of_ne _ _ _ _ _ hc _
    rw [this, Pi.single_zero]
  obtain ⟨r, hr⟩ := hcol
  obtain ⟨y, hyS, hy⟩ := hsurj (Pi.single j (Matrix.single ⟨0, ha j⟩ r (π x j r ⟨0, ha j⟩)⁻¹))
  refine ⟨y, hyS, (hker _ (S.sub_mem (S.mul_mem (S.mul_mem hyS hx) hε) hε)).1 ?_⟩
  rw [map_sub, hmul _ (S.mul_mem hyS hx) _ hε, hmul _ hyS _ hx, hy, hπε, e11P, sub_eq_zero,
    mul_pi_single]
  congr 1
  rw [Pi.mul_apply, Pi.single_eq_same, single_mul_mul_single, inv_mul_cancel₀ hr, mul_one]

include hmul hsurj hker in
/-- **A cover of `1` by the matrix units** (`lem:obstruction-space-structure`). -/
theorem cover_of_pi (h1S : (1 : A) ∈ S) (hπ1 : π 1 = 1) (ε : Fin t → A) (hε : ∀ j, ε j ∈ S)
    (hπε : ∀ j, π (ε j) = e11P ha j) :
    ∃ (u v : (Σ j : Fin t, Fin (a j)) → A), (∀ k, u k ∈ S) ∧ (∀ k, v k ∈ S) ∧
      1 - ∑ k, u k * ε k.1 * v k ∈ J := by
  classical
  choose u hu hπu using fun k : Σ j : Fin t, Fin (a j) =>
    hsurj (Pi.single k.1 (Matrix.single k.2 ⟨0, ha k.1⟩ 1))
  choose v hv hπv using fun k : Σ j : Fin t, Fin (a j) =>
    hsurj (Pi.single k.1 (Matrix.single ⟨0, ha k.1⟩ k.2 1))
  refine ⟨u, v, hu, hv, ?_⟩
  have hmem : ∀ k, u k * ε k.1 * v k ∈ S := fun k => S.mul_mem (S.mul_mem (hu k) (hε _)) (hv k)
  have hsumS : ∑ k, u k * ε k.1 * v k ∈ S := S.sum_mem fun k _ => hmem k
  refine (hker _ (S.sub_mem h1S hsumS)).1 ?_
  rw [map_sub, map_sum, hπ1, sub_eq_zero]
  have hterm : ∀ k : Σ j : Fin t, Fin (a j), π (u k * ε k.1 * v k) =
      Pi.single k.1 (Matrix.single k.2 k.2 1) := by
    intro k
    rw [hmul _ (S.mul_mem (hu k) (hε _)) _ (hv k), hmul _ (hu k) _ (hε _), hπu, hπv, hπε, e11P,
      pi_single_mul_pi_single, pi_single_mul_pi_single, single_mul_single_same,
      single_mul_single_same, one_mul, one_mul]
  simp only [hterm]
  rw [Fintype.sum_sigma]
  funext j
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
  simp only [Pi.one_apply]
  ext r c
  rw [Matrix.sum_apply]
  by_cases hrc : r = c
  · subst hrc
    simp [Matrix.single]
  · rw [Finset.sum_eq_zero fun b _ => by
      simp only [Pi.single_eq_same, Matrix.single, Matrix.of_apply]
      exact ite_eq_right_iff.2 fun h : b = r ∧ b = c => absurd (h.1.symm.trans h.2) hrc]
    simp [hrc]

end GroupIso.W7MTC
