import GroupIso.Classical.W6CubH1.OnsCore

/-!
# An element of `SO(Z)` without fixed vectors (wave 6, key `CubH1`)

Helper for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`: "In nonsplit
type, `L ≅ GL(m, K) × S`, where `S = SO(Z)` is cyclic of order `|K| + 1`"), namespace
`GroupIso.W6CubH1`. Let `q_Z` be an anisotropic quadratic form on `Z = K²` over a field of
characteristic two, with symmetric invertible polar Gram matrix `H`. The reflections in the two
basis vectors, `σ₁ = [[1, h/α], [0, 1]]` and `σ₂ = [[1, 0], [h/β, 1]]` (`h = H₀₁`,
`α = q_Z(e₀)`, `β = q_Z(e₁)`), are isometries of order two, and their commutator
`T₀ = (σ₁σ₂)²` satisfies `det(T₀ - 1) = (h²/(αβ))² ≠ 0` (`exists_torus_elt`). The commutator is
used, rather than a generator of `SO(Z)`, because it lies in `Ω` without the Dickson invariant:
it is a commutator of isometries.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [CharP K 2] {qZ : QuadraticForm K (Fin 2 → K)}
  {H : Matrix (Fin 2) (Fin 2) K}

theorem two_eq_zero' : (2 : K) = 0 := CharTwo.two_eq_zero

omit [CharP K 2] in
theorem qZ_expand (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (z : Fin 2 → K) :
    qZ z = qZ (Pi.single 0 1) * z 0 ^ 2 + H 0 1 * (z 0 * z 1) + qZ (Pi.single 1 1) * z 1 ^ 2 := by
  have hz : z = z 0 • (Pi.single 0 1 : Fin 2 → K) + z 1 • (Pi.single 1 1 : Fin 2 → K) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hz]
  rw [QuadraticMap.map_add qZ, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hqZ]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  ring

theorem H_diag (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (i : Fin 2) : H i i = 0 := by
  have h := hqZ (Pi.single i 1) (Pi.single i 1)
  rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero] at h
  fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm

theorem H01_ne (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hHu : IsUnit H.det) :
    H 0 1 ≠ 0 := by
  intro h0
  rw [Matrix.det_fin_two, H_diag hqZ 0, H_diag hqZ 1, h0] at hHu
  simp at hHu

/-- **A commutator of two reflections of `Z` without fixed vectors** (`tensor:omega-cubic-cohomology`). -/
theorem exists_torus_elt (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
    (hHu : IsUnit H.det) (haniso : ∀ z, qZ z = 0 → z = 0) :
    ∃ σ₁ σ₂ : GL (Fin 2) K, (∀ z, qZ ((σ₁ : Matrix (Fin 2) (Fin 2) K) *ᵥ z) = qZ z) ∧
      (∀ z, qZ ((σ₂ : Matrix (Fin 2) (Fin 2) K) *ᵥ z) = qZ z) ∧
      IsUnit (((σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) - 1).det := by
  set α := qZ (Pi.single 0 1) with hαdef
  set β := qZ (Pi.single 1 1) with hβdef
  set h := H 0 1 with hhdef
  have hα : α ≠ 0 := fun h0 => by
    have := congrFun (haniso _ h0) 0
    simp at this
  have hβ : β ≠ 0 := fun h0 => by
    have := congrFun (haniso _ h0) 1
    simp at this
  have hh : h ≠ 0 := H01_ne hqZ hHu
  set c := h / α with hcdef
  set d := h / β with hddef
  have hc : α * c = h := by rw [hcdef]; field_simp
  have hd : β * d = h := by rw [hddef]; field_simp
  have hc0 : c ≠ 0 := div_ne_zero hh hα
  have hd0 : d ≠ 0 := div_ne_zero hh hβ
  set M₁ : Matrix (Fin 2) (Fin 2) K := !![1, c; 0, 1] with hM₁def
  set M₂ : Matrix (Fin 2) (Fin 2) K := !![1, 0; d, 1] with hM₂def
  have hM₁ : M₁ * M₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM₁def, Matrix.mul_apply, Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero c
  have hM₂ : M₂ * M₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM₂def, Matrix.mul_apply, Fin.sum_univ_two]
    exact CharTwo.add_self_eq_zero d
  refine ⟨⟨M₁, M₁, hM₁, hM₁⟩, ⟨M₂, M₂, hM₂, hM₂⟩, fun z => ?_, fun z => ?_, ?_⟩
  · change qZ (M₁ *ᵥ z) = qZ z
    rw [qZ_expand hqZ (M₁ *ᵥ z), qZ_expand hqZ z]
    simp only [hM₁def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination (α * c * z 0 * z 1 + h * c * z 1 ^ 2) * (two_eq_zero' (K := K)) +
      (c * z 1 ^ 2) * hc
  · change qZ (M₂ *ᵥ z) = qZ z
    rw [qZ_expand hqZ (M₂ *ᵥ z), qZ_expand hqZ z]
    simp only [hM₂def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination (h * d * z 0 ^ 2 + β * d * z 0 * z 1) * (two_eq_zero' (K := K)) +
      (d * z 0 ^ 2) * hd
  · change IsUnit (M₁ * M₂ * M₁ * M₂ - 1).det
    have hdet : (M₁ * M₂ * M₁ * M₂ - 1).det = (c * d) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp [hM₁def, hM₂def]
      linear_combination (-(c * d) ^ 2 - 2 * c * d) * (two_eq_zero' (K := K))
    rw [hdet, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 (mul_ne_zero hc0 hd0)

end GroupIso.W6CubH1
