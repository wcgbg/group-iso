import GroupIso.Classical.P6bPrCubA.SpCoordC

/-!
# The orthogonal coordinate argument: admissible triples in `Ω(Q)`

Helpers for `GroupIso.Classical.binary_same_orthogonal_tri` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.W4PrA`, characteristic 2.

`Ω(Q) ≤ O(Q) ≤ Sp(J)` for the polar Gram matrix `J = polarMat Q` (`oG_le_spG`), so the slot
functionals `P6bPrCubA.slotL J r d` of the symplectic case (the polar identifications) transform
in the same way, and the form `P6bPrCubA.triF J … u` of a cubic tensor is defined as there.

* `orth_van`: if every admissible triple kills `P`, then `triF J … u x₀ x₁ x₂ = 0` for `u ∈ P`
  whenever there are commuting-type elements `h₀, h₁, h₂ ∈ Ω(Q)` of order dividing three with
  `(h_j - 1)(h_l - 1) = 0` and `(h_j + h_j²) x_j = x_j`.
* `orth_van_conj`: the same after conjugating such elements by an isometry `g ∈ O(Q)`: `Ω(Q)` is
  normal in `O(Q)`, so the conjugated elements again form an admissible triple. No correction of
  the Dickson invariant is needed.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section OrthBasic

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

omit [CharP K 2] in
/-- An isometry of `Q` preserves the polar form. -/
theorem oG_le_spG (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K} (hg : g ∈ oG Q) :
    g ∈ spG (polarMat Q) := by
  show ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * polarMat Q * g = polarMat Q
  simpa [Matrix.map_id] using oG_gram Q hg

omit [CharP K 2] in
theorem omega_le_spG (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K}
    (hg : g ∈ omegaG Q) : g ∈ spG (polarMat Q) :=
  oG_le_spG Q (ClForm.derived_le_full (.orthogonal Q) hg)

/-- The polar Gram matrix is a valid symplectic form. -/
theorem polarMat_valid (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid) :
    (polarMat Q)ᵀ = -polarMat Q ∧ (∀ i, polarMat Q i i = 0) ∧ IsUnit (polarMat Q).det := by
  refine ⟨?_, polarMat_diag Q, isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)⟩
  rw [polarMat_transpose]
  ext i j
  simp [CharTwo.neg_eq]

omit [CharP K 2] in
theorem bJ_polarMat (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    bJ (polarMat Q) x y = QuadraticMap.polar Q x y := by
  rw [bJ_apply, polar_eq_dot]

variable [Fintype K]

/-- The functional of a vector moved by `E(h)` absorbs `E(h)`. -/
theorem slotL_comp_eP' (J : Matrix (Fin n) (Fin n) K) (r : ℕ) (d : Bool) {h : GL (Fin n) K}
    (hmem : h ∈ spG J) (h3 : h ^ 3 = 1) {y : Fin n → K}
    (hy : (h : Matrix (Fin n) (Fin n) K) *ᵥ y +
      (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ y) = y) :
    slotL J r d y ∘ₗ eP (Matrix.toLinAlgEquiv'
      (twistDualHom 2 n r d h : Matrix (Fin n) (Fin n) K)) = slotL J r d y := by
  set M := Matrix.toLinAlgEquiv' (twistDualHom 2 n r d h : Matrix (Fin n) (Fin n) K)
  set T := (h : Matrix (Fin n) (Fin n) K)
  have hc := slotL_comp J r d hmem
  have hinv : (((h)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = T * T := by
    have : h⁻¹ = h * h := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ', h3]
    rw [this, Units.val_mul]
  have hT3 : T * T * T = 1 := by
    have := congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K)) h3
    simpa [pow_succ, T] using this
  have e1 : slotL J r d y ∘ₗ M = slotL J r d (T *ᵥ (T *ᵥ y)) := by
    rw [hc, hinv, Matrix.mulVec_mulVec]
  have e2 : slotL J r d y ∘ₗ (M * M) = slotL J r d (T *ᵥ y) := by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, e1, hc, hinv]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT3, Matrix.one_mul]
  rw [eP, LinearMap.comp_add, e1, e2, ← slotL_add, add_comm, hy]

end OrthBasic

section OrthVan

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **Vanishing on admissible triples of `Ω(Q)`** (`tensor:binary-insertion-support`). -/
theorem orth_van (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    (h : Fin 3 → GL (Fin (ns i)) K) (hmem : ∀ j, h j ∈ omegaG Q) (h3 : ∀ j, h j ^ 3 = 1)
    (hX : ∀ j l, j ≠ l → ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (x : Fin 3 → Fin (ns i) → K)
    (hx : ∀ j, (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j +
      (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        x j) = x j) {u} (hu : u ∈ P) :
    triF (polarMat Q) r₁ d₁ r₂ d₂ r₃ d₃ u (x 0) (x 1) (x 2) = 0 := by
  have hmemD : ∀ j, h j ∈ (Fm i).derived := fun j => by rw [hQ]; exact hmem j
  set gs : Fin 3 → (Fm i).derived := fun j => ⟨h j, hmemD j⟩
  have hA : Adm3 (fun j => (Pi.mulSingle i (gs j) : KProd K ns Fm)) := by
    refine adm3_single i gs (fun j => Subtype.ext ?_) hX
    show h j ^ 3 = 1
    exact h3 j
  have hk := hW _ hA u hu
  have hrep : ∀ (r : ℕ) (d : Bool) (j : Fin 3),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i (gs j)) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (h j) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d j =>
    basicRep_mulSingle_eq i r d (gs j)
  simp only [hrep] at hk
  have e1 := slotL_comp_eP' (polarMat Q) r₁ d₁ (omega_le_spG Q (hmem 0)) (h3 0) (hx 0)
  have e2 := slotL_comp_eP' (polarMat Q) r₂ d₂ (omega_le_spG Q (hmem 1)) (h3 1) (hx 1)
  have e3 := slotL_comp_eP' (polarMat Q) r₃ d₃ (omega_le_spG Q (hmem 2)) (h3 2) (hx 2)
  unfold triF
  rw [← e1, ← e2, ← e3, ← ev3_map, hk, map_zero]

/-- **Vanishing on conjugated admissible triples**: for `g ∈ O(Q)` and elements `h'_j ∈ Ω(Q)` as in
`orth_van` for vectors `x'_j`, the form vanishes on `(g⁻¹ x'_0, g⁻¹ x'_1, g⁻¹ x'_2)`. -/
theorem orth_van_conj (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    {g : GL (Fin (ns i)) K} (hg : g ∈ oG Q)
    (h : Fin 3 → GL (Fin (ns i)) K) (hmem : ∀ j, h j ∈ omegaG Q) (h3 : ∀ j, h j ^ 3 = 1)
    (hX : ∀ j l, j ≠ l → ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (x : Fin 3 → Fin (ns i) → K)
    (hx : ∀ j, (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j +
      (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        x j) = x j) {u} (hu : u ∈ P) :
    triF (polarMat Q) r₁ d₁ r₂ d₂ r₃ d₃ u
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 0)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 1)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 2) = 0 := by
  set G := (g : Matrix (Fin (ns i)) (Fin (ns i)) K)
  set G' := ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K)
  have hGG' : G * G' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hG'G : G' * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set h' : Fin 3 → GL (Fin (ns i)) K := fun j => g⁻¹ * h j * g⁻¹⁻¹
  have hcoe : ∀ j, (h' j : Matrix (Fin (ns i)) (Fin (ns i)) K) =
      G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G := fun j => by
    simp only [h', inv_inv, Units.val_mul, G, G']
  refine orth_van i Q hQ r₁ d₁ r₂ d₂ r₃ d₃ P hW h' (fun j => ?_) (fun j => ?_) (fun j l hjl => ?_)
    (fun j => G' *ᵥ x j) (fun j => ?_) hu
  · exact P6Orth.conj_mem_omegaG Q ((oG Q).inv_mem hg) (hmem j)
  · simp only [h']
    rw [conj_pow, h3 j, mul_one, mul_inv_cancel]
  · rw [hcoe, hcoe]
    have e : ∀ H : Matrix (Fin (ns i)) (Fin (ns i)) K, G' * H * G - 1 = G' * (H - 1) * G :=
      fun H => by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG'G]
    rw [e, e]
    calc G' * ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * G *
          (G' * ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * G)
        = G' * (((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * (G * G') *
          ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1)) * G := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGG', Matrix.mul_one, hX j l hjl, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hcoe]
    simp only [Matrix.mulVec_mulVec]
    rw [show G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G * G' =
        G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) by
          rw [Matrix.mul_assoc _ G, hGG', Matrix.mul_one],
      show G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G *
          (G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K)) =
        G' * ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *
          (h j : Matrix (Fin (ns i)) (Fin (ns i)) K)) by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G, hGG', Matrix.one_mul]]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec, hx j]

end OrthVan

end GroupIso.W4PrA
