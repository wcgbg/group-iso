import GroupIso.Deg2.W6R4.Transport
import GroupIso.Deg2.R2b.IndexIrred
import GroupIso.MatrixGroup.LC.CentOmega

/-!
# The dual of a classical group is a classical group

`family:classical-groups-over-finite-fields` (the classical groups and the stable range) and `def:explicit-classical-central-product` (natural and dual
modules of the factors of an explicit central product). The image of a classical group
`T ≤ GL(a, K)` in natural coordinates under `g ↦ (g⁻¹)ᵀ` (the action on the dual module) is a
classical group in natural coordinates of the same type, dimension and Witt index
(`classical_dual`): it is `T` itself for `SL`, the conjugate `B T B⁻¹` for `Sp(B)`, the
semilinear conjugate `σ(B) σ(T) σ(B)⁻¹` for `SU(B)` (`σ` the involution), and `P T P⁻¹` for
`Ω(Q)` with `P = Q + Qᵀ` the matrix of the polar form, by `transport_classical_w`. Not a numbered
environment; all proved.
-/

namespace GroupIso.W6R4

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Coords GroupIso.Deg2.R2bIndex

variable {K : Type*} [Field K] {a : ℕ}

/-- The dual action `g ↦ (g⁻¹)ᵀ` on `GL(a, K)`. -/
noncomputable abbrev invT : GL (Fin a) K →* GL (Fin a) K := (natRep (K := K) (a := a) true).toHomUnits

theorem invT_val (g : GL (Fin a) K) :
    ((invT g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) =
      (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ := rfl

theorem invT_invT (g : GL (Fin a) K) : invT (invT g) = g := by
  apply Units.ext
  rw [invT_val, ← map_inv, invT_val, inv_inv, transpose_transpose]

theorem map_congr_on {G H : Type*} [Group G] [Group H] (T : Subgroup G) {f f' : G →* H}
    (h : ∀ t ∈ T, f t = f' t) : T.map f = T.map f' := by
  ext g
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (h t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, h t ht⟩

/-- If `gᵀ B g' = B` with `B` invertible, then `(g⁻¹)ᵀ = B g' B⁻¹`. -/
theorem invT_eq_conj {g g' : GL (Fin a) K} {B : GL (Fin a) K}
    (h : (g : Matrix (Fin a) (Fin a) K)ᵀ * (B : Matrix (Fin a) (Fin a) K) *
      (g' : Matrix (Fin a) (Fin a) K) = B) :
    invT g = B * g' * B⁻¹ := by
  apply Units.ext
  rw [invT_val]
  have hg : (g : Matrix (Fin a) (Fin a) K) * ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgT : (g : Matrix (Fin a) (Fin a) K)ᵀ * (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ
      = 1 := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
  have hB : (B : Matrix (Fin a) (Fin a) K) * ((B⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- `g⁻ᵀ = g⁻ᵀ (gᵀ B g) B⁻¹ g⁻¹ ... `
  calc (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ
      = (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ *
          ((g : Matrix (Fin a) (Fin a) K)ᵀ * (B : Matrix (Fin a) (Fin a) K) *
            (g' : Matrix (Fin a) (Fin a) K)) *
          ((B⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by
        rw [h, Matrix.mul_assoc, hB, Matrix.mul_one]
    _ = ((((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * (g : Matrix (Fin a) (Fin a) K)ᵀ) *
          (B : Matrix (Fin a) (Fin a) K) * (g' : Matrix (Fin a) (Fin a) K) *
          ((B⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by simp only [Matrix.mul_assoc]
    _ = (B : Matrix (Fin a) (Fin a) K) * (g' : Matrix (Fin a) (Fin a) K) *
          ((B⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by
        rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one,
          Matrix.one_mul]
    _ = _ := by simp only [Units.val_mul]

/-- The conjugation `g ↦ N g N⁻¹`, written as the transport of `W3Coords.classical_transport`
with the identity of `K`. -/
theorem transport_refl_apply (N g : GL (Fin a) K) :
    ((MulAut.conj N).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix (RingEquiv.refl K) :
      Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) g = N * g * N⁻¹ := by
  apply Units.ext
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Units.val_mul]
  congr 2

theorem matrix_eq_of_forms' {M N : Matrix (Fin a) (Fin a) K}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem transport_apply (σ : K ≃+* K) (N g : GL (Fin a) K) :
    ((MulAut.conj N).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) g =
      N * Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom g * N⁻¹ := rfl

/-- The polar form is preserved by the orthogonal group: `gᵀ (Q + Qᵀ) g = Q + Qᵀ`. -/
theorem polar_preserved {Q : Matrix (Fin a) (Fin a) K} {g : GL (Fin a) K} (hg : g ∈ orthSub Q) :
    (g : Matrix (Fin a) (Fin a) K)ᵀ * (Q + Qᵀ) * (g : Matrix (Fin a) (Fin a) K) = Q + Qᵀ := by
  refine matrix_eq_of_forms' fun u v => ?_
  have h1 : ∀ x y : Fin a → K, x ⬝ᵥ (Q + Qᵀ) *ᵥ y = LCCent.pol Q x y := fun x y => rfl
  rw [dot_congr, h1, h1]
  have hq : ∀ x, quadForm Q ((g : Matrix (Fin a) (Fin a) K) *ᵥ x) = quadForm Q x := hg
  have e := LCCent.quad_add (Q := Q) ((g : Matrix (Fin a) (Fin a) K) *ᵥ u)
    ((g : Matrix (Fin a) (Fin a) K) *ᵥ v)
  rw [← mulVec_add, hq, hq, hq, LCCent.quad_add] at e
  linear_combination -e

/-- **The dual of a classical group is a classical group** of the same type, dimension and Witt
index. -/
theorem classical_dual {a₀ w : ℕ} {T : Subgroup (GL (Fin a) K)}
    (hT : IsClassicalMatrixGroup a₀ w T) : IsClassicalMatrixGroup a₀ w (T.map invT) := by
  obtain ⟨ha, hcases⟩ := hT
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, hW, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, hW, h⟩ |
    ⟨Q, hQu, hW, h⟩
  · -- `SL`: the dual group is `T` itself
    refine ⟨ha, Or.inl (Set.ext fun g => ?_)⟩
    simp only [SetLike.mem_coe, Subgroup.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : (t : Matrix (Fin a) (Fin a) K).det = 1 := by
        have := (Set.ext_iff.1 h t).1 ht; exact this
      rw [invT_val, det_transpose]
      have h2 : (t : Matrix (Fin a) (Fin a) K).det *
          ((t⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      rw [ht', one_mul] at h2
      exact h2
    · intro hg
      refine ⟨invT g, ?_, ?_⟩
      · show invT g ∈ (T : Set (GL (Fin a) K))
        rw [h]
        show (invT g : Matrix (Fin a) (Fin a) K).det = 1
        rw [invT_val, det_transpose]
        have h2 : (g : Matrix (Fin a) (Fin a) K).det *
            ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1 := by
          rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
        rw [hg, one_mul] at h2
        exact h2
      · exact invT_invT g
  · -- `Sp`: conjugation by the form
    have hBU : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hBu
    have hT' : IsClassicalMatrixGroup a₀ w T := ⟨ha, Or.inr (Or.inl ⟨B, hBu, hskew, hdiag, hW, h⟩)⟩
    have e : T.map invT = T.map ((MulAut.conj hBU.unit).toMonoidHom.comp
        (Units.map (RingEquiv.mapMatrix (RingEquiv.refl K) :
          Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) := by
      refine map_congr_on T fun t ht => ?_
      rw [transport_refl_apply]
      apply invT_eq_conj
      have : t ∈ (T : Set (GL (Fin a) K)) := ht
      rw [h] at this
      simpa using this
    rw [e]
    exact transport_classical_w (RingEquiv.refl K) hBU.unit hT'
  · -- `SU`: semilinear conjugation by the form
    have hBs : IsUnit (B.map σ) := (Matrix.isUnit_iff_isUnit_det _).2 (map_det_isUnit (σ := σ) B hBu)
    have hT' : IsClassicalMatrixGroup a₀ w T :=
      ⟨ha, Or.inr (Or.inr (Or.inl ⟨σ, hσ1, hσ2, B, hBu, hBh, hW, h⟩))⟩
    have hσσ : ∀ c, σ (σ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
    have e : T.map invT = T.map ((MulAut.conj hBs.unit).toMonoidHom.comp
        (Units.map (RingEquiv.mapMatrix σ :
          Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) := by
      refine map_congr_on T fun t ht => ?_
      rw [transport_apply]
      apply invT_eq_conj
      have : t ∈ (T : Set (GL (Fin a) K)) := ht
      rw [h] at this
      obtain ⟨-, ht2⟩ := this
      have h2 := congrArg (fun M : Matrix (Fin a) (Fin a) K => M.map σ) ht2
      simp only [Matrix.map_mul, transpose_map] at h2
      have hmm : ((t : Matrix (Fin a) (Fin a) K).map σ).map σ = t := by ext i j; simp [hσσ]
      rw [hmm] at h2
      simpa using h2
    rw [e]
    exact transport_classical_w σ hBs.unit hT'
  · -- `Ω`: conjugation by the polar form
    have hPU : IsUnit (Q + Qᵀ) := (Matrix.isUnit_iff_isUnit_det _).2 hQu
    have hT' : IsClassicalMatrixGroup a₀ w T := ⟨ha, Or.inr (Or.inr (Or.inr ⟨Q, hQu, hW, h⟩))⟩
    have e : T.map invT = T.map ((MulAut.conj hPU.unit).toMonoidHom.comp
        (Units.map (RingEquiv.mapMatrix (RingEquiv.refl K) :
          Matrix (Fin a) (Fin a) K ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom)) := by
      refine map_congr_on T fun t ht => ?_
      rw [transport_refl_apply]
      apply invT_eq_conj
      rw [h] at ht
      have hle : ⁅orthSub Q, orthSub Q⁆ ≤ orthSub Q := Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => by
        rw [commutatorElement_def]
        exact (orthSub Q).mul_mem ((orthSub Q).mul_mem ((orthSub Q).mul_mem h₁ h₂)
          ((orthSub Q).inv_mem h₁)) ((orthSub Q).inv_mem h₂)
      have hto : t ∈ orthSub Q := hle ht
      simpa using polar_preserved hto
    rw [e]
    exact transport_classical_w (RingEquiv.refl K) hPU.unit hT'

end GroupIso.W6R4
