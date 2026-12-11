import GroupIso.Deg2.W6Cl.ShiftCount
import GroupIso.Deg2.W5Cl.FixedMain

/-!
# The scalar-shift tuples in odd characteristic: the realized shifts

The shifts realized by an element `g` of `D` (`family:projected-equation-construction`): if `g·x - y` lies in the
correlated scalar subspace `C ≤ Σ` (`family:odd-target-models`), then on every
summand whose scalars are fixed by `D` (`ρ₁(h) I ρ₂(h)ᵀ = I`, `I` the identity rectangle) the first
copies satisfy `ρ₁(g) x' = (y' + λ) ρ₁(g)` for the square matrices `x' = x Iᵀ`, `y' = y Iᵀ`
(`conj_of_shift`); hence `N = g_i` solves the prime-field scalar-shift equation of the summand
(`semEq_of_conj`).
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

/-! ### The identity rectangle -/

section Rect

variable {L : Type*} [Field L] {a b : ℕ}

/-- The identity rectangle `I : a × b`. -/
abbrev idR (a b : ℕ) : Matrix (Fin a) (Fin b) L := scalarRect 1

theorem idR_mul_transpose (hab : a = b) : idR (L := L) a b * (idR (L := L) a b)ᵀ = 1 := by
  subst hab
  ext r c
  simp only [Matrix.mul_apply, transpose_apply, idR, scalarRect, Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · by_cases h : r = c
    · subst h; simp
    · simp [h, Fin.val_eq_val, Ne.symm h]
  · intro y _ hy
    simp [Fin.val_eq_val, Ne.symm hy]
  · simp

theorem idR_transpose_mul (hab : a = b) : (idR (L := L) a b)ᵀ * idR (L := L) a b = 1 := by
  subst hab
  ext r c
  simp only [Matrix.mul_apply, transpose_apply, idR, scalarRect, Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · by_cases h : r = c
    · subst h; simp
    · simp [h, Fin.val_eq_val]
  · intro y _ hy
    simp [Fin.val_eq_val, hy]
  · simp

theorem scalarRect_eq_smul (l : L) : (scalarRect l : Matrix (Fin a) (Fin b) L) = l • idR a b := by
  ext r c
  simp only [scalarRect, idR, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The conjugation equation of a shift** (`family:projected-equation-construction`: `g A g⁻¹ - B = λ I ⟺
gA - Bg = λ g`): if `R₁ I R₂ᵀ = I` and `R₁ X R₂ᵀ = Y + λ I`, then `R₁ (X Iᵀ) = (Y Iᵀ + λ) R₁`. -/
theorem conj_of_shift (hab : a = b) {R₁ : Matrix (Fin a) (Fin a) L} (hR : IsUnit R₁)
    {R₂ : Matrix (Fin b) (Fin b) L} {X Y : Matrix (Fin a) (Fin b) L} {l : L}
    (hfix : R₁ * idR a b * R₂ᵀ = idR a b) (heq : R₁ * X * R₂ᵀ = Y + scalarRect l) :
    R₁ * (X * (idR a b)ᵀ) = (Y * (idR a b)ᵀ + l • 1) * R₁ := by
  have hinv : R₁⁻¹ * R₁ = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hR)
  have hinv' : R₁ * R₁⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hR)
  have h2 : R₂ᵀ = (idR a b)ᵀ * R₁⁻¹ * idR a b := by
    have h := congrArg (fun M => (idR (L := L) a b)ᵀ * R₁⁻¹ * M) hfix
    rw [← h]
    calc R₂ᵀ = ((idR (L := L) a b)ᵀ * idR a b) * R₂ᵀ := by
          rw [idR_transpose_mul hab, Matrix.one_mul]
      _ = (idR a b)ᵀ * (R₁⁻¹ * R₁) * idR a b * R₂ᵀ := by
          rw [hinv, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h2, scalarRect_eq_smul] at heq
  have h3 : R₁ * (X * (idR a b)ᵀ) * R₁⁻¹ = Y * (idR a b)ᵀ + l • 1 := by
    have := congrArg (· * (idR a b)ᵀ) heq
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, idR_mul_transpose hab,
      Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this
  calc R₁ * (X * (idR a b)ᵀ) = R₁ * (X * (idR a b)ᵀ) * R₁⁻¹ * R₁ := by
        rw [Matrix.mul_assoc _ R₁⁻¹, hinv, Matrix.mul_one]
    _ = _ := by rw [h3]

end Rect

/-- **The realized element solves the scalar-shift equation**: if `ρ(g) X = (Y + l) ρ(g)` for the
action `ρ` of `D` on the basic module (`BasicOK`), then `N = g_i` solves `SemEq`. -/
theorem semEq_of_conj {R : ReprRedInst} [Fact R.p.Prime] {F : FieldPres} {a i : ℕ} {δ : Bool}
    {E : FMat} {ρ : R.grp →* GL (Fin a) F.K} (hB : R.BasicOK F a (some (i, δ)) E ρ) (g : R.grp)
    {X Y : Matrix (Fin a) (Fin a) F.K} {l : F.K}
    (h : ((ρ g : GL _ _) : Matrix _ _ F.K) * X = (Y + l • 1) * ((ρ g : GL _ _) : Matrix _ _ F.K)) :
    SemEq R F a E i δ X Y ((R.natGL i g : GL (Fin (R.d i)) (ZMod R.p)) :
      Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) l := by
  obtain ⟨-, -, hint⟩ := hB
  rcases δ with _ | _
  · simp only [SemEq, Bool.false_eq_true, ite_false] at hint ⊢
    intro v w hw
    rw [hint, hint, hw, mulVec_mulVec, h, ← mulVec_mulVec]
  · simp only [SemEq, ite_true] at hint ⊢
    set N := ((R.natGL i g : GL (Fin (R.d i)) (ZMod R.p)) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    have hP : ∀ u, presCoord F a E u = ((ρ g : GL _ _) : Matrix _ _ F.K) *ᵥ presCoord F a E (Nᵀ *ᵥ u) := by
      intro u
      have hDN : ((dualHomR (R.d i) (R.natGL i g) : GL (Fin (R.d i)) (ZMod R.p)) :
          Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) * Nᵀ = 1 := by
        show ((((R.natGL i g)⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) :
          Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)))ᵀ * Nᵀ = 1
        rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
      rw [← hint, mulVec_mulVec, hDN, one_mulVec]
    intro v w hw
    have h1 := hP w
    rw [hw, hP v, mulVec_mulVec, ← h, ← mulVec_mulVec] at h1
    have hinj : Function.Injective
        (fun u => ((ρ g : GL (Fin a) F.K) : Matrix (Fin a) (Fin a) F.K) *ᵥ u) := by
      intro u u' huu
      have := congrArg (fun u => (((ρ g)⁻¹ : GL (Fin a) F.K) : Matrix (Fin a) (Fin a) F.K) *ᵥ u) huu
      simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
      exact this
    exact (hinj h1).symm

end

end GroupIso.W6Cl
