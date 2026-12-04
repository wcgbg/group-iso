import GroupIso.Deg2.W9Forms.SpecD

/-!
# The form equations of one characteristic-two branch: cosets of the instance

* `solSet_mul'`, `solSet_autSet'`: the solutions of an instance of `cor:form-tuples-char2`, with
  quadratic tuples, form a coset of its automorphism group;
* `I0Spec`: the data of the `I_0` summands extracted from the specification of
  `family:representation-reduction`.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

section Cosets

variable {K : Type*} [CommRing K] {dec : FElt → K} {X : MTC.FormInst}

theorem solSet_mul' {L₀ U : GL (Fin X.n) K} (h₀ : L₀ ∈ X.SolSet dec) (hU : U ∈ X.AutSet dec) :
    L₀ * U ∈ X.SolSet dec := by
  obtain ⟨h₀₁, h₀₂⟩ := h₀
  obtain ⟨hU₁, hU₂⟩ := hU
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [h₀₁ i]
    conv_lhs => rw [← hU₁ i]
    simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
  · have e1 := h₀₂ j
    have e2 := hU₂ j
    simp only [MTC.decQFTuple, decQF_eq, polyComp_qPoly_transpose] at e1 e2 ⊢
    rw [e1, show ((L₀ * U : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * decMat dec X.n X.n
        (X.g.getD j []) *
      ((L₀ * U : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ = (L₀ : Matrix (Fin X.n) (Fin
          X.n) K) *
        ((U : Matrix (Fin X.n) (Fin X.n) K) * decMat dec X.n X.n (X.g.getD j []) * (U : Matrix
            (Fin X.n) (Fin X.n) K)ᵀ) *
        (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ by simp only [Units.val_mul, transpose_mul,
            Matrix.mul_assoc]]
    set B := decMat dec X.n X.n (X.g.getD j [])
    calc qPoly ((L₀ : Matrix (Fin X.n) (Fin X.n) K) * B * (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ)
        = MTC.polyComp (qPoly B) (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ := (polyComp_qPoly_transpose
            B _).symm
      _ = MTC.polyComp (qPoly ((U : Matrix (Fin X.n) (Fin X.n) K) * B * (U : Matrix (Fin X.n) (Fin
          X.n) K)ᵀ))
          (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by rw [e2]
      _ = _ := polyComp_qPoly_transpose _ _

theorem solSet_autSet' {L₀ L : GL (Fin X.n) K} (h₀ : L₀ ∈ X.SolSet dec)
    (h : L ∈ X.SolSet dec) : L₀⁻¹ * L ∈ X.AutSet dec := by
  obtain ⟨h₀₁, h₀₂⟩ := h₀
  obtain ⟨h₁, h₂⟩ := h
  have hu : ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) *
      (L₀ : Matrix (Fin X.n) (Fin X.n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have key : ∀ B : Matrix (Fin X.n) (Fin X.n) K,
      ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * ((L₀ : Matrix (Fin X.n) (Fin X.n)
          K) * B * (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ) *
        ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ = B := by
    intro B
    calc ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * ((L₀ : Matrix (Fin X.n) (Fin
        X.n) K) * B *
          (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ) * ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin
              X.n) K)ᵀ
        = (((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * (L₀ : Matrix (Fin X.n) (Fin
            X.n) K)) * B *
            (((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * (L₀ : Matrix (Fin X.n)
                (Fin X.n) K))ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [hu]; simp
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e : (L : Matrix (Fin X.n) (Fin X.n) K) * MTC.decTuple dec X.n X.B X.A.length i * (L :
      Matrix (Fin X.n) (Fin X.n) K)ᵀ =
        (L₀ : Matrix (Fin X.n) (Fin X.n) K) * MTC.decTuple dec X.n X.B X.A.length i * (L₀ : Matrix
            (Fin X.n) (Fin X.n) K)ᵀ :=
      (h₁ i).symm.trans (h₀₁ i)
    calc ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n)
        K) * MTC.decTuple dec X.n X.B X.A.length i *
          ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ
        = ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * ((L : Matrix (Fin X.n) (Fin
            X.n) K) *
            MTC.decTuple dec X.n X.B X.A.length i * (L : Matrix (Fin X.n) (Fin X.n) K)ᵀ) *
            ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by
          simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [e, key]
  · have e1 := h₀₂ j
    have e2 := h₂ j
    simp only [MTC.decQFTuple, decQF_eq, polyComp_qPoly_transpose] at e1 e2 ⊢
    set B := decMat dec X.n X.n (X.g.getD j [])
    calc qPoly (((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * B *
          ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ)
        = MTC.polyComp (qPoly ((L : Matrix (Fin X.n) (Fin X.n) K) * B * (L : Matrix (Fin X.n) (Fin
            X.n) K)ᵀ))
            ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by
          rw [polyComp_qPoly_transpose]
          simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
      _ = MTC.polyComp (qPoly ((L₀ : Matrix (Fin X.n) (Fin X.n) K) * B * (L₀ : Matrix (Fin X.n)
          (Fin X.n) K)ᵀ))
            ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by rw [← e1, ← e2]
      _ = qPoly B := by rw [polyComp_qPoly_transpose, key]

end Cosets

end

end GroupIso.W9Forms
