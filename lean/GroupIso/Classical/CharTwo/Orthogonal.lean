import GroupIso.Classical.CharTwo.BinaryAcyclic

/-!
# Characteristic two (Appendix C.4): part Orthogonal

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.
-/

namespace GroupIso.Classical

open Matrix

/-! ## Orthogonal groups in characteristic two -/

section Orthogonal

variable {K : Type} [Field K] {n : ℕ}

/-- The upper-triangular matrix `U` of a quadratic form, `Q(v) = vᵀ U v`. -/
def qMat (Q : QuadraticForm K (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then Q (Pi.single i 1) else
    if i < j then QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) else 0

/-- The representative `X = J⁻¹ U J⁻¹ ∈ T` of the quadratic class of `Q` under the polar
identification `V ≅ V^*` (`family:orthogonal-statements`), so that `x X = ω` and `f_Q(v ⊗ v) = Q(v)`. -/
noncomputable def qRepX (Q : QuadraticForm K (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  (polarMat Q)⁻¹ * qMat Q * (polarMat Q)⁻¹

/-- The tensor-product polar pairing `⟨u₁ ⊗ u₂, v₁ ⊗ v₂⟩ = b(u₁, v₁) b(u₂, v₂)` on `T`
(`family:orthogonal-statements`), in coordinates. -/
def polPair (J : Matrix (Fin n) (Fin n) K) (Y Z : Matrix (Fin n) (Fin n) K) : K :=
  ∑ a, ∑ b, ∑ c, ∑ d, Y a b * Z c d * J a c * J b d

/-- `f_Q(s) = ⟨X, s⟩` (`family:orthogonal-statements`), as a linear functional on `T` (restricted to `Γ` in the
paper). -/
def fQ (J X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun s := polPair J X s
  map_add' s s' := by
    simp only [polPair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    simp only [polPair, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The orthogonal injective models of `family:orthogonal-image` for a polar Gram matrix `J` and a
representative `X` of the quadratic class, as subquotients of `T ⊕ T`: `I_H = T/Kω`,
`I_W = T/(A + K X)`, and `I_0 = T/(ker f_Q + K X)` (`m` odd, `ker f_Q ≤ Γ`) or
`(T ⊕ T)/{(s + c X, f_Q(s) ω) : s ∈ Γ, c ∈ K}` (`m` even). -/
noncomputable def orthInjModelsJX (J X : Matrix (Fin n) (Fin n) K) :
    List (Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ×
      Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :=
  [(Submodule.prod ⊤ ⊥, Submodule.prod (K ∙ omegaMat J) ⊥),
   (Submodule.prod ⊤ ⊥, Submodule.prod (altSub ⊔ K ∙ X) ⊥),
   if Even (n / 2) then
     (⊤, (Submodule.prod symSub (⊤ : Submodule K K)).map
        (LinearMap.prod ((LinearMap.fst K _ K) + (LinearMap.toSpanSingleton K _ X).comp
            (LinearMap.snd K _ K))
          ((LinearMap.toSpanSingleton K _ (omegaMat J)).comp ((fQ J X).comp (LinearMap.fst K _ K)))))
   else (Submodule.prod ⊤ ⊥, Submodule.prod ((symSub ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X) ⊥)]

/-- The orthogonal injective models of `Q` (`family:orthogonal-image`). -/
noncomputable def orthInjModels (Q : QuadraticForm K (Fin n → K)) :
    List (Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ×
      Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :=
  orthInjModelsJX (polarMat Q) (qRepX Q)

end Orthogonal

end GroupIso.Classical
