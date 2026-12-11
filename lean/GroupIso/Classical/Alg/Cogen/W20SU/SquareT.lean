import GroupIso.Classical.Alg.Cogen.W20SU.KToFp
import GroupIso.Classical.CharTwo.Squares

/-!
# The unitary tensor square is injective over its prime-field enveloping algebra

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:su-square`;
`family:binary-images`, prime-field restriction of the defining-field injectives), namespace
`GroupIso.W20CogenSU`.

`family_su_square` gives, for the unitary group `U(σ, H)` acting on `T = V ⊗ V` by `X ↦ g X gᵀ`,
that `T` and `T/A` (`A = altSub`, the alternating tensors) are injective over the defining-field
enveloping algebra `End_{K[x]}(T)`, and that the scalars `K · 1` lie in the prime-field enveloping
algebra (`family:su-square`). By `isAInjective_of_K`, `T` and `T/A` are injective over the
prime-field enveloping algebra (`su_square_isAInjective`).

All proved; no new citation (`family_su_square` uses `Cited.steinberg_leviSquare_disjoint`).
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical

/-- **`T` and `T/A` are injective over the prime-field enveloping algebra of the unitary tensor
square** (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-images`). -/
theorem su_square_isAInjective {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid)
    (hS : (ClForm.unitary σ H).Stable) :
    IsAInjective (toIntRep (sqRep (uG σ H))) (toIntRep (sqRep (uG σ H)))
        (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup
        (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup ∧
      IsAInjective (toIntRep (sqRep (uG σ H))) (toIntRep (sqRep (uG σ H)))
        (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup
        (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup := by
  obtain ⟨-, h1, h2, -, -, hsc, -⟩ := family_su_square σ H hV hS
  refine ⟨isAInjective_of_K _ ⊤ ⊥ (fun g x hx => ?_) hsc h1,
    isAInjective_of_K _ ⊤ altSub (fun g x hx => sqRep_altSub _ g hx) hsc h2⟩
  rw [(Submodule.mem_bot K).1 hx, map_zero]
  exact Submodule.zero_mem _

end GroupIso.W20CogenSU
