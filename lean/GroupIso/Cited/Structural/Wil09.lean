import Mathlib.GroupTheory.SpecificGroups.Alternating
import GroupIso.Vendor.CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating

/-!
# Automorphisms of alternating groups

**Citation.** [Wil09] R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics
251, Springer, 2009, Theorem 2.3 (`Aut(A_n) ≅ S_n` for `n ≥ 7`).

**Use in the paper.** `sec:matrix-alternating-dominant`, `app:matrix-alternating-realization` (every automorphism of `Alt_a`, `a ≥ 8`, is conjugation by a unique `π ∈ Sym_a`).

**Formalization status.** Proved; no longer an axiom. `wil09_aut_alternating` keeps its name and
type, and is now a theorem derived from the vendored
`CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj`
(`GroupIso/Vendor/CFSG/ThirdParty/QiuzhenCFSG/Theory/AutAlternating.lean`, copied from
https://github.com/AxiomMath/CFSG at commit `965a0775e82217494217503621b843e1b0e1e337`): for
`n ≥ 5`, `n ≠ 6`, the conjugation map `Sₙ → Aut(Aₙ)` is bijective (GLS vol. 3, Thm 5.2.1).
Surjectivity gives existence, injectivity gives uniqueness. The proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

namespace GroupIso.Cited

/-- [Wil09, Thm 2.3]. For `n ≥ 7`, every automorphism of `Alt_n` is conjugation by a unique
permutation in `Sym_n`. Proved from the vendored AxiomMath/CFSG theorem
`CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj`. -/
theorem wil09_aut_alternating (n : ℕ) (hn : 7 ≤ n)
    (φ : alternatingGroup (Fin n) ≃* alternatingGroup (Fin n)) :
    ∃! σ : Equiv.Perm (Fin n), ∀ x : alternatingGroup (Fin n),
      ((φ x : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = σ * x * σ⁻¹ := by
  obtain ⟨hinj, hsurj⟩ :=
    CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj n (by omega) (by omega)
  obtain ⟨σ, hσ⟩ := hsurj φ
  refine ⟨σ, fun x => by rw [← hσ, MulAut.conjNormal_apply], fun τ hτ => hinj ?_⟩
  ext x
  rw [MulAut.conjNormal_apply, hσ, hτ x]

end GroupIso.Cited
