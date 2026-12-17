import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Composition factors of permutation groups

**Citation.** [GMP17] R. M. Guralnick, A. Maróti, L. Pyber, *Normalizers of primitive
permutation groups*, Adv. Math. 310 (2017), Proposition 6.1: for `J ≤ Sym(t)`, the product of
the orders of the composition factors of `J` other than alternating groups of degree greater
than `4` is at most `24^{(t-1)/3}`.

**Use in the paper.** `sec:matrix-alternating-dominant`, `thm:large-component` (proof of `thm:large-component`) and
`thm:alternating-dominant-actions` (proof of `thm:alternating-dominant-actions`). The paper uses the consequence
stated here: a simple quotient `J/N` of a subgroup `J ≤ Sym(t)` is a composition factor of `J`,
so if it is not an alternating group of degree at least `5` its order is at most
`24^{(t-1)/3}`.

**Dependence on the classification.** GMP17 prove Proposition 6.1 from A. Maróti, *On the
orders of primitive groups*, J. Algebra 258 (2002), Corollary 1.5, which is derived from the
order bound for primitive groups proved there using the classification of finite simple groups.

**Formalization status.** Axiom; depends on CFSG; to be formalized.
-/

namespace GroupIso.Cited

/-- [GMP17, Prop 6.1], for a single composition factor. If `J ≤ Sym(t)`, `t ≥ 1`, and `J/N` is
simple and not isomorphic to `Alt_n` with `n ≥ 5`, then `|J/N| ≤ 24^{(t-1)/3}`. Depends on
CFSG. -/
axiom gmp17_simpleSection_bound (t : ℕ) (ht : 1 ≤ t) (J : Subgroup (Equiv.Perm (Fin t)))
    (N : Subgroup J) [N.Normal] (hs : IsSimpleGroup (J ⧸ N))
    (hna : ∀ n : ℕ, 5 ≤ n → IsEmpty ((J ⧸ N) ≃* alternatingGroup (Fin n))) :
    (Nat.card (J ⧸ N) : ℝ) ≤ (24 : ℝ) ^ (((t : ℝ) - 1) / 3)

end GroupIso.Cited
