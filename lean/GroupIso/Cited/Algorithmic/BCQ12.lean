import GroupIso.Repr.IsoCoset
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Babai–Codenotti–Qiao: groups without abelian normal subgroups

**Citation.** [BCQ12] L. Babai, P. Codenotti, Y. Qiao, *Polynomial-time isomorphism test for
groups with no abelian normal subgroups*, ICALP 2012, Theorem 1 (decision; there is no
"Theorem 1.1"), with Corollary 1(b) (listing `ISO(G, H)` when there is a unique minimal normal
subgroup) and §5.3 (cosets of isomorphisms). The computation of the full isomorphism coset is
recorded in [GQ2015Arxiv], Introduction ("a generating set for the coset of isomorphisms ... can be
found in polynomial time [BCQ]") and the proof of Corollary 2 (which attributes it to [BCGQ11]).
The dependence on CFSG is explicit in [BCQ12, Lemma 1] (via Cameron's classification) and in the
use of 2-generation of finite simple groups (checked 2026-11-27).

**Use in the paper.** The terminal case of the recursion in the proof of `group:main`
(`group:problem-and-main-results`, `group:main`): groups with trivial solvable radical. A finite group has trivial
solvable radical exactly when it has no nontrivial abelian normal subgroup (the last nontrivial
term of the derived series of a solvable normal subgroup is abelian and normal).

**Dependence on the classification.** The algorithm of [BCQ12] uses the classification of finite
simple groups, through structural facts about the finite simple groups and their automorphism
groups that are known only from it (recorded in wave 23 after the wave 22 audit; the individual
places in [BCQ12] were not rechecked here).

**Formalization status.** Axiom; depends on CFSG; to be formalized.
-/

namespace GroupIso.Cited
open Turing.MultiTapeTM GroupIso.CayleyTable

/-- [BCQ12, Thm 1, Cor 1(b), §5.3] with [GQ2015Arxiv, Introduction and Cor 2]: for groups given by Cayley tables that have no
nontrivial abelian normal subgroup, the coset `Iso(G, H)` is computable in time polynomial in
the group order. Depends on CFSG. -/
axiom bcq12_isoCoset : ∃ alg : CayleyTable × CayleyTable → IsoCosetOut,
  ComputableInPolyTime alg encTablePair encIsoCosetOut ∧
    ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S),
      (letI := hT.group; ∀ N : Subgroup (TableGroup T), N.Normal → IsMulCommutative N → N = ⊥) →
      (letI := hS.group; ∀ N : Subgroup (TableGroup S), N.Normal → IsMulCommutative N → N = ⊥) →
      IsoCosetSpec hT hS (alg (T, S))

end GroupIso.Cited
