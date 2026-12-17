# Reading the formalization

The [formalization map](formalization-map.md) is indexed by manuscript label. The usual Lean name replaces punctuation with underscores and adds the section namespace. For example, `thm:deg2` is `GroupIso.Deg2.thm_deg2`. Section imports are collected by [GroupIso.lean](GroupIso.lean).

## Kinds of statement

1. **Mathematical statements.** Groups, representations, submodules, matrices and cohomology use Mathlib objects. The map names the declarations that express the result and records any restrictions on their hypotheses or conclusions.
2. **Algorithmic statements.** An algorithm is usually expressed as `∃ alg, ComputableInPolyTime alg encIn encOut ∧ ∀ x, Valid x → Spec x (alg x)`. The time bound applies to encoded inputs, and the correctness claim uses the validity hypotheses. Permutation groups are supplied by generators. A nonempty transporter coset is specified by a representative and stabilizer generators. For a bound such as `p^{O(d)} poly(ℓ)`, the instance carries a unary budget of at least `p^d`. Charging time polynomial in the budget permits the stated dependence on the parameter. [Permutation groups](GroupIso/Repr/PermGroup.lean) · [Budgets](GroupIso/Algo/Budget.lean)
3. **Internal algorithm steps.** The map points to the parent algorithm when its proof establishes a property internally. Other steps have separate statements for a dimension estimate, progress bound, orbit identity, or subroutine.
4. **Cited results.** Project axioms are declared in `GroupIso.Cited`. For a cited algorithm the assumption specifies correctness and running time together. A derived-form axiom includes the passage from the published theorem to the representation used by the manuscript. That passage is part of the assumption. [Axiom guide](axiom-review.md)

## Checking one module

Build the library first. To re-elaborate a source file independently, use the elaboration settings from the Lake configuration. For example, from this directory:

```sh
lake env lean -DmaxSynthPendingDepth=3 -DautoImplicit=false -DrelaxedAutoImplicit=false GroupIso/Main.lean
```

The verification target checks theorem dependencies, including the exact list for `GroupIso.headline`. [Build instructions](README.md) · [Audit commands](GroupIso/Verification/Audit.lean)
