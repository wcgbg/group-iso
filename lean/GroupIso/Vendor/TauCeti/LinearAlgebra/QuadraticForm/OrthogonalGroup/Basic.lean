/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Vendored from TauCeti: the orthogonal group of a quadratic form

**Source.** https://github.com/TauCetiProject/TauCeti, commit
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (the revision pinned by the `lake-manifest.json` of
https://github.com/AxiomMath/CFSG at commit `965a0775e82217494217503621b843e1b0e1e337`), file
`TauCeti/LinearAlgebra/QuadraticForm/OrthogonalGroup/Basic.lean`. Apache License 2.0.

**Changes.**
* Only `TauCeti.QuadraticMap.orthogonalGroup`, `mem_orthogonalGroup_iff` and
  `map_app_of_mem_orthogonalGroup` are copied (the declarations that the vendored CFSG files use);
  their text is unchanged. The rest of the 1496-line file and its TauCeti imports are dropped.
* The Lean module-system keywords (`module`, `public import`, `public section`) are removed and
  the imports are replaced by the single Mathlib import these declarations need.
* The original module docstring is replaced by this one; the docstrings of the copied declarations
  are kept.
-/

open QuadraticMap

universe u v w

namespace TauCeti

namespace QuadraticMap

section CommSemiring

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The orthogonal group of a quadratic map: the linear automorphisms of `M` that preserve `Q`.

Mathlib's `Matrix.orthogonalGroup n R` is a coordinate version of this for the standard form on
`n → R`: its matrices preserve `x ↦ ∑ i, x i ^ 2`, and are all of its isometries as soon as `2` is
not a zero divisor in `R`. `QuadraticMap.IsometryEquiv Q Q` is the same underlying set as
`orthogonalGroup Q` (see `orthogonalGroupEquivIsometryEquiv`) but carries no group structure. -/
def orthogonalGroup (Q : QuadraticMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {f | ∀ m, Q (f m) = Q m}
  one_mem' _ := rfl
  mul_mem' hf hg m := (hf _).trans (hg m)
  inv_mem' {f} hf m := by
    have h := hf (f.symm m)
    rwa [f.apply_symm_apply, eq_comm] at h

variable {Q : QuadraticMap R M N}

@[simp]
theorem mem_orthogonalGroup_iff {f : M ≃ₗ[R] M} :
    f ∈ orthogonalGroup Q ↔ ∀ m, Q (f m) = Q m := Iff.rfl

/-- The defining property of an orthogonal automorphism, in the form in which it rewrites.

This is deliberately not a `simp` lemma: its left-hand side `Q (f m)` matches every application
of every quadratic map to every linear equivalence, and discharging the side goal
`f ∈ orthogonalGroup Q` unfolds through `mem_orthogonalGroup_iff` to `∀ m, Q (f m) = Q m`, which
this lemma applies to again. Name it explicitly in the `simp` calls that want it. -/
theorem map_app_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (m : M) :
    Q (f m) = Q m := hf m

end CommSemiring

end QuadraticMap

end TauCeti
