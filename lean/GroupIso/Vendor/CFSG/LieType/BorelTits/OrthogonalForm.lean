/-
Vendored from AxiomMath/CFSG. Released under the Apache License 2.0 (the CFSG repository's
LICENSE file; the original file has no copyright header of its own).
-/
import GroupIso.Vendor.CFSG.LieType.BorelTits.FormFlag
import Mathlib.Tactic.LinearCombination

/-!
# Vendored from CFSG: quadratic forms with a nondegenerate polar form

**Source.** https://github.com/AxiomMath/CFSG, commit
`965a0775e82217494217503621b843e1b0e1e337`, file `CFSG/LieType/BorelTits/OrthogonalForm.lean`.
Apache License 2.0.

**Changes.**
* This copy retains `QuadForm`, `QuadForm.polar_symm`, `QuadForm.Q_zero` and
  `QuadForm.polar_map_of_Q`. It omits `polar_self`, the matrix section (`orthGroup`,
  `StatedOmega`) and the imports
  `CFSG.LieType.BorelTits.Matrix` and `CFSG.Assembly.LowTwoRankDefs` and the
  `open Matrix CFSG.Assembly.LowTwoRank`.
* The Lean module-system keywords (`module`, `public import`, `public section`) are removed; the
  import `CFSG.LieType.BorelTits.FormFlag` is replaced by its vendored copy, and
  `Mathlib.Tactic.LinearCombination` is imported.
* This header and module docstring are added.
-/

namespace CFSG.LieType.BorelTits

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

structure QuadForm (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  Q : V → K
  polar : ReflForm K V
  polar_σ : polar.σ = RingEquiv.refl K
  Q_smul : ∀ (c : K) (v : V), Q (c • v) = c ^ 2 * Q v
  Q_add : ∀ u v : V, Q (u + v) = Q u + Q v + polar.β u v

namespace QuadForm

variable (Φ : QuadForm K V)

theorem polar_symm (u v : V) : Φ.polar.β u v = Φ.polar.β v u := by
  have h1 := Φ.Q_add u v
  have h2 := Φ.Q_add v u
  rw [add_comm v u] at h2
  linear_combination h2 - h1

theorem Q_zero : Φ.Q 0 = 0 := by
  have := Φ.Q_smul 0 0
  rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at this

theorem polar_map_of_Q {g : V →ₗ[K] V} (hg : ∀ v, Φ.Q (g v) = Φ.Q v) (u v : V) :
    Φ.polar.β (g u) (g v) = Φ.polar.β u v := by
  have h1 := Φ.Q_add (g u) (g v)
  have h2 := Φ.Q_add u v
  rw [← map_add, hg, hg, hg] at h1
  linear_combination h2 - h1

end QuadForm

end CFSG.LieType.BorelTits
