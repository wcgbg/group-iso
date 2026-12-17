/-
Vendored from AxiomMath/CFSG. Released under the Apache License 2.0 (the CFSG repository's
LICENSE file; the original file has no copyright header of its own).
-/
import GroupIso.Vendor.TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import GroupIso.Vendor.CFSG.LieType.BorelTits.OrthogonalForm

/-!
# Vendored from CFSG: commutator spaces and the bundled form of a quadratic form

**Source.** https://github.com/AxiomMath/CFSG, commit
`965a0775e82217494217503621b843e1b0e1e337`, file
`CFSG/RankThree/OrthogonalInvolutions/Basic.lean`. Apache License 2.0.

**Changes.**
* This copy retains `commSpace`, `fixSpace`, their basic lemmas, `toQuadForm`, `toQuadForm_Q`
  and `toQuadForm_Q_apply`. The omitted material includes the involution constructions,
  `toQuadForm_polar_β`, `toQuadForm_perp` and the import
  `TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`.
* The Lean module-system keywords (`module`, `public import`, `public section`, `@[expose]`) are
  removed. The imports `TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic` and
  `CFSG.LieType.BorelTits.OrthogonalForm` are replaced by their vendored copies.
* This header and module docstring are added.
-/

namespace CFSG.RankThree.OrthogonalInvolutions

open Module QuadraticMap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

abbrev commSpace (g : V ≃ₗ[K] V) : Submodule K V :=
  LinearMap.range ((g : V →ₗ[K] V) - 1)

abbrev fixSpace (g : V ≃ₗ[K] V) : Submodule K V :=
  LinearMap.ker ((g : V →ₗ[K] V) - 1)

theorem mem_commSpace {g : V ≃ₗ[K] V} {x : V} : x ∈ commSpace g ↔ ∃ v, g v - v = x := by
  simp [commSpace]

theorem sub_mem_commSpace (g : V ≃ₗ[K] V) (v : V) : g v - v ∈ commSpace g :=
  mem_commSpace.mpr ⟨v, rfl⟩

theorem mem_fixSpace {g : V ≃ₗ[K] V} {v : V} : v ∈ fixSpace g ↔ g v = v := by
  simp [fixSpace, sub_eq_zero]

theorem finrank_commSpace_add_finrank_fixSpace [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    finrank K (commSpace g) + finrank K (fixSpace g) = finrank K V :=
  LinearMap.finrank_range_add_finrank_ker _


def toQuadForm (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) :
    CFSG.LieType.BorelTits.QuadForm K V where
  Q := Q
  polar :=
    { σ := RingEquiv.refl K
      β := polar Q
      add_left := polar_add_left Q
      smul_left := fun c u v => by rw [polar_smul_left, smul_eq_mul]; rfl
      add_right := polar_add_right Q
      smul_right := fun c u v => by rw [polar_smul_right, smul_eq_mul]
      refl := fun u v h => by rw [polar_comm]; exact h
      nondeg := fun u h => hQ.1 u fun v => by rw [polarBilin_apply_apply]; exact h v }
  polar_σ := rfl
  Q_smul := fun c v => by rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]
  Q_add := fun u v => by
    show Q (u + v) = Q u + Q v + QuadraticMap.polar Q u v
    rw [QuadraticMap.polar]
    ring

@[simp] theorem toQuadForm_Q (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate) (v : V) :
    (toQuadForm Q hQ).Q v = Q v :=
  rfl

theorem toQuadForm_Q_apply {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {g : V ≃ₗ[K] V} (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q) (v : V) :
    (toQuadForm Q hQ).Q ((g : V →ₗ[K] V) v) = (toQuadForm Q hQ).Q v :=
  TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hg v

end CFSG.RankThree.OrthogonalInvolutions
