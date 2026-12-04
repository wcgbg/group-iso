/-
Vendored from AxiomMath/CFSG. Released under the Apache License 2.0 (the CFSG repository's
LICENSE file; the original file has no copyright header of its own).
-/
import GroupIso.Vendor.CFSG.RankThree.OrthogonalInvolutions.Basic
import GroupIso.Vendor.CFSG.LieType.BorelTits.Families

/-!
# Vendored from CFSG: the Dickson invariant `dim [V, g] mod 2` is additive on `O(Q)`

**Source.** https://github.com/AxiomMath/CFSG, commit
`965a0775e82217494217503621b843e1b0e1e337`, file
`CFSG/RankThree/OrthogonalInvolutions/Dickson.lean`. Apache License 2.0.

`natCast_finrank_commSpace_mul`: for a quadratic form `Q` with nondegenerate polar form on a
finite-dimensional space over any field, and `g, h ∈ O(Q)`,
`dim im(gh - 1) ≡ dim im(g - 1) + dim im(h - 1) (mod 2)`. The proof applies
`QuadForm.dicksonInvariant_mul` to `g × 1` and `h × 1` on `V ⊕ V` with the form `Q ⊕ (-Q)`,
relative to the diagonal Lagrangian, whose Dickson invariant at `g × 1` is `dim im(g - 1)`.

**Changes.**
* This copy retains `diagonalSubmodule`, `inf_map_prodMap_diagonal`,
  `dicksonInvariant_diagonal` and `natCast_finrank_commSpace_mul`. The omitted material
  includes `omegaGroup`, `dicksonHom` and the reflection lemmas.
* The Lean module-system keywords (`module`, `public import`, `public section`) are removed; the
  imports are replaced by their vendored copies.
* Mathlib drift: in `inf_map_prodMap_diagonal`, the deprecated `Module.End.one_apply` is replaced
  by `one_apply_eq_self`.
* This header and module docstring are added.
-/

namespace CFSG.RankThree.OrthogonalInvolutions

open Module QuadraticMap CFSG.LieType.BorelTits

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

variable (K V) in
abbrev diagonalSubmodule : Submodule K (V × V) :=
  LinearMap.range (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V)

theorem inf_map_prodMap_diagonal (g : V →ₗ[K] V) :
    diagonalSubmodule K V ⊓ (diagonalSubmodule K V).map (g.prodMap LinearMap.id) =
      (LinearMap.ker (g - 1)).map (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V) := by
  ext p
  simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker,
    LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  constructor
  · rintro ⟨⟨v, rfl⟩, ⟨_, ⟨w, rfl⟩, hw⟩⟩
    have h1 : g w = v := by simpa using congrArg Prod.fst hw
    have h2 : w = v := by simpa using congrArg Prod.snd hw
    subst h2
    exact ⟨w, h1, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, rfl⟩, ⟨(w, w), ⟨w, rfl⟩, ?_⟩⟩
    simp [hw]

theorem dicksonInvariant_diagonal [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    dicksonInvariant (diagonalSubmodule K V) ((g : V →ₗ[K] V).prodMap LinearMap.id) =
      (finrank K (commSpace g) : ZMod 2) := by
  have hinj : Function.Injective (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V) :=
    fun v w h => congrArg Prod.fst h
  have h1 : finrank K (diagonalSubmodule K V) = finrank K V := LinearMap.finrank_range_of_inj hinj
  have h2 : finrank K ↥(diagonalSubmodule K V ⊓
      (diagonalSubmodule K V).map ((g : V →ₗ[K] V).prodMap LinearMap.id)) =
      finrank K (fixSpace g) := by
    rw [inf_map_prodMap_diagonal]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have h3 := finrank_commSpace_add_finrank_fixSpace g
  rw [dicksonInvariant, h1, h2]
  congr 1
  omega

theorem natCast_finrank_commSpace_mul [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {g h : V ≃ₗ[K] V}
    (hg : g ∈ TauCeti.QuadraticMap.orthogonalGroup Q)
    (hh : h ∈ TauCeti.QuadraticMap.orthogonalGroup Q) :
    (finrank K (commSpace (g * h)) : ZMod 2) =
      finrank K (commSpace g) + finrank K (commSpace h) := by
  have hΔ := (toQuadForm Q hQ).isLagrangian_prodNeg_diagonal
  have hG := QuadForm.prodNeg_Q_prodMap (toQuadForm_Q_apply hQ hg)
  have hH := QuadForm.prodNeg_Q_prodMap (toQuadForm_Q_apply hQ hh)
  have key := QuadForm.dicksonInvariant_mul hΔ hG hH
  have e : (LinearMap.id * LinearMap.id : V →ₗ[K] V) = LinearMap.id := LinearMap.id_comp _
  rw [LinearMap.prodMap_mul, e, ← LinearEquiv.coe_toLinearMap_mul] at key
  rw [← dicksonInvariant_diagonal, ← dicksonInvariant_diagonal, ← dicksonInvariant_diagonal]
  exact key

end CFSG.RankThree.OrthogonalInvolutions
