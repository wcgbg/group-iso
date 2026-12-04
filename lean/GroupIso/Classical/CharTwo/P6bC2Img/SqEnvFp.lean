import GroupIso.Classical.CharTwo.Density

/-!
# The prime-field enveloping algebra of a tensor square, from the Kronecker coordinates

Helper for `orthogonal_envFp` (`family:orthogonal-image`): the conclusion of
`family_augmentation_descent` for the Kronecker square `sqHom G` (coordinates `matVecEquiv`)
transports back to `T = Mat(n, K)` with `g · X = g X gᵀ`, for any `G ≤ GL_n(K)` and any vector
`ω`. This generalizes `sp_square_envFp_transport` (where the defining-field enveloping algebra is
replaced by the commutant computed in `family:sp-square`).
-/

namespace GroupIso.Classical.P6bC2Img

open GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ}

/-- **Transport of `family:augmentation-descent` from `sqHom G` to `sqRep G`.** If
`Span_{F_p} (g ⊗ g) = F_p I + (A_K ∩ ann(matVecEquiv ω))` in the Kronecker coordinates, then
`Span_{F_p} (X ↦ g X gᵀ) = F_p I + (A_K ∩ ann ω)` on `T`, `A_K` the defining-field enveloping
algebra: conjugation by `matVecEquiv` carries the two representations, both enveloping algebras,
the identity and the annihilator of the fixed vector. -/
theorem envFp_sqRep_transport (G : Subgroup (GL (Fin n) K)) (ω : Matrix (Fin n) (Fin n) K)
    (hdesc : envFp (matRep (sqHom G)) = AddSubgroup.zmultiples 1 ⊔
      (envAlg (matRep (sqHom G)) ⊓
        LinearMap.ker (LinearMap.applyₗ (R := K) (matVecEquiv ω))).toAddSubgroup) :
    envFp (sqRep G) = AddSubgroup.zmultiples 1 ⊔
      (envAlg (sqRep G) ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) ω)).toAddSubgroup := by
  set e := (matVecEquiv (K := K) (n := n)).symm with he_def
  have he : ∀ (g : G) x, e (matRep (sqHom G) g x) = sqRep G g (e x) := by
    intro g x
    have := sqHom_equivariant G g (e x)
    rw [he_def, LinearEquiv.apply_symm_apply] at this
    rw [he_def, ← this, LinearEquiv.symm_apply_apply]
  rw [envFp_conj _ _ e he, hdesc, AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  have h1 : (e.conj : Module.End K (Fin (n * n) → K) →ₗ[K]
      Module.End K (Matrix (Fin n) (Fin n) K)).toAddMonoidHom 1 = 1 := by
    ext X : 1; simp [LinearEquiv.conj_apply_apply]
  rw [h1]
  congr 1
  ext b
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_inf,
    LinearMap.mem_ker, LinearMap.applyₗ_apply_apply, LinearMap.toAddMonoidHom_coe]
  have hω : e.symm ω = matVecEquiv ω := by rw [he_def, LinearEquiv.symm_symm]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [envAlg_conj _ _ e he]
      exact Submodule.mem_map_of_mem ha1
    · show e (a (e.symm ω)) = 0
      rw [hω, ha2, map_zero]
  · rintro ⟨hb1, hb2⟩
    rw [envAlg_conj _ _ e he] at hb1
    obtain ⟨a, ha, rfl⟩ := hb1
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    have : e (a (e.symm ω)) = 0 := hb2
    rw [hω] at this
    exact (LinearEquiv.map_eq_zero_iff e).1 this

end GroupIso.Classical.P6bC2Img
