import GroupIso.Classical.P6bOddImg.RootElt

/-!
# The centralizer of a stable derived classical group (helper for `family:odd-image`)

`family:odd-image` ("its fixed space is `K_i I`"): a matrix commuting with every element of a
valid stable derived classical group is scalar (`derived_centralizer`). This is
`MatrixGroup.LCCent.sl_scalar`, `sp_scalar`, `su_scalar` and `omega_scalar` (proved in wave 2 for
`thm:large-component`), with the translation of `ClForm.derived` into their coordinates (as in
`Classical/OddWhole/ExtBase.lean`, `P6Ext.isClassical_of_clForm`, which cannot be imported here).

All proved.
-/

namespace GroupIso.Classical.P6bOddImg

open GroupIso GroupIso.Classical Matrix GroupIso.MatrixGroup

variable {K : Type*} [Field K] {n : ℕ}

/-- **The centralizer of a stable derived classical group is the scalars** (the natural module is
absolutely irreducible). -/
theorem derived_centralizer (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    {C : Matrix (Fin n) (Fin n) K}
    (hC : ∀ g ∈ F.derived, (g : Matrix (Fin n) (Fin n) K) * C = C * g) :
    ∃ c : K, C = c • (1 : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨hn, hW⟩ := hS
  cases F with
  | linear =>
    refine LCCent.sl_scalar (T := slG K n) ?_ hC
    ext g
    simp only [slG, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  | symplectic J =>
    obtain ⟨hskew, hdiag, hdet⟩ := hV
    refine LCCent.sp_scalar (by omega) hdet hskew hdiag (T := spG J) ?_ hC
    ext g
    have e : (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g := by ext; rfl
    change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J ↔ _
    rw [e]
    rfl
  | unitary σ H =>
    obtain ⟨hσ1, hσ2, hH, hdet⟩ := hV
    obtain ⟨U, hU, hUH⟩ := hW
    refine LCCent.su_scalar hσ1 (RingEquiv.ext hσ2) hdet hH (U := U) (by omega)
      (fun x hx y hy => hUH x hx y hy) (T := suG σ H) ?_ hC
    ext g
    simp only [suG, uG, slG, SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker,
      Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, and_comm]
    rfl
  | orthogonal Q =>
    obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
    set M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix₂' K B with hM
    have hBM : ∀ x y, x ⬝ᵥ M *ᵥ y = B x y := fun x y => by
      rw [← Matrix.toLinearMap₂'_apply', hM, Matrix.toLinearMap₂'_toMatrix']
    have hQ : ∀ x, quadForm M x = Q x := fun x => by
      rw [quadForm, hBM, ← hB]
      rfl
    have hMG : M + Mᵀ = pm Q := by
      refine LCCent.mat_eq_of_dot fun x y => ?_
      rw [dot_pm, QuadraticMap.polar, ← hQ, ← hQ, ← hQ]
      simp only [quadForm, add_mulVec, dotProduct_add, mulVec_add, add_dotProduct]
      rw [show x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x from dot_transpose M y x]
      ring
    have hunit : IsUnit (M + Mᵀ).det := by rw [hMG]; exact isUnit_pm_det Q hV
    obtain ⟨U, hU, hUQ⟩ := hW
    have horth : oG Q = orthSub M := by
      ext g
      change (∀ v, Q _ = Q v) ↔ ∀ x, quadForm M _ = quadForm M x
      simp only [hQ]
    refine LCCent.omega_scalar hunit (U := U) (by omega) (fun x hx => by rw [hQ]; exact hUQ x hx)
      (T := omegaG Q) ?_ hC
    rw [omegaG, horth]

end GroupIso.Classical.P6bOddImg
