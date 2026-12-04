import GroupIso.Deg2.Cl2.Forms
import GroupIso.Classical.Alg.Defs

/-!
# Natural and dual argument spaces of a classical factor

Supporting mathematics for the setup step of `prop:deg2-classical` (`app:classical-transporter`, with
the conventions of `family:classical-groups-over-finite-fields`). An argument space that is the dual of the natural module
of a factor `G ≤ GL(n, K)` (the action `g ↦ g^{-t}`) is identified with a natural module of the
same classical group:

* for `Sp(J)`, `Ω(Q)` and `SU`, the form identifies the dual with the natural module (or its
  `σ`-twist, an additive isomorphism): `g^{-t} (J v) = J (g v)`, `g^{-t} (B v) = B (g v)` with
  `B = A + Aᵀ` the polar Gram matrix, `g^{-t} (J σ(v)) = J σ(g v)`;
* for `SL`, the automorphism `g ↦ g^{-t}` of `SL(n, K)` is used instead (`thetaOf`).

`Lmap F δ` is the identification (the identity for natural modules) and `thetaOf F δ` the
automorphism; `Lmap_rel` is the intertwining relation and `Lmap_bij` its bijectivity.
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix

variable (F : ClassicalFactor)

/-- The automorphism of the factor group used for a dual argument space: `g ↦ g^{-t}` for a dual
`SL` space, the identity otherwise. -/
noncomputable def thetaOf (δ : Bool) : GL (Fin F.n) F.K →* GL (Fin F.n) F.K :=
  if δ = true ∧ F.type = .SL then dualHomR F.n else MonoidHom.id _

section Lmap

variable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)] [CharP F.K F.field.p]

/-- `σ` applied coordinatewise, as an additive map. -/
noncomputable def sigV : (Fin F.n → F.K) →+ (Fin F.n → F.K) where
  toFun v i := sigmaE F (v i)
  map_zero' := by funext i; simp
  map_add' v w := by funext i; simp

/-- The identification of the dual of the natural module with a natural module (the identity
for natural spaces and for `SL`): `v ↦ J v` (`Sp`), `v ↦ J σ(v)` (`SU`), `v ↦ (A + Aᵀ) v`
(`Ω`). -/
noncomputable def Lmap (δ : Bool) : (Fin F.n → F.K) →+ (Fin F.n → F.K) :=
  if δ then
    match F.type with
    | .SL => AddMonoidHom.id _
    | .Sp => (Matrix.mulVecLin F.formMat).toAddMonoidHom
    | .SU => (Matrix.mulVecLin F.formMat).toAddMonoidHom.comp (sigV F)
    | .Omega => (Matrix.mulVecLin (F.formMat + F.formMatᵀ)).toAddMonoidHom
  else AddMonoidHom.id _

end Lmap

/-! ### The automorphism `θ` -/

section Theta

variable {F}

theorem dualHomR_val (g : GL (Fin F.n) F.K) :
    (dualHomR F.n g).val = ((g⁻¹ : GL (Fin F.n) F.K).val)ᵀ := rfl

theorem dualHomR_dualHomR (g : GL (Fin F.n) F.K) : dualHomR F.n (dualHomR F.n g) = g := by
  ext : 1
  rw [dualHomR_val]
  change (g.val)ᵀᵀ = g.val
  rw [Matrix.transpose_transpose]

theorem det_dualHomR (g : GL (Fin F.n) F.K) :
    Matrix.GeneralLinearGroup.det (dualHomR F.n g) = (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, dualHomR_val, Matrix.det_transpose]
  rw [← Matrix.GeneralLinearGroup.val_det_apply, map_inv]

theorem thetaOf_mem (δ : Bool) {g : GL (Fin F.n) F.K} (hg : g ∈ F.group) :
    thetaOf F δ g ∈ F.group := by
  unfold thetaOf
  split_ifs with h
  · obtain ⟨-, hT⟩ := h
    unfold ClassicalFactor.group at hg ⊢
    rw [hT] at hg ⊢
    change Matrix.GeneralLinearGroup.det g = 1 at hg
    change Matrix.GeneralLinearGroup.det (dualHomR F.n g) = 1
    rw [det_dualHomR, hg, inv_one]
  · exact hg

theorem thetaOf_surj (δ : Bool) {g : GL (Fin F.n) F.K} (hg : g ∈ F.group) :
    ∃ y ∈ F.group, thetaOf F δ y = g := by
  unfold thetaOf
  split_ifs with h
  · refine ⟨dualHomR F.n g, ?_, dualHomR_dualHomR g⟩
    obtain ⟨-, hT⟩ := h
    unfold ClassicalFactor.group at hg ⊢
    rw [hT] at hg ⊢
    change Matrix.GeneralLinearGroup.det g = 1 at hg
    change Matrix.GeneralLinearGroup.det (dualHomR F.n g) = 1
    rw [det_dualHomR, hg, inv_one]
  · exact ⟨g, hg, rfl⟩

end Theta

/-! ### The intertwining relation -/

/-- An isometry of the form with Gram matrix `B` satisfies `g^{-t} B = B g`. -/
theorem invT_mul_of_iso {K : Type*} [CommRing K] {n : ℕ} {g : GL (Fin n) K}
    {B : Matrix (Fin n) (Fin n) K}
    (h : (g.val)ᵀ * B * g.val = B) : ((g⁻¹ : GL (Fin n) K).val)ᵀ * B = B * g.val := by
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]


section Rel

variable {F} [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)] [CharP F.K F.field.p]
  [Fintype F.K]

theorem herm_iso (hF : F.field.Valid) (he : Even F.field.deg) {g : GL (Fin F.n) F.K}
    (hg : g ∈ isometryGroup F.herm) :
    (g.val)ᵀ * F.formMat * (g.val).map (sigmaE F) = F.formMat := by
  have hss := sigmaE_sigmaE hF he
  have hherm : ∀ u v, F.herm u v = u ⬝ᵥ F.formMat *ᵥ fun i => sigmaE F (v i) := fun u v => by
    simp [ClassicalFactor.herm, sigmaE_apply]
  refine eq_of_forall_dot fun u w => ?_
  have := hg u (fun i => sigmaE F (w i))
  rw [hherm, hherm, sigma_mulVec, dot_mulVec_mulVec] at this
  simpa [hss] using this

omit [CharP F.K F.field.p] [Fintype F.K] in
theorem polar_eq (u v : Fin F.n → F.K) :
    F.polar u v = u ⬝ᵥ (F.formMat + F.formMatᵀ) *ᵥ v := by
  simp only [ClassicalFactor.polar, ClassicalFactor.quad, Matrix.mulVec_add, dotProduct_add,
    add_dotProduct, Matrix.add_mulVec]
  have : u ⬝ᵥ F.formMatᵀ *ᵥ v = v ⬝ᵥ F.formMat *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [this]
  ring

omit [CharP F.K F.field.p] [Fintype F.K] in
theorem orth_iso {g : GL (Fin F.n) F.K} (hg : g ∈ F.orth) :
    (g.val)ᵀ * (F.formMat + F.formMatᵀ) * g.val = F.formMat + F.formMatᵀ := by
  refine eq_of_forall_dot fun u v => ?_
  rw [← dot_mulVec_mulVec, ← polar_eq, ← polar_eq]
  have h1 := hg u u
  have h2 := hg v v
  have h3 := hg (u + v) (u + v)
  simp only at h1 h2 h3
  simp only [ClassicalFactor.polar, Matrix.mulVec_add, h1, h2, ← h3]

/-- **The intertwining relation**: `M_δ(g) (L v) = L (θ(g) v)` for `g` in the factor group, where
`M_δ(g)` is `g` (natural) or `g^{-t}` (dual). -/
theorem Lmap_rel (hF : F.Valid) (δ : Bool) {g : GL (Fin F.n) F.K} (hg : g ∈ F.group)
    (v : Fin F.n → F.K) :
    (if δ then ((g⁻¹ : GL (Fin F.n) F.K).val)ᵀ else g.val) *ᵥ Lmap F δ v =
      Lmap F δ ((thetaOf F δ g).val *ᵥ v) := by
  have hform := hF.form
  unfold ClassicalFactor.FormOK at hform
  cases δ with
  | false =>
    simp [Lmap, thetaOf]
  | true =>
    simp only [Lmap, ↓reduceIte]
    unfold ClassicalFactor.group at hg
    cases hT : F.type with
    | SL =>
      simp only [thetaOf, hT, and_self, ↓reduceIte, AddMonoidHom.id_apply]
      rfl
    | Sp =>
      rw [hT] at hg
      have hθ : thetaOf F true g = g := by simp [thetaOf, hT]
      rw [hθ]
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [← spG_formMat] at hg
      have h : (g.val)ᵀ * F.formMat * g.val = F.formMat := by
        have : ((g.val).map (RingHom.id F.K)) = g.val := by ext; rfl
        have hg' : ((g.val).map (RingHom.id F.K))ᵀ * F.formMat * g.val = F.formMat := hg
        rwa [this] at hg'
      rw [invT_mul_of_iso h]
    | SU =>
      rw [hT] at hg hform
      have hθ : thetaOf F true g = g := by simp [thetaOf, hT]
      rw [hθ]
      have h := herm_iso hF.field hform.1 hg.1
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply]
      change _ *ᵥ (F.formMat *ᵥ fun i => sigmaE F (v i)) =
        F.formMat *ᵥ fun i => sigmaE F ((g.val *ᵥ v) i)
      rw [sigma_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      conv_lhs => rw [← h]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
    | Omega =>
      rw [hT] at hg
      have hθ : thetaOf F true g = g := by simp [thetaOf, hT]
      rw [hθ]
      have hle : ⁅F.orth, F.orth⁆ ≤ F.orth := Subgroup.commutator_le.2 fun a ha b hb =>
        F.orth.mul_mem (F.orth.mul_mem (F.orth.mul_mem ha hb) (F.orth.inv_mem ha))
          (F.orth.inv_mem hb)
      have hgo : g ∈ F.orth := hle hg
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [invT_mul_of_iso (orth_iso hgo)]

omit [Fintype F.K] in
/-- The identification `L` is injective. -/
theorem Lmap_inj (hF : F.Valid) (δ : Bool) : Function.Injective (Lmap F δ) := by
  have hform := hF.form
  unfold ClassicalFactor.FormOK at hform
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  cases δ with
  | false => simpa [Lmap] using hv
  | true =>
    simp only [Lmap, ↓reduceIte] at hv
    cases hT : F.type with
    | SL => simpa [hT] using hv
    | Sp =>
      rw [hT] at hform
      simp only [hT, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at hv
      have hu : IsUnit F.formMat := (Matrix.isUnit_iff_isUnit_det _).2 hform.2
      exact (Matrix.mulVec_injective_iff_isUnit.2 hu) (hv.trans (Matrix.mulVec_zero _).symm)
    | SU =>
      rw [hT] at hform
      simp only [hT, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply] at hv
      have hu : IsUnit F.formMat := (Matrix.isUnit_iff_isUnit_det _).2 hform.2.2
      have h0 := (Matrix.mulVec_injective_iff_isUnit.2 hu) (hv.trans (Matrix.mulVec_zero _).symm)
      funext i
      have := congrFun h0 i
      change sigmaE F (v i) = 0 at this
      exact (map_eq_zero_iff _ (sigmaE F).injective).1 this
    | Omega =>
      rw [hT] at hform
      simp only [hT, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at hv
      refine hform v fun u => ?_
      rw [polar_eq]
      have hsym : v ⬝ᵥ (F.formMat + F.formMatᵀ) *ᵥ u = u ⬝ᵥ (F.formMat + F.formMatᵀ) *ᵥ v := by
        rw [← polar_eq, ← polar_eq]
        simp only [ClassicalFactor.polar, add_comm v u]
        ring
      rw [hsym, hv, dotProduct_zero]

theorem Lmap_bij (hF : F.Valid) (δ : Bool) : Function.Bijective (Lmap F δ) :=
  Finite.injective_iff_bijective.1 (Lmap_inj hF δ)

end Rel

end GroupIso.Deg2.Cl2
