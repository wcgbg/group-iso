import GroupIso.Deg2.R4b.Quasisimple

/-!
# The classical factors in the stable range, with their Witt index

`family:classical-groups-over-finite-fields` (the classical groups and the stable range: natural dimension at least `64`
and Witt index at least `32`). A valid classical factor in the stable range
(`ClassicalFactor.Stable`) is a classical matrix group in the sense of
`IsClassicalMatrixGroup 64 32` over its presented field (`isClassical_stable`). This is
`R4b.isClassical_group` (Witt index `0`) with the totally isotropic, resp. totally singular,
subspace of dimension `32` of the stable range. It is the hypothesis of
`GroupIso.Deg2.R2b.selected_index` (`lem:multiplicity-bound`). Not a numbered environment; all
proved.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.MatrixGroup Matrix

variable (F : ClassicalFactor)

theorem isClassical_SL_stable (hty : F.type = .SL) (hn : 64 ≤ F.n) :
    IsClassicalMatrixGroup 64 32 F.group := by
  refine ⟨hn, Or.inl ?_⟩
  ext g
  simp only [ClassicalFactor.group, hty, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
  rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

theorem isClassical_Sp_stable (hty : F.type = .Sp) (hst : F.Stable) (hform : F.FormOK) :
    IsClassicalMatrixGroup 64 32 F.group := by
  have hform' : (∀ v, F.bilin v v = 0) ∧ IsUnit F.formMat.det := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  obtain ⟨halt, hdet⟩ := hform'
  obtain ⟨hn, hW⟩ := hst
  rw [hty] at hW
  obtain ⟨W, hW32, hWiso⟩ := hW
  have hdiag : ∀ i, F.formMat i i = 0 := fun i => by
    have := halt (Pi.single i 1)
    rwa [ClassicalFactor.bilin, single_dot_mulVec_single] at this
  have hanti : F.formMatᵀ = -F.formMat := by
    ext i j
    have := halt (Pi.single i 1 + Pi.single j 1)
    simp only [ClassicalFactor.bilin, mulVec_add, dotProduct_add, add_dotProduct,
      single_dot_mulVec_single, hdiag, zero_add, add_zero] at this
    show F.formMat j i = -F.formMat i j
    exact eq_neg_of_add_eq_zero_left this
  refine ⟨hn, Or.inr (Or.inl ⟨F.formMat, hdet, hanti, hdiag,
    ⟨W, hW32, fun x hx y hy => hWiso x hx y hy⟩, ?_⟩)⟩
  ext g
  simp only [ClassicalFactor.group, hty, SetLike.mem_coe, Set.mem_ofPred_eq]
  show (∀ u v, F.bilin _ _ = F.bilin u v) ↔ _
  constructor
  · intro h
    refine matrix_eq_of_forms fun u v => ?_
    have := h u v
    rwa [ClassicalFactor.bilin, ClassicalFactor.bilin, form_transform, mulVec_mulVec] at this
  · intro h u v
    rw [ClassicalFactor.bilin, ClassicalFactor.bilin, form_transform, mulVec_mulVec, h]

section FieldTypes

variable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]

theorem isClassical_Omega_stable (hty : F.type = .Omega) (hst : F.Stable) (hform : F.FormOK) :
    IsClassicalMatrixGroup 64 32 F.group := by
  have hform' : ∀ u, (∀ v, F.polar u v = 0) → u = 0 := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  obtain ⟨hn, hW⟩ := hst
  rw [hty] at hW
  obtain ⟨W, hW32, hWsing⟩ := hW
  have hunit : IsUnit (F.formMat + F.formMatᵀ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    exact hv (hform' v fun w => by rw [polar_eq, hMv, dotProduct_zero])
  have horth : F.orth = orthSub F.formMat := by
    ext g
    show (∀ u (_ : Fin F.n → F.K), F.quad _ = F.quad u) ↔ ∀ x, quadForm _ _ = quadForm _ x
    exact ⟨fun h x => h x 0, fun h u _ => h u⟩
  refine ⟨hn, Or.inr (Or.inr (Or.inr ⟨F.formMat, hunit, ⟨W, hW32, fun x hx => hWsing x hx⟩,
    ?_⟩))⟩
  simp only [ClassicalFactor.group, hty, horth]

variable [Fintype F.K]

theorem isClassical_SU_stable (hfv : F.field.Valid) (hty : F.type = .SU) (hst : F.Stable)
    (hform : F.FormOK) : IsClassicalMatrixGroup 64 32 F.group := by
  have hform' : Even F.field.deg ∧ (∀ u v, F.herm v u = F.sigma (F.herm u v)) ∧
      IsUnit F.formMat.det := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  obtain ⟨heven, hherm, hdet⟩ := hform'
  obtain ⟨hn, hW⟩ := hst
  rw [hty] at hW
  obtain ⟨W, hW32, hWiso⟩ := hW
  set p := F.field.p with hpdef
  set f := F.field.deg with hfdef
  have hp : p.Prime := Fact.out
  have : CharP F.K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) F.K).injective p
  have hcard : Fintype.card F.K = p ^ f := by
    rw [Module.card_fintype (FqLA.powBasis hfv), ZMod.card, Fintype.card_fin]
  set q0 := p ^ (f / 2) with hq0
  have hq2 : q0 * q0 = Fintype.card F.K := by
    rw [hcard, hq0, ← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := heven
    omega
  let σ : F.K →+* F.K := iterateFrobenius F.K p (f / 2)
  have hσ : ∀ a, σ a = F.sigma a := fun a => rfl
  have hσσ : ∀ a, σ (σ a) = a := by
    intro a
    show (a ^ q0) ^ q0 = a
    rw [← pow_mul, hq2, FiniteField.pow_card]
  let σe : F.K ≃+* F.K := RingEquiv.ofBijective σ
    ⟨Function.LeftInverse.injective hσσ, Function.RightInverse.surjective hσσ⟩
  have hf1 : 1 ≤ f := hfv.deg_pos
  have hq0gt : 1 < q0 := by
    rw [hq0]
    refine Nat.one_lt_pow ?_ hp.one_lt
    obtain ⟨k, hk⟩ := heven
    omega
  have hne : σe ≠ RingEquiv.refl F.K := by
    intro h
    have hfix : ∀ a : F.K, a ^ q0 = a := fun a => by
      have := RingEquiv.ext_iff.1 h a
      exact this
    classical
    have hP : (Polynomial.X ^ q0 - Polynomial.X : Polynomial F.K) ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_X_pow_sub_X (R := F.K) hq0gt
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hsub : (Finset.univ : Finset F.K).val ⊆
        (Polynomial.X ^ q0 - Polynomial.X : Polynomial F.K).roots := by
      intro a _
      rw [Polynomial.mem_roots hP, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, hfix, sub_self]
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Polynomial.natDegree_X_pow_sub_X hq0gt, Finset.card_univ, ← hq2] at hle
    nlinarith
  have hinv : σe.trans σe = RingEquiv.refl F.K := RingEquiv.ext hσσ
  have hsingle : ∀ j : Fin F.n, (fun k => F.sigma ((Pi.single j (1 : F.K) : Fin F.n → F.K) k)) =
      Pi.single j 1 := by
    intro j
    funext k
    rw [← hσ]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hentry : ∀ i j, F.herm (Pi.single i 1) (Pi.single j 1) = F.formMat i j := by
    intro i j
    rw [ClassicalFactor.herm, hsingle, single_dot_mulVec_single]
  have hJσ : ∀ i j, F.formMat j i = σ (F.formMat i j) := by
    intro i j
    have := hherm (Pi.single i 1) (Pi.single j 1)
    rwa [hentry, hentry, ← hσ] at this
  -- the group
  have hgrp : (F.group : Set (GL (Fin F.n) F.K)) = {g : GL (Fin F.n) F.K |
      (g : Matrix (Fin F.n) (Fin F.n) F.K).det = 1 ∧
      ((g : Matrix (Fin F.n) (Fin F.n) F.K).map σe)ᵀ * F.formMatᵀ *
        (g : Matrix (Fin F.n) (Fin F.n) F.K) = F.formMatᵀ} := by
    ext g
    simp only [ClassicalFactor.group, hty, SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker,
      Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    have key : (∀ u v, F.herm ((g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ u)
        ((g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ v) = F.herm u v) ↔
        (g : Matrix (Fin F.n) (Fin F.n) F.K)ᵀ * F.formMat *
          (g : Matrix (Fin F.n) (Fin F.n) F.K).map σ = F.formMat := by
      have hh : ∀ u v, F.herm ((g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ u)
          ((g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ v) =
          u ⬝ᵥ ((g : Matrix (Fin F.n) (Fin F.n) F.K)ᵀ * F.formMat *
            (g : Matrix (Fin F.n) (Fin F.n) F.K).map σ) *ᵥ (fun k => σ (v k)) := by
        intro u v
        have e : (fun k => F.sigma (((g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ v) k)) =
            (g : Matrix (Fin F.n) (Fin F.n) F.K).map σ *ᵥ (fun k => σ (v k)) := by
          funext k
          rw [← hσ, RingHom.map_mulVec]
          rfl
        rw [ClassicalFactor.herm, e, form_transform, mulVec_mulVec]
      constructor
      · intro h
        refine matrix_eq_of_forms fun u w => ?_
        have := h u (fun k => σ (w k))
        rw [hh] at this
        have e2 : (fun k => σ (σ (w k))) = w := funext fun k => hσσ _
        rw [e2] at this
        rw [this, ClassicalFactor.herm]
        congr 2
      · intro h u v
        rw [hh, h, ClassicalFactor.herm]
        rfl
    have key2 : ((g : Matrix (Fin F.n) (Fin F.n) F.K).map σe)ᵀ * F.formMatᵀ *
        (g : Matrix (Fin F.n) (Fin F.n) F.K) = F.formMatᵀ ↔
        (g : Matrix (Fin F.n) (Fin F.n) F.K)ᵀ * F.formMat *
          (g : Matrix (Fin F.n) (Fin F.n) F.K).map σ = F.formMat := by
      have hm : (g : Matrix (Fin F.n) (Fin F.n) F.K).map σe =
          (g : Matrix (Fin F.n) (Fin F.n) F.K).map σ := rfl
      rw [hm]
      constructor
      · intro h
        have := congrArg Matrix.transpose h
        simpa [transpose_mul, Matrix.mul_assoc] using this
      · intro h
        have := congrArg Matrix.transpose h
        simpa [transpose_mul, Matrix.mul_assoc] using this
    show (∀ u v, F.herm _ _ = F.herm u v) ∧ _ ↔ _
    rw [key, key2, and_comm]
  refine ⟨hn, Or.inr (Or.inr (Or.inl ⟨σe, hne, hinv, F.formMatᵀ, by rwa [det_transpose], ?_,
    ⟨W, hW32, fun x hx y hy => ?_⟩, hgrp⟩))⟩
  · ext i j
    simp only [transpose_apply, map_apply]
    exact (hJσ i j).symm
  · -- `σ(x)ᵀ Jᵀ y = yᵀ J σ(x) = herm y x = 0`
    have e : (fun i => (σe : F.K →+* F.K) (x i)) ⬝ᵥ F.formMatᵀ *ᵥ y =
        y ⬝ᵥ F.formMat *ᵥ (fun i => F.sigma (x i)) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
      rfl
    rw [e]
    exact hWiso y hy x hx

end FieldTypes

/-- **A valid stable classical factor is a classical matrix group in the stable range**
(`IsClassicalMatrixGroup 64 32`, `family:classical-groups-over-finite-fields`) over its presented field. -/
theorem isClassical_stable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]
    [Fintype F.K] (hF : F.Valid) (hst : F.Stable) : IsClassicalMatrixGroup 64 32 F.group := by
  cases hty : F.type with
  | SL => exact isClassical_SL_stable F hty hst.1
  | Sp => exact isClassical_Sp_stable F hty hst hF.form
  | SU => exact isClassical_SU_stable F hF.field hty hst hF.form
  | Omega => exact isClassical_Omega_stable F hty hst hF.form

end GroupIso.Deg2.W3R4
