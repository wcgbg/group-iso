import GroupIso.Deg2.R4.AuxBound
import GroupIso.Cited.Textbook.KleidmanLiebeck90
import GroupIso.Algo.FqLinAlg.Spec
import Mathlib.FieldTheory.Finite.Basic

/-!
# The classical factors in the stable range are quasisimple

`family:classical-groups-over-finite-fields` (the classical groups of Taylor's book and the stable range), `transport:structural-guarantees-recursive-data` and
`transport:joint-core` (proof of `transport:joint-core`, which uses that the factors of the selected
classical product are quasisimple). The presented classical factors of
`def:explicit-classical-central-product` (`ClassicalFactor`, `Deg2/Classical.lean`) are
classical matrix groups in the sense of `IsClassicalMatrixGroup 64 0` over the presented field
`F_p[X]/(g)` (`isClassical_group`), so they are quasisimple by the cited
`Cited.kleidmanLiebeck90_classical_quasisimple` (`classicalFactor_quasisimple`). This discharges
the hypothesis `hq` of `R4.prepared_joint_core` and `R4.prepared_core_exists`
(`prepared_core_exists_cited`).

The form conventions are matched one by one: `SL` directly; `Sp` with the Gram matrix `J`
(alternating, hence `Jᵀ = -J` with zero diagonal); `SU` with `B = Jᵀ` and the involution
`σ(a) = a^{p^{f/2}}` of `F_{p^f}` (`F.herm u v = uᵀ J σ(v)` against `σ(x)ᵀ B y`); `Ω` with the
matrix `A` of the quadratic form (`A + Aᵀ` is the Gram matrix of the polar form, nondegenerate).
The Witt index bound of `IsClassicalMatrixGroup` is taken as `0`, as in the cited axiom.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2 GroupIso.MatrixGroup Matrix

/-! ### Forms given by matrices -/

section Forms

variable {K : Type*} [CommRing K] {n : ℕ}

theorem single_dot_mulVec_single (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem matrix_eq_of_forms {M N : Matrix (Fin n) (Fin n) K}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rwa [single_dot_mulVec_single, single_dot_mulVec_single] at this

theorem form_transform (g J : Matrix (Fin n) (Fin n) K) (u w : Fin n → K) :
    (g *ᵥ u) ⬝ᵥ J *ᵥ w = u ⬝ᵥ (gᵀ * J) *ᵥ w := by
  have e : g *ᵥ u = u ᵥ* gᵀ := (vecMul_transpose g u).symm
  rw [e, ← dotProduct_mulVec, mulVec_mulVec]

theorem isotropic_zero (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) : HasIsotropic σ B 0 := by
  refine ⟨⊥, Nat.zero_le _, fun x hx y _ => ?_⟩
  rw [Submodule.mem_bot] at hx
  subst hx
  simp

end Forms

/-! ### The four types -/

section Types

variable (F : ClassicalFactor)

theorem isClassical_SL (hty : F.type = .SL) (hn : 64 ≤ F.n) :
    IsClassicalMatrixGroup 64 0 F.group := by
  refine ⟨hn, Or.inl ?_⟩
  ext g
  simp only [ClassicalFactor.group, hty, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
  rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

theorem isClassical_Sp (hty : F.type = .Sp) (hn : 64 ≤ F.n) (hform : F.FormOK) :
    IsClassicalMatrixGroup 64 0 F.group := by
  have hform' : (∀ v, F.bilin v v = 0) ∧ IsUnit F.formMat.det := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  obtain ⟨halt, hdet⟩ := hform'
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
  refine ⟨hn, Or.inr (Or.inl ⟨F.formMat, hdet, hanti, hdiag, isotropic_zero _ _, ?_⟩)⟩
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

end Types

section FieldTypes

variable (F : ClassicalFactor) [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]

theorem polar_eq (u v : Fin F.n → F.K) :
    F.polar u v = v ⬝ᵥ (F.formMat + F.formMatᵀ) *ᵥ u := by
  have e : u ⬝ᵥ F.formMat *ᵥ v = v ⬝ᵥ F.formMatᵀ *ᵥ u := by
    rw [mulVec_transpose, dotProduct_comm v (u ᵥ* F.formMat), ← dotProduct_mulVec]
  simp only [ClassicalFactor.polar, ClassicalFactor.quad, mulVec_add, dotProduct_add,
    add_dotProduct, add_mulVec]
  rw [e]
  ring

theorem isClassical_Omega (hty : F.type = .Omega) (hn : 64 ≤ F.n) (hform : F.FormOK) :
    IsClassicalMatrixGroup 64 0 F.group := by
  have hform' : ∀ u, (∀ v, F.polar u v = 0) → u = 0 := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  have hunit : IsUnit (F.formMat + F.formMatᵀ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    exact hv (hform' v fun w => by rw [polar_eq, hMv, dotProduct_zero])
  have horth : F.orth = orthSub F.formMat := by
    ext g
    show (∀ u (_ : Fin F.n → F.K), F.quad _ = F.quad u) ↔ ∀ x, quadForm _ _ = quadForm _ x
    exact ⟨fun h x => h x 0, fun h u _ => h u⟩
  refine ⟨hn, Or.inr (Or.inr (Or.inr ⟨F.formMat, ?_, ⟨⊥, Nat.zero_le _, fun x hx => ?_⟩, ?_⟩))⟩
  · exact hunit
  · rw [Submodule.mem_bot] at hx; subst hx; simp [quadForm]
  · simp only [ClassicalFactor.group, hty, horth]

variable [Fintype F.K]

theorem isClassical_SU (hfv : F.field.Valid) (hty : F.type = .SU) (hn : 64 ≤ F.n)
    (hform : F.FormOK) : IsClassicalMatrixGroup 64 0 F.group := by
  have hform' : Even F.field.deg ∧ (∀ u v, F.herm v u = F.sigma (F.herm u v)) ∧
      IsUnit F.formMat.det := by
    unfold ClassicalFactor.FormOK at hform; rw [hty] at hform; exact hform
  obtain ⟨heven, hherm, hdet⟩ := hform'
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
  -- the involution `σ(a) = a^{q₀}`
  let σ : F.K →+* F.K := iterateFrobenius F.K p (f / 2)
  have hσ : ∀ a, σ a = F.sigma a := fun a => rfl
  have hσσ : ∀ a, σ (σ a) = a := by
    intro a
    show (a ^ q0) ^ q0 = a
    rw [← pow_mul, hq2, FiniteField.pow_card]
  let σe : F.K ≃+* F.K := RingEquiv.ofBijective σ
    ⟨Function.LeftInverse.injective hσσ, Function.RightInverse.surjective hσσ⟩
  have hσe : ∀ a, σe a = F.sigma a := fun a => rfl
  -- `σ ≠ 1`: otherwise every element is a root of `X^{q₀} - X`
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
  -- the matrix of the form, on unit vectors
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
  refine ⟨hn, Or.inr (Or.inr (Or.inl ⟨σe, hne, hinv, F.formMatᵀ, by rwa [det_transpose], ?_,
    isotropic_zero _ _, ?_⟩))⟩
  · ext i j
    simp only [transpose_apply, map_apply]
    exact (hJσ i j).symm
  · ext g
    simp only [ClassicalFactor.group, hty, SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker,
      Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    -- the isometry condition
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

end FieldTypes

/-! ### Quasisimplicity -/

/-- **A valid stable classical factor is a classical matrix group** (`IsClassicalMatrixGroup 64 0`,
`family:classical-groups-over-finite-fields`) over its presented field. -/
theorem isClassical_group (F : ClassicalFactor) [Fact F.field.p.Prime]
    [Fact (Irreducible F.field.toPoly)] [Fintype F.K] (hF : F.Valid) (hst : F.Stable) :
    IsClassicalMatrixGroup 64 0 F.group := by
  have hn : 64 ≤ F.n := hst.1
  cases hty : F.type with
  | SL => exact isClassical_SL F hty hn
  | Sp => exact isClassical_Sp F hty hn hF.form
  | SU => exact isClassical_SU F hF.field hty hn hF.form
  | Omega => exact isClassical_Omega F hty hn hF.form

/-- **The classical factors in the stable range are quasisimple** (`transport:structural-guarantees-recursive-data`, `transport:joint-core`; [KL90, Prop 2.9.2], `Cited.kleidmanLiebeck90_classical_quasisimple`). This is the
hypothesis `hq` of `R4.prepared_joint_core` and `R4.prepared_core_exists`. -/
theorem classicalFactor_quasisimple (F : ClassicalFactor) (hF : F.Valid) (hst : F.Stable) :
    IsQuasisimple F.group := by
  have : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  have : Module.Finite (ZMod F.field.p) F.K := Module.Finite.of_basis (FqLA.powBasis hF.field)
  have : Finite F.K := Module.finite_of_finite (ZMod F.field.p)
  let _ : Fintype F.K := Fintype.ofFinite F.K
  exact Cited.kleidmanLiebeck90_classical_quasisimple F.K F.n F.group (isClassical_group F hF hst)

/-! ### The classical core of a prepared call, unconditionally -/

section Core

open GroupIso.Deg2.Alg GroupIso.Deg2.R4

variable {R : RootPar} {f : CallSt}

/-- **`transport:joint-core` for a prepared call** (`transport:joint-core`, proof of `transport:joint-core`):
`R4.prepared_joint_core` with its hypothesis `hq` discharged by `classicalFactor_quasisimple`. -/
theorem prepared_joint_core_cited {cst : ℕ} (hf : Pre f R) (hp : Prepared f R cst)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ S : Subgroup f.1.H, (∀ h ∈ S, auxImage f R ρ h = 1) ∧
      (∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
        cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = S.map (actImage f R ρ) ∧
        NatAct R f cp π) ∧
      S.index ≤ R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range :=
  prepared_joint_core classicalFactor_quasisimple hf hp ρ hρ

/-- **A classical core of bounded index exists** (the existence half of `R4.joint_gens`,
`transport:joint-core`, `rewrite:step-local`): `R4.prepared_core_exists` with its hypothesis `hq` discharged by
`classicalFactor_quasisimple`. -/
theorem prepared_core_exists_cited {cst b0 : ℕ} (hf : Pre f R) (hp : Prepared f R cst)
    (hb : bnum f ≤ b0)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ S : Subgroup f.1.H, (∀ h ∈ S, auxImage f R ρ h = 1) ∧
      (∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
        cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = S.map (actImage f R ρ) ∧
        NatAct R f cp π) ∧
      S.index ≤ b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) :=
  prepared_core_exists classicalFactor_quasisimple hf hp hb ρ hρ

end Core

end GroupIso.Deg2.R4b
