import GroupIso.MatrixGroup.W5MG.FormMain
import GroupIso.MatrixGroup.LC.CoordsMath
import GroupIso.Classical.OddWhole.ExtBase

/-!
# The classical type of a factor: typed classical matrix groups

A helper for `W14Cogen.factorEnvCover_alg` (`matrix:local-structural-input-its-construction`, `family:binary-target-models`), namespace
`GroupIso.W16Cogen`. The characteristic-two target models depend on the classical type of the
factor (the table of `family:binary-target-models`: `T, T/A` for special linear and unitary groups,
`T/Kω, T/A, I_0` for symplectic groups, `T/Kω` for orthogonal groups), so the type is computed
first, by the type test of `LC.classical_form` (`W5MG.formCore`, `matrix:local-structural-input-its-construction`) on the
natural matrices of the factor. This file proves that the test returns the type of a classical
group given in natural coordinates, whatever coordinates are used.

* `ClTyped τ T`: `T ≤ GL(a, K)` is the classical group of type `τ` of a nondegenerate form (the
  disjunct `τ` of `MatrixGroup.IsClassicalMatrixGroup`, without the Witt index).
* `clKind`: the type of a classical form (`ClForm`).
* `clTyped_derived`: a valid derived classical group has its type.
* `clTyped_map`: the type is preserved by a field isomorphism applied to the entries and by
  conjugation (the proof of `W3Coords.transport_classical`, keeping track of the disjunct).
* `formCore_type`: for natural matrices generating a group of type `τ` in dimension at least `64`,
  `W5MG.formCore` returns `τ` (the case analysis of `W5MG.formCore_spec`; the Witt indices it needs
  are recovered as in `W3Coords.classical_witt`).
-/

namespace GroupIso.W16Cogen

open Matrix Module GroupIso.MatrixGroup GroupIso.Deg2 GroupIso.Classical

/-! ### Typed classical groups -/

section Typed

variable {K : Type*} [Field K] {a : ℕ}

/-- **The classical group of type `τ`** in natural coordinates (the disjunct `τ` of
`IsClassicalMatrixGroup`, without the Witt index): `SL_a(K)`; the isometry group of a
nondegenerate alternating form; `SU` of a nondegenerate Hermitian form for an involution `σ`;
`Ω` of a quadratic form with nondegenerate polar form. -/
def ClTyped : ClassicalType → Subgroup (GL (Fin a) K) → Prop
  | .SL, T => (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1}
  | .Sp, T => ∃ B : Matrix (Fin a) (Fin a) K, IsUnit B.det ∧ Bᵀ = -B ∧ (∀ i, B i i = 0) ∧
      (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B}
  | .SU, T => ∃ σ : K ≃+* K, σ ≠ RingEquiv.refl K ∧ σ.trans σ = RingEquiv.refl K ∧
      ∃ B : Matrix (Fin a) (Fin a) K, IsUnit B.det ∧ (B.map σ)ᵀ = B ∧
      (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B}
  | .Omega, T => ∃ Q : Matrix (Fin a) (Fin a) K, IsUnit (Q + Qᵀ).det ∧
      T = ⁅orthSub Q, orthSub Q⁆

/-- **The type of a classical form.** -/
def clKind {n : ℕ} : ClForm K n → ClassicalType
  | .linear => .SL
  | .symplectic _ => .Sp
  | .unitary _ _ => .SU
  | .orthogonal _ => .Omega

end Typed

/-! ### Derived classical groups -/

/-- **A valid derived classical group has its type** (the proof of
`P6Ext.isClassical_of_clForm`, without the Witt index). -/
theorem clTyped_derived {K : Type} [Field K] {n : ℕ} (F : ClForm K n) (hV : F.Valid) :
    ClTyped (clKind F) F.derived := by
  cases F with
  | linear =>
    show ((slG K n : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K)) = _
    ext g
    simp only [slG, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  | symplectic J =>
    obtain ⟨hskew, hdiag, hdet⟩ := hV
    refine ⟨J, hdet, hskew, hdiag, ?_⟩
    ext g
    have e : (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g := by ext; rfl
    change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J ↔ _
    rw [e]
    rfl
  | unitary σ H =>
    obtain ⟨hσ1, hσ2, hH, hdet⟩ := hV
    refine ⟨σ, hσ1, RingEquiv.ext hσ2, H, hdet, hH, ?_⟩
    ext g
    simp only [ClForm.derived, suG, uG, slG, SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker,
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
    have hpol : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (M + Mᵀ) *ᵥ y := fun x y => by
      rw [QuadraticMap.polar, ← hQ, ← hQ, ← hQ]
      simp only [quadForm, add_mulVec, dotProduct_add, mulVec_add, add_dotProduct]
      have : x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
        rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
      rw [this]
      ring
    have hunit : IsUnit (M + Mᵀ).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
      refine hv (hV.2 v fun w => ?_)
      change QuadraticMap.polar Q w v = 0
      rw [hpol, hMv, dotProduct_zero]
    refine ⟨M, hunit, ?_⟩
    have horth : oG Q = orthSub M := by
      ext g
      change (∀ v, Q _ = Q v) ↔ ∀ x, quadForm M _ = quadForm M x
      simp only [hQ]
    simp only [ClForm.derived, omegaG, horth]

/-! ### Transport -/

section Transport

open GroupIso.MatrixGroup.W3Coords

variable {K K' : Type*} [Field K] [Field K'] {a : ℕ} (σ : K' ≃+* K) (N : GL (Fin a) K)

/-- **The type is preserved by transport** along `g ↦ N σ(g) N⁻¹` (the proof of
`W3Coords.transport_classical`, keeping track of the disjunct). -/
theorem clTyped_map {τ : ClassicalType} {T' : Subgroup (GL (Fin a) K')} (hT : ClTyped τ T') :
    ClTyped τ (T'.map ((MulAut.conj N).toMonoidHom.comp
      (Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom))) := by
  cases τ with
  | SL =>
    have h : (T' : Set (GL (Fin a) K')) =
        {g : GL (Fin a) K' | (g : Matrix (Fin a) (Fin a) K').det = 1} := hT
    show _ = _
    refine Set.ext fun g => ?_
    rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h]
    exact det_transE_symm g
  | Sp =>
    obtain ⟨B, hBu, hskew, hdiag, h⟩ := hT
    have hskewC : (B.map σ)ᵀ = -(B.map σ) := by rw [← transpose_map, hskew]; ext; simp
    have hdiagC : ∀ i, (B.map σ) i i = 0 := fun i => by simp [hdiag i]
    refine ⟨(((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * B.map σ *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K),
      isUnit_congr_det_id (B.map σ) (map_det_isUnit B hBu), ?_, fun i => ?_,
      Set.ext fun g => ?_⟩
    · rw [transpose_mul, transpose_mul, transpose_transpose, hskewC]
      simp [Matrix.mul_assoc]
    · rw [diag_eq_dot ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * B.map σ *
        ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) i, dot_congr]
      exact LCCent.dot_self_alt hskewC hdiagC _
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, transE_symm_val]
      have h1 := congr_transport (σ := σ) id id (fun _ => rfl) B
        (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
          (N : Matrix (Fin a) (Fin a) K))
      simp only [Matrix.map_id] at h1
      have h2 := congr_ident (N := N) (RingHom.id K) g (B.map σ)
      have h3 := congr_cancel (N := N) (RingHom.id K) (P := (((N⁻¹ : GL (Fin a) K) :
        Matrix (Fin a) (Fin a) K) * (g : Matrix (Fin a) (Fin a) K) *
          (N : Matrix (Fin a) (Fin a) K))ᵀ *
          B.map σ * (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
            (g : Matrix (Fin a) (Fin a) K) * (N : Matrix (Fin a) (Fin a) K))) (R := B.map σ)
      simp only [map_ringHom_id] at h2 h3
      rw [h1, ← h3, ← h2]
  | SU =>
    obtain ⟨τ, hτ1, hτ2, B, hBu, hBh, h⟩ := hT
    set τ₁ : K ≃+* K := (σ.symm.trans τ).trans σ with hτ₁
    have hτ₁a : ∀ c, σ (τ c) = τ₁ (σ c) := fun c => by simp [hτ₁]
    have hinv : ∀ c, τ₁ (τ₁ c) = c := fun c => by
      have := congrArg (fun e : K' ≃+* K' => e (σ.symm c)) hτ2
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      simp [hτ₁, this]
    refine ⟨τ₁, ?_, ?_, (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map
      τ₁)ᵀ * B.map σ * ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K),
      isUnit_congr_det (B.map σ) (map_det_isUnit B hBu) τ₁, ?_, Set.ext fun g => ?_⟩
    · intro h1
      apply hτ1
      ext c
      have := congrArg (fun e : K ≃+* K => e (σ c)) h1
      simpa [hτ₁] using this
    · ext c
      simp [hinv]
    · set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
      have hB' : ((B.map σ).map τ₁)ᵀ = B.map σ := by
        ext i j
        simp only [transpose_apply, Matrix.map_apply]
        rw [← hτ₁a]
        congr 1
        have := congrFun (congrFun hBh i) j
        simpa using this
      have hMi : (Mi.map τ₁).map τ₁ = Mi := by ext i j; simp [hinv]
      calc (((Mi.map τ₁)ᵀ * B.map σ * Mi).map τ₁)ᵀ
          = (((Mi.map τ₁).map τ₁)ᵀ * (B.map σ).map τ₁ * Mi.map τ₁)ᵀ := by
            rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
        _ = (Mi.map τ₁)ᵀ * ((B.map σ).map τ₁)ᵀ * Mi := by
            rw [hMi, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = (Mi.map τ₁)ᵀ * B.map σ * Mi := by rw [hB']
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, det_transE_symm, transE_symm_val]
      refine and_congr Iff.rfl ?_
      rw [congr_transport (σ := σ) τ τ₁ hτ₁a B, ← congr_cancel (N := N) τ₁,
        ← congr_ident (N := N) τ₁ g]
  | Omega =>
    obtain ⟨Q, hQu, h⟩ := hT
    refine ⟨(((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
      ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K), ?_, ?_⟩
    · have heq : (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
          ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) +
          ((((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * Q.map σ *
            ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ =
          (((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ * (Q + Qᵀ).map σ *
            ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) := by
        rw [Matrix.map_add σ (map_add σ), transpose_map, Matrix.mul_add, Matrix.add_mul,
          transpose_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [heq]
      exact isUnit_congr_det_id _ (map_det_isUnit _ hQu)
    · rw [h, Subgroup.map_commutator, orthSub_map]

end Transport

/-! ### The type test of `formCore` -/

section FormCore

open GroupIso.W5MG GroupIso.MatrixGroup.Alg
open GroupIso.MatrixGroup.LCLink (vecToMat)

variable {F : FieldPres} {a : ℕ} (hF : F.Valid) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]
  {nat : List FMat} (hunit : ∀ M ∈ nat, IsUnit (decMat F.dec a a M).det)
include hF hunit

/-- **The type test of `formCore`** (`matrix:local-structural-input-its-construction`): if the listed invertible natural
matrices generate a classical group of type `τ` in dimension at least `64`, `formCore` returns
`τ`. The branches as in `W5MG.formCore_spec`: `SL` preserves no bilinear or sesquilinear form;
`Sp` preserves a nonzero bilinear form and no quadratic form with nondegenerate polar form; `SU`
preserves no nonzero bilinear form and a nonzero sesquilinear form for `x ↦ x^{p^{f/2}}`; for `Ω`
the first invariant upper triangular quadratic form is a nonzero multiple of the given one. The
totally isotropic subspaces these arguments use exist by the Witt index bounds of
`W3Coords.classical_witt`. -/
theorem formCore_type (ha : 64 ≤ a) {τ : ClassicalType} (hT : ClTyped τ (W5MG.genGroup F a nat)) :
    (formCore F a nat).1 = ClassicalType.equivBool τ := by
  have : CharP F.K F.p := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p
  have := R2.finite_K hF
  have : Fintype F.K := Fintype.ofFinite _
  have hne0 : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  cases τ with
  | SL =>
    have hS : ((W5MG.genGroup F a nat : Subgroup (GL (Fin a) F.K)) : Set (GL (Fin a) F.K)) =
        {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K).det = 1} := hT
    have hbil : ∀ X, W5MG.genGroup F a nat ≤ W5MG.formStab (RingHom.id F.K) X → X = 0 :=
      fun X hX => sl_form_zero _ (by omega) hS hX
    have hh : hKer F a nat = [] := hnil_of hF fun J hJ => by
      have := sl_form_zero _ (by omega) hS ((sesq_iff_stab hunit J).1 hJ)
      rw [← transpose_transpose J, this, transpose_zero]
    rw [formCore_of_noOmega hF hunit (noOmega_of_bil (by omega) hbil),
      restCore_sl (bnil_of hF hunit hbil) (Or.inr hh)]
    rfl
  | Sp =>
    obtain ⟨B, hBu, hskew, hdiag, hS⟩ := hT
    have hT' : ∀ g, g ∈ W5MG.genGroup F a nat ↔ (g : Matrix (Fin a) (Fin a) F.K)ᵀ * B * g = B :=
      fun g => by rw [← SetLike.mem_coe, hS]; rfl
    have hB : W5MG.genGroup F a nat ≤ W5MG.formStab (RingHom.id F.K) B := fun g hg => by
      rw [mem_formStab, map_id_mat]; exact (hT' g).1 hg
    -- a totally isotropic subspace of dimension at least `2`
    have hsym := GroupIso.Deg2.R2b.sp_hsym hskew
    have halt : ∀ v, GroupIso.Deg2.R2b.hf (RingHom.id F.K) B v v = 0 := fun v => by
      rw [GroupIso.Deg2.R2b.hf_id]; exact GroupIso.Deg2.R2b.dot_self_alt hskew hdiag v
    obtain ⟨W, hWa, hW⟩ := GroupIso.Deg2.R2b.exists_witt_hf hsym 1 fun U hU => by
      have : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; exact zero_ne_one hU
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
      exact ⟨u, huU, hu0, halt u⟩
    have hnoO : ∀ A : Matrix (Fin a) (Fin a) F.K, W5MG.genGroup F a nat ≤ orthSub A →
        IsUnit (A + Aᵀ).det → False := fun A hA hAu =>
      sp_quad_false (by omega) hBu hskew hdiag (W := W) (by omega)
        (fun x hx y hy => by
          have := hWa x hx y hy
          rwa [GroupIso.Deg2.R2b.hf_id] at this)
        hS (fun g hg x => hA hg x) hAu
    have hne : bKer F a nat ≠ [] := fun hnil => by
      have := (bker_cases hF hunit).2 hnil B hB
      rw [this, det_zero] at hBu
      exact not_isUnit_zero hBu
    rw [formCore_of_noOmega hF hunit hnoO, restCore_sp hne]
    rfl
  | SU =>
    obtain ⟨σ, hσ1, hσ2, B, hBu, hBh, hS⟩ := hT
    obtain ⟨heven, hσeq⟩ := R2.involution_eq hF σ hσ1 hσ2
    have hσσ : ∀ x, σ (σ x) = x := fun x => congrArg (fun e : F.K ≃+* F.K => e x) hσ2
    have hfrob : ∀ M : Matrix (Fin a) (Fin a) F.K, frobM a M = M.map σ := fun M => by
      ext i j; simp [frobM, hσeq]
    -- a totally isotropic subspace of dimension at least `2`
    have hcard : Fintype.card F.K = F.p ^ (F.deg / 2) * F.p ^ (F.deg / 2) := by
      rw [Module.card_eq_pow_finrank (K := ZMod F.p), ZMod.card,
        Module.finrank_eq_card_basis (FqLA.powBasis hF), Fintype.card_fin, ← pow_add]
      congr 1
      obtain ⟨m, hm⟩ := heven
      omega
    have hr : 2 ≤ F.p ^ (F.deg / 2) := by
      have h2 : 1 ≤ F.deg / 2 := by
        obtain ⟨m, hm⟩ := heven
        have : 1 ≤ F.deg := by
          by_contra h0
          have h00 : F.deg = 0 := by omega
          have := hcard
          rw [h00] at this
          simp at this
          exact absurd this (Fintype.one_lt_card).ne'
        omega
      calc 2 ≤ F.p := (Fact.out : F.p.Prime).two_le
        _ = F.p ^ 1 := (pow_one _).symm
        _ ≤ F.p ^ (F.deg / 2) := Nat.pow_le_pow_right (Fact.out : F.p.Prime).pos h2
    have hsymU := GroupIso.Deg2.R2b.su_hsym (σ := (σ : F.K →+* F.K)) hσσ hBh
    obtain ⟨U, hUa, hU⟩ := GroupIso.Deg2.R2b.exists_witt_hf hsymU 2 fun U hU =>
      GroupIso.Deg2.R2b.su_isotropic hr hcard (fun x => hσeq x) hsymU U hU
    have hbil : ∀ X, W5MG.genGroup F a nat ≤ W5MG.formStab (RingHom.id F.K) X → X = 0 := fun X hX =>
      su_bilin_zero hσ1 hσ2 hBu hBh (U := U) (by omega) (fun x hx y hy => hUa x hx y hy) hS hX
    have hB : W5MG.genGroup F a nat ≤ W5MG.formStab (σ : F.K →+* F.K) B := fun g hg => by
      rw [← SetLike.mem_coe, hS] at hg; exact hg.2
    have key : ∀ X Y Z : Matrix (Fin a) (Fin a) F.K, (X * Y * Z)ᵀ = Zᵀ * Yᵀ * Xᵀ := by
      intro X Y Z; simp only [transpose_mul, Matrix.mul_assoc]
    have hsesq : ∀ J, (∀ M ∈ nat, (decMat F.dec a a M)ᵀ * J * frobM a (decMat F.dec a a M) = J) ↔
        W5MG.genGroup F a nat ≤ W5MG.formStab (σ : F.K →+* F.K) Jᵀ := by
      intro J
      rw [genGroup_le_formStab hunit]
      refine forall₂_congr fun M _ => ?_
      rw [hfrob]
      constructor
      · intro h
        have := congrArg transpose h
        rwa [key, transpose_transpose] at this
      · intro h
        have := congrArg transpose h
        rwa [key, transpose_transpose, transpose_transpose] at this
    have hne : hKer F a nat ≠ [] := fun hnil => by
      have h1 := (hker_cases hF (a := a) (nat := nat)).2 hnil Bᵀ
        ((hsesq Bᵀ).2 (by rw [transpose_transpose]; exact hB))
      have hB0 : B = 0 := by rw [← transpose_transpose B, h1, transpose_zero]
      rw [hB0, det_zero] at hBu
      exact not_isUnit_zero hBu
    rw [formCore_of_noOmega hF hunit (noOmega_of_bil (by omega) hbil),
      restCore_su (bnil_of hF hunit hbil) heven hne]
    rfl
  | Omega =>
    obtain ⟨Q, hQu, hS⟩ := hT
    obtain ⟨U, hUs, hU⟩ := GroupIso.Deg2.R2b.omega_witt Q
    have hTO : W5MG.genGroup F a nat ≤ orthSub Q := hS ▸ Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => by
      rw [commutatorElement_def]
      exact (orthSub Q).mul_mem ((orthSub Q).mul_mem ((orthSub Q).mul_mem h₁ h₂)
        ((orthSub Q).inv_mem h₁)) ((orthSub Q).inv_mem h₂)
    have hcases := qker_cases hF hunit
    have hne : qKer F a nat ≠ [] := fun hnil => by
      obtain ⟨Y, hYup, hYq⟩ := exists_upper Q
      have hY := hcases.2 hnil Y ⟨hYup, fun g hg x => by rw [hYq, hYq]; exact hTO hg x⟩
      have hQ0 : Q + Qᵀ = 0 := by
        refine LCCent.mat_eq_of_dot fun x y => ?_
        have h1 := LCCent.quad_add (Q := Q) x y
        rw [← hYq, ← hYq, ← hYq, hY] at h1
        simp only [quadForm, zero_mulVec, dotProduct_zero] at h1
        rw [zero_mulVec, dotProduct_zero]
        have h2 : x ⬝ᵥ (Q + Qᵀ) *ᵥ y = LCCent.pol Q x y := rfl
        linear_combination h2 - h1
      rw [hQ0, det_zero] at hQu
      exact not_isUnit_zero hQu
    obtain ⟨⟨hup, hAT⟩, hA0, -⟩ := hcases.1 hne
    set A := decMat F.dec a a (vecToMat a a ((qKer F a nat).headD [])) with hA
    obtain ⟨c, hcpol, hcq⟩ := omega_quad_eq hQu (U := U) (by omega) hUs hS
      fun g hg x => hAT hg x
    have hc0 : c ≠ 0 := fun h0 => hA0 (upper_eq_zero hup fun x => by rw [hcq, h0, zero_mul])
    have hAu : IsUnit (A + Aᵀ).det := by rw [hcpol]; exact isUnit_det_smul hc0 hQu
    have homega : omegaTest F a nat = true := by
      unfold omegaTest
      rw [Bool.not_eq_true']
      by_contra h
      rw [Bool.not_eq_false, Classical.Alg.isZeroE_iff hF, Classical.Alg.dec_detL hF,
        Classical.Alg.decMat_symL hF] at h
      exact (isUnit_iff_ne_zero.1 hAu) h
    have hpos : decide (0 < (qKer F a nat).length) = true :=
      decide_eq_true (List.length_pos_iff.2 hne)
    simp only [formCore, hpos, homega, ↓reduceIte]
    rfl

end FormCore

end GroupIso.W16Cogen
