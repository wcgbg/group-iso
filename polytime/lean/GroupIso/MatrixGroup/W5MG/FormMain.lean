import GroupIso.MatrixGroup.W5MG.FormSetup

/-!
# The classical type and form: correctness

`formCore_spec` (for `GroupIso.MatrixGroup.LC.classical_form`, `matrix:local-structural-input-its-construction`): if the
listed invertible natural matrices generate a classical group `T` in the stable range, then the
type and form returned by `formCore` make a valid stable classical factor with group `T`. One
lemma per type of `T`:

* `SL` (`case_sl`): `SL` preserves no bilinear or sesquilinear form (`sl_form_zero`), so all
  three tests fail.
* `Sp(B)` (`case_sp`): no invariant quadratic form has a nondegenerate polar form
  (`sp_quad_false`); the invariant bilinear forms are the multiples of `B` (`form_unique`).
* `SU(B)` (`case_su`): no nonzero invariant bilinear form (`su_bilin_zero`); the invariant
  sesquilinear forms are multiples of `Bᵀ`, and `suPick` returns a nonzero multiple fixed by `σ`.
* `Ω(Q)` (`case_omega`): an invariant upper triangular quadratic form exists, and every one is a
  nonzero multiple of `Q` (`omega_quad_eq`).

The factor data are those of `Deg2.R2.factorData_SL`, …, for the rescaled form, transported to
the returned list by `factorData_congr`. All proved.
-/

namespace GroupIso.W5MG

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.R2
open GroupIso.MTC.Alg (rd addE mulE entry idMat)
open GroupIso.MatrixGroup.LCLink (transposeL sysL vecToMat)
open GroupIso.Classical.Alg (detL symL isZeroE)

variable {F : FieldPres} {a : ℕ}

/-- `FactorData` depends on the form only through its decoding. -/
theorem factorData_congr {T : Subgroup (GL (Fin a) F.K)} {ty : ClassicalType} {form form' : FMat}
    (hwf : WellFormedMat F.p F.deg a a form)
    (hdec : decMat F.dec a a form = decMat F.dec a a form') (h : FactorData F a T ty form') :
    FactorData F a T ty form := by
  obtain ⟨-, hform, hst, hgrp⟩ := h
  set C : ClassicalFactor := ⟨F, a, ty, form, []⟩
  set C' : ClassicalFactor := ⟨F, a, ty, form', []⟩
  have hfm : C.formMat = C'.formMat := hdec
  have hb : C.bilin = C'.bilin := by
    funext u v; show u ⬝ᵥ C.formMat *ᵥ v = u ⬝ᵥ C'.formMat *ᵥ v; rw [hfm]
  have hh : C.herm = C'.herm := by
    funext u v
    show u ⬝ᵥ C.formMat *ᵥ (fun i => C.sigma (v i)) = u ⬝ᵥ C'.formMat *ᵥ (fun i => C'.sigma (v i))
    rw [hfm]; rfl
  have hq : C.quad = C'.quad := by
    funext v; show v ⬝ᵥ C.formMat *ᵥ v = v ⬝ᵥ C'.formMat *ᵥ v; rw [hfm]
  have hp : C.polar = C'.polar := by
    funext u v; show C.quad (u + v) - C.quad u - C.quad v = C'.quad (u + v) - C'.quad u - C'.quad v
    rw [hq]
  have ho : C.orth = C'.orth := by
    show qIsometryGroup C.quad = qIsometryGroup C'.quad; rw [hq]
  refine ⟨hwf, ?_, ?_, ?_⟩
  · cases ty
    · trivial
    · show Even F.deg ∧ (∀ u v, C.herm v u = C.sigma (C.herm u v)) ∧ IsUnit C.formMat.det
      rw [hh, hfm]; exact hform
    · show (∀ v, C.bilin v v = 0) ∧ IsUnit C.formMat.det
      rw [hb, hfm]; exact hform
    · show ∀ u, (∀ v, C.polar u v = 0) → u = 0
      rw [hp]; exact hform
  · cases ty
    · exact hst
    · show 64 ≤ a ∧ ∃ W : Submodule F.K (Fin a → F.K), 32 ≤ Module.finrank F.K W ∧
        ∀ u ∈ W, ∀ v ∈ W, C.herm u v = 0
      rw [hh]; exact hst
    · show 64 ≤ a ∧ ∃ W : Submodule F.K (Fin a → F.K), 32 ≤ Module.finrank F.K W ∧
        ∀ u ∈ W, ∀ v ∈ W, C.bilin u v = 0
      rw [hb]; exact hst
    · show 64 ≤ a ∧ ∃ W : Submodule F.K (Fin a → F.K), 32 ≤ Module.finrank F.K W ∧
        ∀ v ∈ W, C.quad v = 0
      rw [hq]; exact hst
  · cases ty
    · exact hgrp
    · show isometryGroup C.herm ⊓ (Matrix.GeneralLinearGroup.det).ker = T
      rw [hh]; exact hgrp
    · show isometryGroup C.bilin = T
      rw [hb]; exact hgrp
    · show ⁅C.orth, C.orth⁆ = T
      rw [ho]; exact hgrp

section Cases

variable (hF : F.Valid) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {nat : List FMat}
  (hunit : ∀ M ∈ nat, IsUnit (decMat F.dec a a M).det)
include hF hunit

theorem bnil_of (h : ∀ X, genGroup F a nat ≤ formStab (RingHom.id F.K) X → X = 0) :
    bKer F a nat = [] := by
  by_contra hne
  obtain ⟨hX, hX0, -⟩ := (bker_cases hF hunit).1 hne
  exact hX0 (h _ hX)

omit hunit in
theorem hnil_of
    (h : ∀ J, (∀ M ∈ nat, (decMat F.dec a a M)ᵀ * J * frobM a (decMat F.dec a a M) = J) → J = 0) :
    hKer F a nat = [] := by
  by_contra hne
  obtain ⟨hJ, hJ0, -⟩ := (hker_cases hF (a := a) (nat := nat)).1 hne
  exact hJ0 (h _ hJ)

omit hF hunit in
theorem noOmega_of_bil (ha : 0 < a)
    (h : ∀ X, genGroup F a nat ≤ formStab (RingHom.id F.K) X → X = 0) :
    ∀ A : Matrix (Fin a) (Fin a) F.K, genGroup F a nat ≤ orthSub A → IsUnit (A + Aᵀ).det →
      False := by
  intro A hA hAu
  have h0 := h (A + Aᵀ) fun g hg => polar_mem (hA hg)
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  rw [h0, det_zero] at hAu
  exact not_isUnit_zero hAu

omit hF hunit in
/-- The entrywise Frobenius power is a ring homomorphism. -/
theorem frobM_eq_map [CharP F.K F.p] (M : Matrix (Fin a) (Fin a) F.K) :
    frobM a M = M.map (iterateFrobenius F.K F.p (F.deg / 2)) := by
  ext i j; rfl

omit hF in
theorem sesq_iff_stab [CharP F.K F.p] (J : Matrix (Fin a) (Fin a) F.K) :
    (∀ M ∈ nat, (decMat F.dec a a M)ᵀ * J * frobM a (decMat F.dec a a M) = J) ↔
      genGroup F a nat ≤ formStab (iterateFrobenius F.K F.p (F.deg / 2)) Jᵀ := by
  rw [genGroup_le_formStab hunit]
  refine forall₂_congr fun M _ => ?_
  rw [frobM_eq_map]
  have key : ∀ X Y Z : Matrix (Fin a) (Fin a) F.K, (X * Y * Z)ᵀ = Zᵀ * Yᵀ * Xᵀ := by
    intro X Y Z; simp only [transpose_mul, Matrix.mul_assoc]
  constructor
  · intro h
    have := congrArg transpose h
    rwa [key, transpose_transpose] at this
  · intro h
    have := congrArg transpose h
    rwa [key, transpose_transpose, transpose_transpose] at this

/-- **The case `SL`.** -/
theorem case_sl (ha : 64 ≤ a)
    (hS : ((genGroup F a nat : Subgroup (GL (Fin a) F.K)) : Set (GL (Fin a) F.K)) =
      {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K).det = 1}) :
    FactorData F a (genGroup F a nat) (ClassicalType.equivBool.symm (formCore F a nat).1)
      (formCore F a nat).2 := by
  have : CharP F.K F.p := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p
  have hbil : ∀ X, genGroup F a nat ≤ formStab (RingHom.id F.K) X → X = 0 :=
    fun X hX => sl_form_zero _ (by omega) hS hX
  have hh : hKer F a nat = [] := hnil_of hF fun J hJ => by
    have := sl_form_zero _ (by omega) hS ((sesq_iff_stab hunit J).1 hJ)
    rw [← transpose_transpose J, this, transpose_zero]
  rw [formCore_of_noOmega hF hunit (noOmega_of_bil (by omega) hbil),
    restCore_sl (bnil_of hF hunit hbil) (Or.inr hh)]
  exact factorData_congr (wf_zeroL hF a) (by rw [decMat_zeroL hF, decMat_encMat])
    (factorData_SL hF _ ha hS)

omit hF hunit in
theorem isUnit_det_smul {c : F.K} (hc : c ≠ 0) {B : Matrix (Fin a) (Fin a) F.K}
    (hB : IsUnit B.det) : IsUnit (c • B).det := by
  rw [det_smul]
  exact ((isUnit_iff_ne_zero.2 hc).pow _).mul hB

omit hF hunit in
theorem smul_eq_smul_iff {c : F.K} (hc : c ≠ 0) {M B : Matrix (Fin a) (Fin a) F.K} :
    c • M = c • B ↔ M = B :=
  ⟨fun h => by simpa [hc] using congrArg (fun Z => c⁻¹ • Z) h, fun h => h ▸ rfl⟩

/-- **The case `Sp`.** -/
theorem case_sp (hcl : IsClassicalMatrixGroup 64 32 (genGroup F a nat)) (ha : 64 ≤ a)
    (B : Matrix (Fin a) (Fin a) F.K) (hBu : IsUnit B.det) (hskew : Bᵀ = -B)
    (hdiag : ∀ i, B i i = 0) (hiso : HasIsotropic (RingHom.id F.K) B 32)
    (hS : ((genGroup F a nat : Subgroup (GL (Fin a) F.K)) : Set (GL (Fin a) F.K)) =
      {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K)ᵀ * B * g = B}) :
    FactorData F a (genGroup F a nat) (ClassicalType.equivBool.symm (formCore F a nat).1)
      (formCore F a nat).2 := by
  have := finite_K hF
  have : Fintype F.K := Fintype.ofFinite _
  have hne0 : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  obtain ⟨W, hW, hWi⟩ := hiso
  have hT' : ∀ g, g ∈ genGroup F a nat ↔ (g : Matrix (Fin a) (Fin a) F.K)ᵀ * B * g = B :=
    fun g => by rw [← SetLike.mem_coe, hS]; rfl
  have hB : genGroup F a nat ≤ formStab (RingHom.id F.K) B := fun g hg => by
    rw [mem_formStab, map_id_mat]; exact (hT' g).1 hg
  -- step 1 fails
  have hnoO : ∀ A : Matrix (Fin a) (Fin a) F.K, genGroup F a nat ≤ orthSub A →
      IsUnit (A + Aᵀ).det → False := fun A hA hAu =>
    sp_quad_false (by omega) hBu hskew hdiag (W := W) (by omega) (fun x hx y hy => hWi x hx y hy)
      hS (fun g hg x => hA hg x) hAu
  -- step 2 succeeds
  have hcases := bker_cases hF hunit
  have hne : bKer F a nat ≠ [] := fun hnil => by
    have := hcases.2 hnil B hB
    rw [this, det_zero] at hBu
    exact not_isUnit_zero hBu
  obtain ⟨hX, hX0, hXwf⟩ := hcases.1 hne
  obtain ⟨c, hc⟩ := form_unique (RingHom.id F.K) hBu hB hX
    fun C hC => MatrixGroup.LCLink.classical_centralizer_scalar hcl hC
  have hc0 : c ≠ 0 := fun h0 => hX0 (by rw [hc, h0, zero_smul])
  rw [formCore_of_noOmega hF hunit hnoO, restCore_sp hne]
  refine factorData_congr hXwf (by rw [hc, decMat_encMat]) (factorData_Sp hF _ ha (c • B)
    (isUnit_det_smul hc0 hBu) (by rw [transpose_smul, hskew, smul_neg])
    (fun i => by rw [Matrix.smul_apply, hdiag, smul_zero]) ?_ ?_)
  · refine ⟨W, hW, fun x hx y hy => ?_⟩
    rw [smul_mulVec, dotProduct_smul, hWi x hx y hy, smul_zero]
  · ext g
    rw [hS]
    show _ ↔ (g : Matrix (Fin a) (Fin a) F.K)ᵀ * (c • B) * g = c • B
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_eq_smul_iff hc0]
    rfl

omit hunit in
/-- A ring automorphism fixing the root `θ` is the identity. -/
theorem eq_refl_of_root (σ : F.K ≃+* F.K)
    (h : σ (AdjoinRoot.root F.toPoly) = AdjoinRoot.root F.toPoly) : σ = RingEquiv.refl F.K := by
  ext x
  rw [← dec_encElt hF x]
  simp only [FieldPres.dec, map_sum, map_mul, map_pow, h, RingEquiv.refl_apply,
    map_natCast]

/-- **The case `SU`.** -/
theorem case_su (hcl : IsClassicalMatrixGroup 64 32 (genGroup F a nat)) (ha : 64 ≤ a)
    (σ : F.K ≃+* F.K) (hσ1 : σ ≠ RingEquiv.refl F.K) (hσ2 : σ.trans σ = RingEquiv.refl F.K)
    (B : Matrix (Fin a) (Fin a) F.K) (hBu : IsUnit B.det) (hBh : (B.map σ)ᵀ = B)
    (hiso : HasIsotropic (σ : F.K →+* F.K) B 32)
    (hS : ((genGroup F a nat : Subgroup (GL (Fin a) F.K)) : Set (GL (Fin a) F.K)) =
      {g : GL (Fin a) F.K | (g : Matrix (Fin a) (Fin a) F.K).det = 1 ∧
        ((g : Matrix (Fin a) (Fin a) F.K).map σ)ᵀ * B * g = B}) :
    FactorData F a (genGroup F a nat) (ClassicalType.equivBool.symm (formCore F a nat).1)
      (formCore F a nat).2 := by
  have := finite_K hF
  have : Fintype F.K := Fintype.ofFinite _
  obtain ⟨heven, hσeq⟩ := involution_eq hF σ hσ1 hσ2
  have hσσ : ∀ x, σ (σ x) = x := fun x => congrArg (fun e : F.K ≃+* F.K => e x) hσ2
  have hfrob : ∀ M : Matrix (Fin a) (Fin a) F.K, frobM a M = M.map σ := fun M => by
    ext i j; simp [frobM, hσeq]
  have hBij : ∀ i j, σ (B i j) = B j i := fun i j => congrFun (congrFun hBh j) i
  obtain ⟨U, hU, hUi⟩ := hiso
  have hbil : ∀ X, genGroup F a nat ≤ formStab (RingHom.id F.K) X → X = 0 := fun X hX =>
    su_bilin_zero hσ1 hσ2 hBu hBh (U := U) (by omega) hUi hS hX
  have hB : genGroup F a nat ≤ formStab (σ : F.K →+* F.K) B := fun g hg => by
    rw [← SetLike.mem_coe, hS] at hg; exact hg.2
  have key : ∀ X Y Z : Matrix (Fin a) (Fin a) F.K, (X * Y * Z)ᵀ = Zᵀ * Yᵀ * Xᵀ := by
    intro X Y Z; simp only [transpose_mul, Matrix.mul_assoc]
  have hsesq : ∀ J, (∀ M ∈ nat, (decMat F.dec a a M)ᵀ * J * frobM a (decMat F.dec a a M) = J) ↔
      genGroup F a nat ≤ formStab (σ : F.K →+* F.K) Jᵀ := by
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
  have hcases := hker_cases hF (a := a) (nat := nat)
  have hne : hKer F a nat ≠ [] := fun hnil => by
    have h1 := hcases.2 hnil Bᵀ ((hsesq Bᵀ).2 (by rw [transpose_transpose]; exact hB))
    have hB0 : B = 0 := by rw [← transpose_transpose B, h1, transpose_zero]
    have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
    rw [hB0, det_zero] at hBu
    exact not_isUnit_zero hBu
  obtain ⟨hJ, hJ0, -⟩ := hcases.1 hne
  set Jl := vecToMat a a ((hKer F a nat).headD []) with hJl
  obtain ⟨c, hc⟩ := form_unique (σ : F.K →+* F.K) hBu hB ((hsesq _).1 hJ)
    fun C hC => MatrixGroup.LCLink.classical_centralizer_scalar hcl hC
  have hJc : decMat F.dec a a Jl = c • Bᵀ := by
    rw [← transpose_transpose (decMat F.dec a a Jl), hc, transpose_smul]
  have hc0 : c ≠ 0 := fun h0 => hJ0 (by rw [hJc, h0, zero_smul])
  have hfs : ∀ l : F.K, frobM a (l • Bᵀ) = σ l • B := fun l => by
    ext i j
    rw [hfrob, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, transpose_apply,
      smul_eq_mul, smul_eq_mul, map_mul, hBij]
  have hherm : ∀ (Jm : FMat) (l : F.K), decMat F.dec a a Jm = l • Bᵀ →
      decMat F.dec a a (hermL F a Jm) = (l + σ l) • Bᵀ := fun Jm l h => by
    rw [decMat_hermL hF, h, hfs, transpose_smul, add_smul]
  have hθ : decMat F.dec a a (thetaL F a Jl) = (AdjoinRoot.root F.toPoly * c) • Bᵀ := by
    rw [decMat_thetaL hF, hJc, smul_smul]
  -- the returned matrix is a nonzero multiple `l Bᵀ` with `σ l = l`
  obtain ⟨l, hl0, hlσ, hpick⟩ : ∃ l : F.K, l ≠ 0 ∧ σ l = l ∧
      decMat F.dec a a (suPick F a Jl) = l • Bᵀ := by
    have hBtu : IsUnit (Bᵀ).det := by rw [det_transpose]; exact hBu
    by_cases h1 : c + σ c = 0
    · have hrank : FqLA.rank F a a (hermL F a Jl) = 0 := by
        rw [FqLA.rank_eq hF, hherm Jl c hJc, h1, zero_smul, rank_zero]
      refine ⟨AdjoinRoot.root F.toPoly * c + σ (AdjoinRoot.root F.toPoly * c), ?_, ?_, ?_⟩
      · intro h2
        apply hσ1
        refine eq_refl_of_root hF σ ?_
        have hσc : σ c = -c := by linear_combination h1
        rw [map_mul, hσc] at h2
        have : (σ (AdjoinRoot.root F.toPoly) - AdjoinRoot.root F.toPoly) * c = 0 := by
          linear_combination -h2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hc0)
      · rw [map_add, hσσ, add_comm]
      · simp only [suPick, hrank, beq_self_eq_true, ↓reduceIte]
        exact hherm _ _ hθ
    · have hrank : FqLA.rank F a a (hermL F a Jl) = a := by
        rw [FqLA.rank_eq hF, hherm Jl c hJc, rank_of_isUnit _
          ((isUnit_iff_isUnit_det _).2 (isUnit_det_smul h1 hBtu)), Fintype.card_fin]
      refine ⟨c + σ c, h1, by rw [map_add, hσσ, add_comm], ?_⟩
      have ha0 : (a == 0) = false := by simp; omega
      simp only [suPick, hrank, ha0, Bool.false_eq_true, ↓reduceIte]
      exact hherm _ _ hJc
  have hwfp : WellFormedMat F.p F.deg a a (suPick F a Jl) := by
    unfold suPick; split_ifs
    · exact wf_hermL hF a _
    · exact wf_hermL hF a _
  rw [formCore_of_noOmega hF hunit (noOmega_of_bil (by omega) hbil),
    restCore_su (bnil_of hF hunit hbil) heven hne]
  have hlB : (l • B).map σ = l • Bᵀ := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul,
      smul_eq_mul, map_mul, hlσ, hBij]
  refine factorData_congr hwfp (by rw [hpick, decMat_encMat, hlB]) (factorData_SU hF _ ha σ hσ1 hσ2
    (l • B) (isUnit_det_smul hl0 hBu) (by rw [hlB, transpose_smul, transpose_transpose]) ?_ ?_)
  · refine ⟨U, hU, fun x hx y hy => ?_⟩
    rw [smul_mulVec, dotProduct_smul, hUi x hx y hy, smul_zero]
  · ext g
    rw [hS]
    show _ ∧ _ ↔ _ ∧ ((g : Matrix (Fin a) (Fin a) F.K).map σ)ᵀ * (l • B) * g = l • B
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_eq_smul_iff hl0]

omit hF hunit in
/-- An upper triangular matrix with the quadratic form of `Q`. -/
theorem exists_upper (Q : Matrix (Fin a) (Fin a) F.K) :
    ∃ Y : Matrix (Fin a) (Fin a) F.K, (∀ u v : Fin a, v < u → Y u v = 0) ∧
      ∀ x, quadForm Y x = quadForm Q x := by
  refine ⟨Matrix.of fun i j => if i < j then Q i j + Q j i else if i = j then Q i i else 0,
    fun u v h => by simp [h.not_gt, h.ne'], fun x => ?_⟩
  have h := (quadForm_zero_iff ((Matrix.of fun i j => if i < j then Q i j + Q j i else
      if i = j then Q i i else 0) - Q)).2
    ⟨fun u => by simp, fun u v huv => by simp [huv, huv.not_gt, huv.ne']⟩ x
  have : quadForm ((Matrix.of fun i j => if i < j then Q i j + Q j i else
      if i = j then Q i i else 0) - Q) x =
      quadForm (Matrix.of fun i j => if i < j then Q i j + Q j i else
        if i = j then Q i i else 0) x - quadForm Q x := by
    simp only [quadForm, sub_mulVec, dotProduct_sub]
  rw [this] at h
  linear_combination h

omit hF hunit in
theorem upper_eq_zero {A : Matrix (Fin a) (Fin a) F.K} (hup : ∀ u v : Fin a, v < u → A u v = 0)
    (hq : ∀ x, quadForm A x = 0) : A = 0 := by
  obtain ⟨hd, ho⟩ := (quadForm_zero_iff A).1 hq
  ext u v
  rcases lt_trichotomy u v with h | rfl | h
  · have := ho u v h; rw [hup v u h, add_zero] at this; exact this
  · exact hd u
  · exact hup u v h

/-- **The case `Ω`.** -/
theorem case_omega (ha : 64 ≤ a) (Q : Matrix (Fin a) (Fin a) F.K) (hQu : IsUnit (Q + Qᵀ).det)
    (hsing : ∃ U : Submodule F.K (Fin a → F.K), 32 ≤ Module.finrank F.K U ∧
      ∀ x ∈ U, quadForm Q x = 0)
    (hS : genGroup F a nat = ⁅orthSub Q, orthSub Q⁆) :
    FactorData F a (genGroup F a nat) (ClassicalType.equivBool.symm (formCore F a nat).1)
      (formCore F a nat).2 := by
  have hne0 : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have hTO : genGroup F a nat ≤ orthSub Q := hS ▸ Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => by
    rw [commutatorElement_def]
    exact (orthSub Q).mul_mem ((orthSub Q).mul_mem ((orthSub Q).mul_mem h₁ h₂)
      ((orthSub Q).inv_mem h₁)) ((orthSub Q).inv_mem h₂)
  have hcases := qker_cases hF hunit
  have hne : qKer F a nat ≠ [] := fun hnil => by
    obtain ⟨Y, hYup, hYq⟩ := exists_upper Q
    have hY := hcases.2 hnil Y ⟨hYup, fun g hg x => by rw [hYq, hYq]; exact hTO hg x⟩
    have hQ0 : Q + Qᵀ = 0 := by
      refine mat_eq_of_dot fun x y => ?_
      have h1 := LCCent.quad_add (Q := Q) x y
      rw [← hYq, ← hYq, ← hYq, hY] at h1
      simp only [quadForm, zero_mulVec, dotProduct_zero] at h1
      rw [zero_mulVec, dotProduct_zero]
      have h2 : x ⬝ᵥ (Q + Qᵀ) *ᵥ y = LCCent.pol Q x y := rfl
      linear_combination h2 - h1
    rw [hQ0, det_zero] at hQu
    exact not_isUnit_zero hQu
  obtain ⟨⟨hup, hAT⟩, hA0, hAwf⟩ := hcases.1 hne
  set A := decMat F.dec a a (vecToMat a a ((qKer F a nat).headD [])) with hA
  obtain ⟨U, hU, hUs⟩ := hsing
  obtain ⟨c, hcpol, hcq⟩ := omega_quad_eq hQu (U := U) (by omega) hUs hS fun g hg x => hAT hg x
  have hc0 : c ≠ 0 := fun h0 => hA0 (upper_eq_zero hup fun x => by rw [hcq, h0, zero_mul])
  have hAu : IsUnit (A + Aᵀ).det := by rw [hcpol]; exact isUnit_det_smul hc0 hQu
  have homega : omegaTest F a nat = true := by
    unfold omegaTest
    rw [Bool.not_eq_true']
    by_contra h
    rw [Bool.not_eq_false, Classical.Alg.isZeroE_iff hF, Classical.Alg.dec_detL hF,
      Classical.Alg.decMat_symL hF] at h
    exact (isUnit_iff_ne_zero.1 hAu) h
  have hform : formCore F a nat = ((true, true), vecToMat a a ((qKer F a nat).headD [])) := by
    have hpos : decide (0 < (qKer F a nat).length) = true :=
      decide_eq_true (List.length_pos_iff.2 hne)
    simp only [formCore, hpos, homega, ↓reduceIte]
  rw [hform]
  have horth : orthSub A = orthSub Q := by
    ext g
    show (∀ x, quadForm A ((g : Matrix (Fin a) (Fin a) F.K) *ᵥ x) = quadForm A x) ↔
      ∀ x, quadForm Q ((g : Matrix (Fin a) (Fin a) F.K) *ᵥ x) = quadForm Q x
    simp only [hcq, mul_right_inj' hc0]
  exact factorData_congr hAwf (by rw [decMat_encMat]) (factorData_Omega hF _ ha A hAu
    ⟨U, hU, fun x hx => by rw [hcq, hUs x hx, mul_zero]⟩ (by rw [horth, hS]))

end Cases

/-! ### Correctness -/

/-- The decoded listed matrices as a list of units, with the same set. -/
theorem exists_units {F : FieldPres} {a : ℕ} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] :
    ∀ (nat : List FMat) (_ : ∀ M ∈ nat, IsUnit (decMat F.dec a a M).det),
      ∃ gs : List (GL (Fin a) F.K),
        List.Forall₂ (fun (A : FMat) (g : GL (Fin a) F.K) =>
          decMat F.dec a a A = (g : Matrix (Fin a) (Fin a) F.K)) nat gs ∧
        ∀ g, g ∈ gs ↔ ∃ M ∈ nat, decMat F.dec a a M = (g : Matrix (Fin a) (Fin a) F.K)
  | [], _ => ⟨[], List.Forall₂.nil, by simp⟩
  | M :: l, hunit => by
    obtain ⟨gs, h1, h2⟩ := exists_units l fun M' hM' => hunit M' (List.mem_cons_of_mem _ hM')
    have hM := hunit M List.mem_cons_self
    refine ⟨unitOf hM :: gs, List.Forall₂.cons (unitOf_val hM).symm h1, fun g => ?_⟩
    rw [List.mem_cons, h2, List.exists_mem_cons_iff]
    refine or_congr ⟨fun h => h ▸ (unitOf_val hM).symm, fun h => Units.ext ?_⟩ Iff.rfl
    rw [← h, unitOf_val]

/-- **Correctness of `formCore`** (`matrix:local-structural-input-its-construction`): if the listed matrices are invertible and
generate a classical group in the stable range, the returned type and form, with the listed
matrices as generators, form a valid stable classical factor whose group is the generated
group. -/
theorem formCore_spec {F : FieldPres} (hF : F.Valid) {a : ℕ} {nat : List FMat}
    (hcl : IsClassicalMatrixGroup 64 32 (genGroup F a nat))
    (hwf : ∀ M ∈ nat, WellFormedMat F.p F.deg a a M)
    (hunit : ∀ M ∈ nat, IsUnit (decMat F.dec a a M).det) :
    let C : ClassicalFactor := ⟨F, a, ClassicalType.equivBool.symm (formCore F a nat).1,
      (formCore F a nat).2, nat⟩
    C.Valid ∧ C.Stable ∧ C.group = genGroup F a nat := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have hFD : FactorData F a (genGroup F a nat) (ClassicalType.equivBool.symm (formCore F a nat).1)
      (formCore F a nat).2 := by
    obtain ⟨ha, hcases⟩ := hcl
    rcases hcases with h | ⟨B, hBu, hskew, hdiag, hiso, h⟩ |
      ⟨σ, hσ1, hσ2, B, hBu, hBh, hiso, h⟩ | ⟨Q, hQu, hsing, h⟩
    · exact case_sl hF hunit ha h
    · exact case_sp hF hunit ⟨ha, Or.inr (Or.inl ⟨B, hBu, hskew, hdiag, hiso, h⟩)⟩ ha B hBu
        hskew hdiag hiso h
    · exact case_su hF hunit ⟨ha, Or.inr (Or.inr (Or.inl ⟨σ, hσ1, hσ2, B, hBu, hBh, hiso, h⟩))⟩
        ha σ hσ1 hσ2 B hBu hBh hiso h
    · exact case_omega hF hunit ha Q hQu hsing h
  obtain ⟨gs, hgs, hmem⟩ := exists_units nat hunit
  show (⟨F, a, ClassicalType.equivBool.symm (formCore F a nat).1, (formCore F a nat).2, nat⟩ :
      ClassicalFactor).Valid ∧
    (⟨F, a, ClassicalType.equivBool.symm (formCore F a nat).1, (formCore F a nat).2, nat⟩ :
      ClassicalFactor).Stable ∧
    (⟨F, a, ClassicalType.equivBool.symm (formCore F a nat).1, (formCore F a nat).2, nat⟩ :
      ClassicalFactor).group = genGroup F a nat
  generalize ClassicalType.equivBool.symm (formCore F a nat).1 = ty at hFD ⊢
  generalize (formCore F a nat).2 = form at hFD ⊢
  obtain ⟨hwf', hform, hst, hgrp⟩ := hFD
  have hgrp' : (⟨F, a, ty, form, nat⟩ : ClassicalFactor).group = genGroup F a nat :=
    (group_gens _ ty form nat).trans hgrp
  refine ⟨⟨hF, hwf', hwf, ?_, gs, ?_, ?_⟩, ?_, hgrp'⟩
  · cases ty <;> exact hform
  · simp only [bind_pure_comp, List.map_eq_map, List.forall₂_map_right_iff]
    exact hgs
  · rw [hgrp', genGroup]
    congr 1
    ext g
    exact hmem g
  · cases ty <;> exact hst

end GroupIso.W5MG
