import GroupIso.Deg2.W5Cl.FixedSpec

/-!
# The fixed-shift branch: the equivariant maps of a summand

For a summand `S` of the target model, the basis `homKer` (`W5Cl/FixedAlg.lean`) of the solutions
of `sysHom`:

* `homKer_equivariant`: each map of the basis is equivariant for `D`;
* `homKer_separates`: the maps of the basis separate the points of the first copy of `S`
  (`exists_equivariant`, `family:projected-equation-construction`);
* `data_iff`: for `g ∈ D`, `Γw g` carries the images of `x_S` to those of `z_S` under all maps of
  the basis exactly when `Rhat g x_S = z_S`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A
local notation "V[" n "] " v => decVec (decFp R.p) n v

theorem rect_ext {a b : ℕ} {A B : Matrix (Fin a) (Fin b) (ZMod R.p)} (h : ∀ u, A *ᵥ u = B *ᵥ u) :
    A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem toW_mul (A B : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : toW R (A * B) = toW R A * toW R B :=
  (submatrix_mul_equiv _ _ _ _ _).symm

section Summand

variable {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
  {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
  (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
include hV hp h₁ h₂

/-- The basis of the equivariant maps of the summand `S`. -/
abbrev homKerS (R : ReprRedInst) (S : SumPres) : List FVec :=
  homKer R.p (wN R.dims) (S.a * S.b * S.field.deg) (gamsL R) (R.gens.map (ractL R.p S))

theorem racts_decode {g : R.Amb} (hg : g ∈ R.grp) {k : ℕ} (hk : k < R.gens.length)
    (hgk : ∀ i : Fin R.t, ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      M[R.d i, R.d i] ((R.gens.getD k []).getD i [])) :
    (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg]
      ((R.gens.map (ractL R.p S)).getD k [])) = Rhat R S ⟨g, hg⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  refine ractL_decode hV hp h₁ h₂ (g := ⟨g, hg⟩) fun i => ?_
  rw [hgk, List.getD_eq_getElem _ _ hk]

/-- **The maps of the basis are equivariant for `D`.** -/
theorem homKer_equivariant {φ : FVec} (hφ : φ ∈ homKerS R S) {g : R.Amb} (hg : g ∈ R.grp)
    (v : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ
        (Rhat R S ⟨g, hg⟩ *ᵥ v)) =
      Γw R g * reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ v) *
        (Γw R g)ᵀ := by
  set Φ := phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ)
  have hker : ∀ k < (gamsL R).length, Φ * (M[_, _] ((R.gens.map (ractL R.p S)).getD k [])) =
      ggM (M[wN R.dims, wN R.dims] ((gamsL R).getD k [])) * Φ := by
    rw [← sysHom_ker]
    have : (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) ∈
        spanVecs (decFp R.p) (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg))
        (homKerS R S) := Submodule.subset_span ⟨φ, hφ, rfl⟩
    rw [homKerS, homKer, FpLA.kernel_span] at this
    simpa using this
  change g ∈ Subgroup.closure R.genSet at hg
  revert v
  induction hg using Subgroup.closure_induction with
  | mem g hgen =>
    intro v
    obtain ⟨k, hk, hgk⟩ := hgen
    have h1 := hker k (by simpa using hk)
    rw [racts_decode hV hp h₁ h₂ (Subgroup.subset_closure ⟨k, hk, hgk⟩) hk hgk,
      gamsL_decode R hk hgk] at h1
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, reshapeM_ggM]
  | one =>
    intro v
    have : (⟨1, R.grp.one_mem⟩ : R.grp) = 1 := rfl
    rw [this, Rhat_one hV hp h₁ h₂, one_mulVec, Γw_one]
    simp
  | mul g h hg hh ihg ihh =>
    intro v
    have : (⟨g * h, R.grp.mul_mem hg hh⟩ : R.grp) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
    rw [this, Rhat_mul hV hp h₁ h₂, ← mulVec_mulVec, ihg, ihh, Γw_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  | inv g hg ihg =>
    intro v
    have hinv : (⟨g⁻¹, R.grp.inv_mem hg⟩ : R.grp) = (⟨g, hg⟩ : R.grp)⁻¹ := rfl
    have h1 : Rhat R S ⟨g, hg⟩ * Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ = 1 := by
      rw [hinv, ← Rhat_mul hV hp h₁ h₂, mul_inv_cancel, Rhat_one hV hp h₁ h₂]
    have h2 := ihg (Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ *ᵥ v)
    rw [show Rhat R S ⟨g, hg⟩ *ᵥ (Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ *ᵥ v) = v by
      rw [mulVec_mulVec, h1, one_mulVec]] at h2
    have hu : Γw R g⁻¹ * Γw R g = 1 := by rw [← Γw_mul, inv_mul_cancel, Γw_one]
    have key : ∀ X : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p),
        Γw R g⁻¹ * (Γw R g * X * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ = X := by
      intro X
      calc Γw R g⁻¹ * (Γw R g * X * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ
          = (Γw R g⁻¹ * Γw R g) * X * (Γw R g⁻¹ * Γw R g)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = X := by rw [hu]; simp
    rw [h2]
    exact (key _).symm

/-- **The maps of the basis separate the points** (`family:projected-equation-construction`). -/
theorem homKer_separates (hRV : R.Valid) {v : Fin (S.a * S.b * S.field.deg) → ZMod R.p}
    (hv : v ≠ 0) : ∃ φ ∈ homKerS R S,
      phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ v ≠ 0 := by
  obtain ⟨Φσ, hΦ, hΦv⟩ := exists_equivariant hV hp h₁ h₂ hv
  let toWL : Matrix (WIdx R) (WIdx R) (ZMod R.p) →ₗ[ZMod R.p] Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p) :=
    { toFun := toW R, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ΨL : (Fin (S.a * S.b * S.field.deg) → ZMod R.p) →ₗ[ZMod R.p] (Fin (wN R.dims * wN R.dims) → ZMod R.p) :=
    (reshapeE (p := R.p) (wN R.dims)).symm.toLinearMap ∘ₗ toWL ∘ₗ Φσ.toZModLinearMap R.p
  have hΨ : ∀ u, ΨL u = (reshapeE (p := R.p) (wN R.dims)).symm (toW R (Φσ u)) := fun u => rfl
  let ψ : Fin (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)) → ZMod R.p := fun col => ΨL (Pi.single col.modNat 1) col.divNat
  have hψ : ∀ u, phiM ψ *ᵥ u = ΨL u := by
    intro u
    have : (phiM ψ).mulVecLin = ΨL := by
      refine (Pi.basisFun (ZMod R.p) (Fin (S.a * S.b * S.field.deg))).ext fun mm => ?_
      funext u'
      simp [ψ, phiM, mulVec_single, divNat_fpf, modNat_fpf]
    rw [← this]; rfl
  have hker : ψ ∈ spanVecs (decFp R.p) (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)) (homKerS R S) := by
    rw [homKerS, homKer, FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, sysHom_ker]
    intro k hk
    have hk' : k < R.gens.length := by simpa using hk
    rw [racts_decode hV hp h₁ h₂ (genElt_mem R hRV hk') hk' (genElt_apply R hRV hk'),
      gamsL_decode R hk' (genElt_apply R hRV hk')]
    refine rect_ext fun u => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hψ, hψ, hΨ, hΨ, hΦ]
    apply reshapeM_injective (p := R.p)
    rw [reshapeM_ggM]
    change reshapeE (wN R.dims) ((reshapeE (wN R.dims)).symm _) = _ * reshapeE (wN R.dims) ((reshapeE (wN R.dims)).symm _) * _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, toW_mul, toW_mul]
    rfl
  by_contra hall
  push Not at hall
  have h0 : ∀ ψ' ∈ spanVecs (decFp R.p) (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)) (homKerS R S), phiM ψ' *ᵥ v = 0 := by
    intro ψ' hψ'
    refine Submodule.span_induction (p := fun ψ' _ => phiM ψ' *ᵥ v = 0) ?_ ?_ ?_ ?_ hψ'
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hall φ hφ
    · have : phiM (0 : Fin (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)) → ZMod R.p) = 0 := by ext; simp [phiM]
      simp [this]
    · intro x y _ _ hx hy
      have : phiM (x + y) = phiM x + phiM y := by ext; simp [phiM]
      rw [this, add_mulVec, hx, hy, add_zero]
    · intro a x _ hx
      have : phiM (a • x) = a • phiM x := by ext; simp [phiM]
      rw [this, smul_mulVec, hx, smul_zero]
  have := h0 ψ hker
  rw [hψ, hΨ, LinearEquiv.map_eq_zero_iff] at this
  apply hΦv
  rw [← toσ_toW R (Φσ v), this]
  ext; simp [toσ]

/-- **The data equations of one summand** (`family:projected-equation-construction`): for `g ∈ D`, `Γw g` carries the images
of `x_S` to those of `z_S` under all maps of the basis exactly when `Rhat g x_S = z_S`. -/
theorem data_iff (hRV : R.Valid) {g : R.Amb} (hg : g ∈ R.grp)
    (xs zs : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    (∀ φ ∈ homKerS R S,
      Γw R g * reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ xs) *
        (Γw R g)ᵀ =
      reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ zs)) ↔
      Rhat R S ⟨g, hg⟩ *ᵥ xs = zs := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨φ, hφ, hφv⟩ := homKer_separates hV hp h₁ h₂ hRV (sub_ne_zero.2 hne)
    apply hφv
    have := h φ hφ
    rw [← homKer_equivariant hV hp h₁ h₂ hφ hg] at this
    rw [mulVec_sub, reshapeM_injective this, sub_self]
  · rintro rfl φ hφ
    exact (homKer_equivariant hV hp h₁ h₂ hφ hg xs).symm

end Summand

end

end GroupIso.W5Cl
