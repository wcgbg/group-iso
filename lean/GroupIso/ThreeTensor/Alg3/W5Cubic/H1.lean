import GroupIso.ThreeTensor.Alg3.W5Cubic.TgtCoord
import GroupIso.ThreeTensor.Alg3.W5Cubic.Slot
import GroupIso.ThreeTensor.Alg3.W5Cubic.Transfer
import GroupIso.ThreeTensor.Alg3.W5Cubic.FpStep

/-!
# `H^1(D, C_j) = 0` for the targets of `cubic:detection`: reduction to the prime-field step

`tgt_h1` is the statement of `GroupIso.W4Cubic.cubic_targets_h1` (`cubic:detection`), proved from
`fp_cubic_h1` (`tensor:cubic-cohomology` after prime-field descent, `tensor:cubic-cohomology`; proved in
`FpStep.lean`, the one-factor case `fp_cubic_h1_one` by field descent from the defining-field
statement `GroupIso.Classical.tensor_cubic_one_factor`):

1. the coordinate tensor module of the target and its denominator are the Mathlib cubic module
   of the contragredient representations and its pairing submodule `J(T)` (`tΨ_L`, `tΨ_Psp`);
2. its three tensor factors are natural or dual modules of the cover `∏ G_i` of the central
   product `D` of `HeadInst.Valid.classical` (`slot_cover`), so `fp_cubic_h1` gives
   `H^1(∏ G_i, T/J(T)) = 0`;
3. `Ĥ` and `∏ G_i` induce the same transformations, so `J(T)` is the same for both
   (`pairingSub_eq_of_rel`), and a cocycle of `Ĥ` vanishing on the elements acting trivially on
   all natural modules is inflated from `D`, hence a coboundary (`h1_transfer`; `cubic:detection`).
-/

namespace GroupIso.W5Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic
open GroupIso.Classical GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2

variable {y : HeadInst} {τ : Trip}

/-- **`H^1(D, C_j) = 0` for the computed targets**, the statement of
`GroupIso.W4Cubic.cubic_targets_h1` (`cubic:detection`), from `fp_cubic_h1`. -/
theorem tgt_h1 (hy : y.Valid) (hτ : TripOK y.natDims.length τ) {ρN : NatRep y}
    (hρN : y.NatRepOK ρN)
    {ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρT)
    (c : (tgtInst y τ).base.H → Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p)
    (hc : ∀ g h, c (g * h) - (c g + (tgtInst y τ).base.L ρT g *ᵥ c h) ∈
      (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p))
    (hk : ∀ g : y.base.H, (∀ k < y.natDims.length, ρN k g = 1) →
      c g ∈ (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p)) :
    ∃ b, ∀ g : (tgtInst y τ).base.H, c g - ((tgtInst y τ).base.L ρT g *ᵥ b - b) ∈
      (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  have hρe := tgt_rep_eq τ hy hρN hτ hρT
  subst hρe
  have hρ := tgtRep_repOK τ hy hρN hτ
  obtain ⟨cp, hcp, hst, hOK⟩ := hy.classical
  obtain ⟨fac, dual, e, hsurj, hcov⟩ := hOK ρN hρN
  obtain ⟨N₀, j₀, b₀, e₀, he₀, hr₀⟩ := slot_cover cp hcp fac dual e τ.1 hτ.1
  obtain ⟨N₁, j₁, b₁, e₁, he₁, hr₁⟩ := slot_cover cp hcp fac dual e τ.2.1 hτ.2.1
  obtain ⟨N₂, j₂, b₂, e₂, he₂, hr₂⟩ := slot_cover cp hcp fac dual e τ.2.2 hτ.2.2
  set ρ := tgtRep y τ ρN
  -- the cover representations on the argument spaces of the target
  let N₀' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 0)) (Fin ((tgtInst y τ).base.d 0))
    (ZMod (tgtInst y τ).p) := N₀
  let N₁' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 1)) (Fin ((tgtInst y τ).base.d 1))
    (ZMod (tgtInst y τ).p) := N₁
  let N₂' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 2)) (Fin ((tgtInst y τ).base.d 2))
    (ZMod (tgtInst y τ).p) := N₂
  -- related elements of `Ĥ` and of the cover
  let R : y.base.H → cp.Cover → Prop := fun g x =>
    ∀ k : Fin y.natDims.length, ∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v
  have hM : ∀ g x, R g x → mRep (tM ρ 0) g = mRep N₀' x ∧
      mRep (tM ρ 1) g = mRep N₁' x ∧
      mRep (tM ρ 2) g = mRep N₂' x := by
    intro g x h
    refine ⟨?_, ?_, ?_⟩
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.1) g) = Matrix.toLinAlgEquiv' (N₀ x)
      rw [hr₀ g x (h ⟨τ.1.1, hτ.1⟩)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.2.1) g) = Matrix.toLinAlgEquiv' (N₁ x)
      rw [hr₁ g x (h ⟨τ.2.1.1, hτ.2.1⟩)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.2.2) g) = Matrix.toLinAlgEquiv' (N₂ x)
      rw [hr₂ g x (h ⟨τ.2.2.1, hτ.2.2⟩)]
  set T := cubeRep (mRep (tM ρ 0)) (mRep (tM ρ 1))
    (mRep (tM ρ 2))
  set T' := cubeRep (mRep N₀') (mRep N₁') (mRep N₂')
  have hJeq : pairingSub (mRep (tM ρ 0)) (mRep (tM ρ 1))
      (mRep (tM ρ 2)) =
      pairingSub (mRep N₀') (mRep N₁') (mRep N₂') :=
    pairingSub_eq_of_rel _ _ _ _ _ _
      (fun g => (hcov g).imp fun x hx => hM g x hx)
      (fun x => (hsurj x).imp fun g hg => hM g x hg)
  set J := pairingSub (mRep (tM ρ 0)) (mRep (tM ρ 1))
    (mRep (tM ρ 2))
  have hPsp := fun w => tΨ_Psp (y := y) (τ := τ) hy hρ w
  -- `J` is invariant
  have hJinv : ∀ g, ∀ w ∈ J, T g w ∈ J := by
    intro g w hw
    have hv : tΨ.symm w ∈ (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) := by
      rw [hPsp, LinearEquiv.apply_symm_apply]; exact hw
    have := tgt_image_invariant g hy hρ _ ((tgt_Psp_eq hy) ▸ hv)
    rw [← tgt_Psp_eq hy, hPsp, tΨ_L, LinearEquiv.apply_symm_apply] at this
    exact this
  -- `H^1` of the cover
  have hH : H1QuotZero T' ⊤ J.toAddSubgroup := by
    rw [hJeq]
    exact fp_cubic_h1 (p := (tgtInst y τ).p) hcp hst (mRep N₀')
      (mRep N₁') (mRep N₂') j₀ j₁ j₂ b₀ b₁ b₂ e₀ e₁ e₂ he₀ he₁ he₂
  have hmul : ∀ g h x x', R g x → R h x' → R (g * h) (x * x') := by
    intro g h x x' hg hh k v
    rw [map_mul, ← Matrix.mulVec_mulVec, hg k, hh k, Matrix.mulVec_mulVec]
    show _ = Alg.natActD cp (fac k) (dual k) (x * x') *ᵥ _
    rw [natActD_mul]
    rfl
  have hact : ∀ g x, R g x → T g = T' x := by
    intro g x h
    obtain ⟨h0, h1, h2⟩ := hM g x h
    show TensorProduct.map (mRep (tM ρ 0) g) (TensorProduct.map (mRep (tM ρ 1) g) (mRep (tM ρ 2) g)) =
      TensorProduct.map (mRep N₀' x) (TensorProduct.map (mRep N₁' x) (mRep N₂' x))
    rw [h0, h1, h2]
  have hker : ∀ g g' x, R g x → R g' x → tΨ (c (g⁻¹ * g')) ∈ J := by
    intro g g' x hg hg'
    refine (hPsp _).1 (hk _ fun k hk' => ?_)
    have heq : ρN k g = ρN k g' := mat_ext fun v =>
      (e ⟨k, hk'⟩).injective (by rw [hg ⟨k, hk'⟩, hg' ⟨k, hk'⟩])
    rw [map_mul, ← heq, ← map_mul, inv_mul_cancel, map_one]
  have hc' : ∀ g h, tΨ (c (g * h)) - (tΨ (c g) + T g (tΨ (c h))) ∈ J := by
    intro g h
    have := (hPsp _).1 (hc g h)
    rwa [map_sub, map_add, tΨ_L] at this
  obtain ⟨b', hb'⟩ := h1_transfer T T' J hJinv R hcov hsurj hmul hact
    (fun g => tΨ (c g)) hc' hker hH
  refine ⟨tΨ.symm b', fun g => (hPsp _).2 ?_⟩
  rw [map_sub, map_sub, tΨ_L, LinearEquiv.apply_symm_apply]
  exact hb' g

end GroupIso.W5Cubic
