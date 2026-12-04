import GroupIso.ThreeTensor.Alg3.CubicTgtValid
import GroupIso.ThreeTensor.Alg3.W5Cubic.Coord

/-!
# The targets of `cubic:detection` as Mathlib cubic modules

For a target `tgtInst y τ` (`cubic:detection`) with representations `ρ_i` of `Ĥ` on its
argument spaces `X_i`, the coordinate tensor module `T = X₁^* ⊗ X₂^* ⊗ X₃^*` (vectors indexed by
`tIdxE`) is identified (`tΨ`) with the Mathlib tensor product of the coordinate spaces carrying the
contragredient matrices `tM ρ i = contra (ρ i)`:

* `tΨ_L`: the action `L_ρ(g)` on `T` is `cubeRep` of the contragredient representations;
* `tΨ_Psp`: the denominator `P` of the target (the span of the insertions of the computed
  invariant forms, `tgt_Psp_eq`) is the pairing submodule `J(T)` of `tensor:pairing-submodule`
  (`tensor:pairing-submodule`), as asserted at `tensor:defining-fields-prime-field-pairing-coordinates`.
-/

namespace GroupIso.W5Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic
open GroupIso.Classical GroupIso.GroupIsoSec.CohomAlg2
open scoped TensorProduct

variable {y : HeadInst} {τ : Trip} [Fact (tgtInst y τ).p.Prime]

/-- The Mathlib cubic module of a target. -/
abbrev TT (y : HeadInst) (τ : Trip) : Type :=
  (Fin ((tgtInst y τ).base.d 0) → ZMod (tgtInst y τ).p) ⊗[ZMod (tgtInst y τ).p]
    ((Fin ((tgtInst y τ).base.d 1) → ZMod (tgtInst y τ).p) ⊗[ZMod (tgtInst y τ).p]
      (Fin ((tgtInst y τ).base.d 2) → ZMod (tgtInst y τ).p))

/-- The identification of the coordinate tensor module of a target with its Mathlib cubic
module. -/
noncomputable def tΨ :
    (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) ≃ₗ[ZMod (tgtInst y τ).p] TT y τ :=
  (LinearEquiv.funCongrLeft (ZMod (tgtInst y τ).p) (ZMod (tgtInst y τ).p)
    (tIdxE (tgtInst y τ).base.d)).trans cE.symm

theorem cE_tΨ (w : Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p)
    (x : Fin ((tgtInst y τ).base.d 0) × Fin ((tgtInst y τ).base.d 1) ×
      Fin ((tgtInst y τ).base.d 2)) :
    cE (tΨ w) x = w (tIdxE (tgtInst y τ).base.d x) := by
  show cE (cE.symm _) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The contragredient matrices on the argument `i` of a target. -/
abbrev tM (ρ : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p))
    (i : ℕ) :
    (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p) :=
  contra (ρ i)

variable {ρ : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}

/-- **The action on a target is the cubic tensor action of the contragredients.** -/
theorem tΨ_L (g : (tgtInst y τ).base.H) (w : Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) :
    tΨ ((tgtInst y τ).base.L ρ g *ᵥ w) =
      cubeRep (mRep (tM ρ 0)) (mRep (tM ρ 1)) (mRep (tM ρ 2)) g (tΨ w) := by
  apply cE.injective
  funext ⟨a, b, c⟩
  rw [cE_cubeRep, cE_tΨ, tgt_L_tIdxE]
  simp only [cE_tΨ, cmat, tM, contra_apply, rho_inv_eq]

/-- The decoded spanning forms of `B_{i+1}`. -/
abbrev tS (i : ℕ) (r c : ℕ) : Set (Matrix (Fin r) (Fin c) (ZMod (tgtInst y τ).p)) :=
  (tgtInst y τ).formMats i r c

theorem span_tS (hy : y.Valid) (hρ : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρ) {i : ℕ}
    (hi : i < 3) :
    Submodule.span (ZMod (tgtInst y τ).p)
        (tS (y := y) (τ := τ) i ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i))) =
      invSub (tM ρ (fj i)) (tM ρ (fk i)) := by
  ext β
  rw [show Submodule.span (ZMod (tgtInst y τ).p)
      (tS (y := y) (τ := τ) i ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i))) =
      (tgtInst y τ).Bsp i _ _ from rfl, tgt_mem_Bsp hy hi hρ]
  show _ ↔ ∀ g, (ρ (fj i) g⁻¹)ᵀ * β * ((ρ (fk i) g⁻¹)ᵀ)ᵀ = β
  simp only [Matrix.transpose_transpose]
  constructor
  · intro h g; exact h g⁻¹
  · intro h g; simpa using h g⁻¹

/-- **The denominator of a target is the pairing submodule** (`tensor:defining-fields-prime-field-pairing-coordinates`). -/
theorem tΨ_Psp (hy : y.Valid) (hρ : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρ)
    (w : Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) :
    w ∈ (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) ↔
      tΨ w ∈ pairingSub (mRep (tM ρ 0)) (mRep (tM ρ 1)) (mRep (tM ρ 2)) := by
  have hJ := map_cE_pairingSub (tM ρ 0) (tM ρ 1) (tM ρ 2)
    (tS (y := y) (τ := τ) 0 ((tgtInst y τ).base.d 1) ((tgtInst y τ).base.d 2))
    (tS (y := y) (τ := τ) 1 ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 2))
    (tS (y := y) (τ := τ) 2 ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 1))
    (span_tS hy hρ (i := 0) (by norm_num)) (span_tS hy hρ (i := 1) (by norm_num))
    (span_tS hy hρ (i := 2) (by norm_num))
  let f : (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) ≃ₗ[ZMod (tgtInst y τ).p]
      (Fin ((tgtInst y τ).base.d 0) × Fin ((tgtInst y τ).base.d 1) ×
        Fin ((tgtInst y τ).base.d 2) → ZMod (tgtInst y τ).p) :=
    LinearEquiv.funCongrLeft (ZMod (tgtInst y τ).p) (ZMod (tgtInst y τ).p)
      (tIdxE (tgtInst y τ).base.d)
  have hfapp : ∀ v x, f v x = v (tIdxE (tgtInst y τ).base.d x) := fun _ _ => rfl
  have hf : ∀ v, cE (tΨ v) = f v := fun v => by
    funext x; rw [cE_tΨ]; rfl
  have hP : ((tgtInst y τ).base.Psp (decFp (tgtInst y τ).p)).map f.toLinearMap =
      insSpan (tS (y := y) (τ := τ) 0 ((tgtInst y τ).base.d 1) ((tgtInst y τ).base.d 2))
        (tS (y := y) (τ := τ) 1 ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 2))
        (tS (y := y) (τ := τ) 2 ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 1)) := by
    rw [tgt_Psp_eq hy, PairingInst.pairingImage, Submodule.map_span, insSpan]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ((⟨a₀, ha₀, β, hβ, rfl⟩ | ⟨a₀, ha₀, β, hβ, rfl⟩) | ⟨a₀, ha₀, β, hβ, rfl⟩), rfl⟩
      · refine Or.inl (Or.inl ⟨⟨a₀, ha₀⟩, _, ⟨β, hβ, rfl⟩, ?_⟩)
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₀, Fin.ext_iff, decMat, entry]
      · refine Or.inl (Or.inr ⟨⟨a₀, ha₀⟩, _, ⟨β, hβ, rfl⟩, ?_⟩)
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₁, Fin.ext_iff, decMat, entry]
      · refine Or.inr ⟨⟨a₀, ha₀⟩, _, ⟨β, hβ, rfl⟩, ?_⟩
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₂, Fin.ext_iff, decMat, entry]
    · rintro ((⟨a₀, _, ⟨β, hβ, rfl⟩, rfl⟩ | ⟨a₀, _, ⟨β, hβ, rfl⟩, rfl⟩) |
        ⟨a₀, _, ⟨β, hβ, rfl⟩, rfl⟩)
      · refine ⟨_, Or.inl (Or.inl ⟨a₀, a₀.2, β, hβ, rfl⟩), ?_⟩
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₀, Fin.ext_iff, decMat, entry]
      · refine ⟨_, Or.inl (Or.inr ⟨a₀, a₀.2, β, hβ, rfl⟩), ?_⟩
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₁, Fin.ext_iff, decMat, entry]
      · refine ⟨_, Or.inr ⟨a₀, a₀.2, β, hβ, rfl⟩, ?_⟩
        funext ⟨a, b, c⟩
        rw [LinearEquiv.coe_coe, hfapp]
        erw [triCoord_tIdxE]
        simp [ins₂, Fin.ext_iff, decMat, entry]
  rw [← hJ] at hP
  constructor
  · intro hw
    have hm : f w ∈ (pairingSub (mRep (tM ρ 0)) (mRep (tM ρ 1)) (mRep (tM ρ 2))).map
        cE.toLinearMap := hP ▸ Submodule.mem_map_of_mem hw
    obtain ⟨t, ht, he⟩ := hm
    have : t = tΨ w := cE.injective (by rw [hf]; exact he)
    exact this ▸ ht
  · intro hw
    have hm : f w ∈ ((tgtInst y τ).base.Psp (decFp (tgtInst y τ).p)).map f.toLinearMap := by
      rw [hP, ← hf]
      exact Submodule.mem_map_of_mem hw
    obtain ⟨v, hv, he⟩ := hm
    exact f.injective he ▸ hv

end GroupIso.W5Cubic
