import GroupIso.ThreeTensor.Alg3.W5Cubic.H1
import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.FpH0
import GroupIso.ThreeTensor.Alg3.CubicDetect

/-!
# `C_j^D = 0` for the targets of `cubic:detection` ("Moreover `C_j^D = 0`"), proof of `cubic:detection` (from
`tensor:cubic-cohomology`, after prime-field descent). `tgt_h0` is the
fixed-space analogue of `GroupIso.W5Cubic.tgt_h1`, in the setting of the head
(`Alg3.HeadInst`): a vector of the computed target `T_j` fixed by `Ĥ` modulo `J(T_j)` lies in
`J(T_j)`. The proof is that of `tgt_h1` with `GroupIso.W12Cubic.fp_cubic_h0` in place of
`fp_cubic_h1`: the coordinates identify `C_j` with `T/J(T)` for the contragredient cube
representation (`tΨ_L`, `tΨ_Psp`), whose factors are natural or dual modules of the cover
`∏ G_i` (`slot_cover`), and `Ĥ` and `∏ G_i` induce the same transformations.

`cubic_detection_full` adds this clause to `W3Cubic.cubic_detection`.
-/

namespace GroupIso.ThreeTensor.F1Tens

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic GroupIso.W5Cubic
open GroupIso.Classical GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2

variable {y : HeadInst} {τ : Trip}

/-- **`C_j^D = 0` for the computed targets** (`cubic:detection`): a vector of `T_j` fixed by `Ĥ`
modulo `J(T_j)` lies in `J(T_j)`. -/
theorem tgt_h0 (hy : y.Valid) (hτ : TripOK y.natDims.length τ) {ρN : NatRep y}
    (hρN : y.NatRepOK ρN)
    {ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρT)
    (v : Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p)
    (hv : ∀ g : (tgtInst y τ).base.H, (tgtInst y τ).base.L ρT g *ᵥ v - v ∈
      (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p)) :
    v ∈ (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) := by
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
  have hH : H0QuotZero T' ⊤ J.toAddSubgroup := by
    rw [hJeq]
    exact W12Cubic.fp_cubic_h0 (p := (tgtInst y τ).p) hcp hst (mRep N₀')
      (mRep N₁') (mRep N₂') j₀ j₁ j₂ b₀ b₁ b₂ e₀ e₁ e₂ he₀ he₁ he₂
  have hact : ∀ g x, R g x → T g = T' x := by
    intro g x h
    obtain ⟨h0, h1, h2⟩ := hM g x h
    show TensorProduct.map (mRep (tM ρ 0) g) (TensorProduct.map (mRep (tM ρ 1) g) (mRep (tM ρ 2) g)) =
      TensorProduct.map (mRep N₀' x) (TensorProduct.map (mRep N₁' x) (mRep N₂' x))
    rw [h0, h1, h2]
  refine (hPsp v).2 (hH _ (AddSubgroup.mem_top _) fun x => ?_)
  obtain ⟨g, hg⟩ := hsurj x
  have h1 := (hPsp _).1 (hv g)
  rw [map_sub] at h1
  erw [tΨ_L] at h1
  rw [← hact g x hg]
  exact h1

end GroupIso.ThreeTensor.F1Tens

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix
open GroupIso.ThreeTensor.Alg3 (HeadInst)
open GroupIso.ThreeTensor.W3Cubic (tgtOf HomOK targets_h1)

/-- **`cubic:detection`, with `C_j^D = 0`** (`cubic:detection`). The statement of
`W3Cubic.cubic_detection` (the targets `C_j = T_j/J(T_j)` are computable in polynomial time, are
valid pairing instances, have vanishing first cohomology for the cocycles that occur, and detect
every simple type of the head outside `𝓛₂`), together with the clause `C_j^D = 0`
(`cubic:detection`): a vector of `T_j` fixed by `Ĥ` (which acts through `D`) modulo `J(T_j)` lies in
`J(T_j)` (`F1Tens.tgt_h0`). The clause "no type in `𝓛₂` embeds in any `C_j`" is added in
`ThreeTensor.cubic_detection_L2` (`ThreeTensor/F2Tens/DetectL2.lean`). -/
theorem cubic_detection_full :
    ∃ targ : HeadInst → List PairingInst,
      ComputableInPolyTime targ HeadInst.enc (encList PairingInst.enc) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        (∀ T ∈ targ y, (tgtOf y T).Valid) ∧
        (∀ T ∈ targ y, ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f, HomOK y ρ T ρT f → ∀ ch,
            y.base.CocycleOK (decFp y.p) ρ ch → ∃ b, ∀ g : y.base.H,
              f *ᵥ ch g - ((tgtOf y T).base.L ρT g *ᵥ b - b) ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
        (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT →
          ∀ v, (∀ g : (tgtOf y T).base.H, (tgtOf y T).base.L ρT g *ᵥ v - v ∈
            (tgtOf y T).base.Psp (decFp y.p)) → v ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
        ∃ shape₂ : TensorShape, shape₂.degree ≤ 2 ∧
          (∀ c ∈ shape₂, ∀ f ∈ c, f.idx < y.natDims.length) ∧
          ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ c : y.base.H →₀ ZMod y.p,
            (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) shape₂) = 0 →
            ∀ v ∈ y.base.Nsp (decFp y.p),
              (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f,
                HomOK y ρ T ρT f → f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p)) →
              (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p) := by
  refine ⟨W4Cubic.cubicTargets, W4Cubic.cubicTargets_polyTime, fun y hy hnt => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro T hT
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W4Cubic.tgt_valid hy (W4Cubic.tripOK_of_mem hτ)
  · intro T hT ρ hρ ρT hρT f hf ch hch
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact targets_h1 hy hnt (W4Cubic.tripOK_of_mem hτ) hρ hρT hf hch
  · intro T hT ρT hρT v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    obtain ⟨ρN, hρN⟩ := hy.natRep
    exact F1Tens.tgt_h0 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT v hv
  · refine ⟨W4Cubic.lowShape y.natDims.length, W4Cubic.lowShape_degree _,
      W4Cubic.lowShape_factors _, fun ρ hρ ρN hρN c hc v hv hall => ?_⟩
    refine W4Cubic.targets_detect hy hnt hρ hρN c hc hv fun τ hτ ρT hρT f hfP hfeq => ?_
    exact hall (W4Cubic.tgtInst y τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩) ρT hρT f ⟨hfP, hfeq⟩

end GroupIso.ThreeTensor
