import GroupIso.ThreeTensor.F4Cubic.DetectType

/-!
# `cubic:detection`: the full statement in the head setting

`cubic:detection`. `GroupIso.ThreeTensor.cubic_detection_types` states every clause of
`cubic_detection_L2` (`ThreeTensor/F2Tens/DetectL2.lean`) and adds:

* `H¹(D, C_j) = 0` for every cocycle of `D` (`cubic:detection`), not only for the cocycles `f ∘ ĉ`
  that occur in the proof of `thm:deg3`: a map `Ĥ → T_j` that is a cocycle modulo `J(T_j)` and
  lies in `J(T_j)` on the elements acting trivially on every natural module (a cocycle of the
  image `D` of `Ĥ`, inflated to `Ĥ`) is a coboundary modulo `J(T_j)` (`W5Cubic.tgt_h1`);
* "Every simple type outside `𝓛₂` occurring in the given degree-three tensor modules embeds in at
  least one `C_j`" (`cubic:detection`), for every nonzero simple subquotient of the tensor
  module `Z` of the head (`F4Cubic.detect_type`).
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix GroupIso.W7Cubic
open GroupIso.ThreeTensor.Alg3 (HeadInst)
open GroupIso.ThreeTensor.W3Cubic (tgtOf HomOK)
open GroupIso.ThreeTensor.F2Tens (HeadL2)

/-- **`cubic:detection`, full statement in the head setting** (`cubic:detection`; proof of `cubic:detection`). For a valid head instance `y` (the group `Ĥ` acting on the explicit
degree-three tensor module `Z` and on the natural modules through a central product `D` of
classical groups in the stable range) with `D ≠ 1`, the polynomial-time list of targets
`C_j = T_j/J(T_j)` (`W4Cubic.cubicTargets`; each `T_j` a tensor product of three natural or dual
modules, a valid pairing instance) satisfies:

1. every target is a valid pairing instance;
2. `H¹ = 0` for the cocycles `f ∘ ĉ` (the form used in the proof of `thm:deg3`);
3. `C_j^D = 0` (`cubic:detection`);
4. no type in `𝓛₂` embeds in any `C_j` (`cubic:detection`);
5. detection in annihilator form (the consequence for the head used in the proof of `thm:deg3`);
6. `H¹(D, C_j) = 0` for every cocycle of `D` (`cubic:detection`), inflated to `Ĥ`;
7. every simple type outside `𝓛₂` occurring in `Z` embeds in some `C_j` (`cubic:detection`):
   for a nonzero simple subquotient `W/W'` of `Z` with `¬ HeadL2`, some target has a nonzero
   simple submodule `S/J(T_j)` of `C_j` isomorphic to `W/W'`.

Clauses 1–5 are the clauses of `cubic_detection_L2` for the same list of targets. The bases of the Hom spaces into
the targets are computed by `cubic_head_detection_alg` (`F1Tens/HeadDetMain.lean`). -/
theorem cubic_detection_types :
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
        (∀ [Fact y.p.Prime], ∀ T ∈ targ y, ∀ ρN, y.NatRepOK ρN → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT →
          ∀ S : Submodule (ZMod y.p) (Fin (tgtOf y T).base.D → ZMod y.p),
            SQ (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
              ((tgtOf y T).base.Psp (decFp y.p)) →
            S ≠ (tgtOf y T).base.Psp (decFp y.p) →
            ¬HeadL2 y ρN (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
              ((tgtOf y T).base.Psp (decFp y.p))) ∧
        (∃ shape₂ : TensorShape, shape₂.degree ≤ 2 ∧
          (∀ c ∈ shape₂, ∀ f ∈ c, f.idx < y.natDims.length) ∧
          ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ c : y.base.H →₀ ZMod y.p,
            (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) shape₂) = 0 →
            ∀ v ∈ y.base.Nsp (decFp y.p),
              (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f,
                HomOK y ρ T ρT f → f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p)) →
              (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p)) ∧
        (∀ T ∈ targ y, ∀ ρN, y.NatRepOK ρN → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT →
          ∀ c : y.base.H → Fin (tgtOf y T).base.D → ZMod y.p,
            (∀ g h, c (g * h) - (c g + (tgtOf y T).base.L ρT g *ᵥ c h) ∈
              (tgtOf y T).base.Psp (decFp y.p)) →
            (∀ g : y.base.H, (∀ k < y.natDims.length, ρN k g = 1) →
              c g ∈ (tgtOf y T).base.Psp (decFp y.p)) →
            ∃ b, ∀ g : y.base.H, c g - ((tgtOf y T).base.L ρT g *ᵥ b - b) ∈
              (tgtOf y T).base.Psp (decFp y.p)) ∧
        (∀ [Fact y.p.Prime], ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN →
          ∀ W W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p),
            SQ (fun g => Matrix.toLin' (y.base.L ρ g)) W W' → W ≠ W' →
            ¬HeadL2 y ρN (fun g => Matrix.toLin' (y.base.L ρ g)) W W' →
            ∃ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT →
              ∃ S : Submodule (ZMod y.p) (Fin (tgtOf y T).base.D → ZMod y.p),
                SQ (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
                  ((tgtOf y T).base.Psp (decFp y.p)) ∧
                S ≠ (tgtOf y T).base.Psp (decFp y.p) ∧
                SQIso (fun g => Matrix.toLin' (y.base.L ρ g)) W W'
                  (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
                  ((tgtOf y T).base.Psp (decFp y.p))) := by
  refine ⟨W4Cubic.cubicTargets, W4Cubic.cubicTargets_polyTime,
    fun y hy hnt => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro T hT
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W4Cubic.tgt_valid hy (W4Cubic.tripOK_of_mem hτ)
  · intro T hT ρ hρ ρT hρT f hf ch hch
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W3Cubic.targets_h1 hy hnt (W4Cubic.tripOK_of_mem hτ) hρ hρT hf hch
  · intro T hT ρT hρT v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    obtain ⟨ρN, hρN⟩ := hy.natRep
    exact F1Tens.tgt_h0 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT v hv
  · intro _ T hT ρN hρN ρT hρT S hS hne
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact F2Tens.tgt_no_L2 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT S hS hne
  · refine ⟨W4Cubic.lowShape y.natDims.length, W4Cubic.lowShape_degree _,
      W4Cubic.lowShape_factors _, fun ρ hρ ρN hρN c hc v hv hall => ?_⟩
    refine W4Cubic.targets_detect hy hnt hρ hρN c hc hv fun τ hτ ρT hρT f hfP hfeq => ?_
    exact hall (W4Cubic.tgtInst y τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩) ρT hρT f ⟨hfP, hfeq⟩
  · intro T hT ρN hρN ρT hρT c hc hk
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W5Cubic.tgt_h1 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT c hc hk
  · intro _ ρ hρ ρN hρN W W' hs hne hL
    obtain ⟨τ, hτ, hall⟩ := F4Cubic.detect_type hy hρ hρN hs hne hL
    exact ⟨W4Cubic.tgtInst y τ, List.mem_map.2 ⟨τ, hτ, rfl⟩, hall⟩

end GroupIso.ThreeTensor
