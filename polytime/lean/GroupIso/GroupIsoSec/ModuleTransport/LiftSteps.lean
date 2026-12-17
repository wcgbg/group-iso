import GroupIso.GroupIsoSec.ModuleTransport.LiftPairs
import GroupIso.GroupIsoSec.ModuleTransport.LiftDiag

/-!
# Matching the socle and its quotient, and lifting the triples: the three stages

`group:module-transport`, in the proof of `group:module-transport`, for a nonempty answer `(v₀, g₀) K_V`
of the quotient instance. One level of the recursion has three stages, each an algorithmic
sub-step in the standard form:

1. `diagTriples_step` (`group:matching-socle-its-quotient`): the coset `h₀ Δ` of the triples compatible on both
   layers (`DiagCompat`), by the semisimple comparison of the socles with allowed group `K_V`,
   twisting the target by `g₀`, composed with `(v₀, g₀)`;
2. `liftableTriples_step` (`group:lifting-the-triples`): the coset `h₀ Trans_Δ([z], h₀⁻¹ [z'])` of the
   liftable triples (`Liftable`), by `group:h1-transport` on `Hom(V, U) = U ⊗ V^*`
   (`liftable_triples_transport`);
3. `liftPairs_step` (`group:lifting-the-triples`, in `LiftPairs.lean`): the complete coset of compatible
   pairs, from lifts of the witness and of the generators, the shears by `Hom_Q(V, U)`, and
   succinct generators; proved from three smaller sub-steps and the coset-level argument
   `closure_lifts_eq`.

`layer_some_step` composes them.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Turing.MultiTapeTM GroupIso.CayleyTable

/-- **The triples compatible on both layers** (`group:matching-socle-its-quotient`). For a nonempty answer
`(v₀, g₀) K_V` of the quotient instance, the coset `h₀ Δ` of the triples `(u, v, g)` compatible on
both layers is computable in time `p^{O(a)} · poly(InSize)`.

Proof: `ModAlg3.diagTriples_exists`, from the socle matching with the allowed group
(`ModAlg3.socleAllowed_step`, proved in `SocleAllowed.lean`: the actions on the socles in the
adapted bases, the group `K_V` as a permutation group on `F_p^{a - s} ⊔ Ω` with `β` through the
projection to `Γ`, the semisimple comparison of `θ_U` with the twist `q ↦ θ'_U(β_{g₀} q)` for
this group, and the decoding of `(v, g)` from the permutation component) and the composition
with `(v₀, g₀)`. -/
theorem diagTriples_step : ∃ diag : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out → TripleOut,
    ComputableInPolyTime diag encLayerIn encTripleOut ∧
    ∀ I d r, LayerOK I d → r.isSome → (quotInst I d).Spec r →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β)
            (diag ((I, d), r)) :=
  ModAlg3.diagTriples_exists

/-- **The liftable triples** (`group:lifting-the-triples`). From the coset `h₀ Δ` of the triples
compatible on both layers, the coset of the liftable triples is computable in time
`p^{O(a)} · poly(InSize)`: it is `h₀ Trans_Δ([z], h₀⁻¹ [z'])` (`liftable_triples_transport`).

Proof: `ModAlg3.liftableTriples_exists`, from the transporter on the coset
(`ModAlg3.liftTransport_step`) and the composition with `h₀`. `liftTransport_step` is proved in
`LiftCohInst.lean` (the `group:cohomology-problem` instance with `j = 1` on
`X = Hom(V, U) = U ⊗ V^*`, `group:h1-transport`, and the decoding into triples), with the
validity of the instance (`ModAlg4.liftInst_valid`) and the identification of its transporter
with the liftable triples (`ModAlg4.liftInst_sem`). -/
theorem liftableTriples_step : ∃ lift : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleOut →
      TripleOut,
    ComputableInPolyTime lift encTripleIn encTripleOut ∧
    ∀ I d o, LayerOK I d →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β) o →
            CosetOutSpec (TripleRep I d) (tripleGroup I d) (Liftable I d hQ θ θ' β)
              (lift ((I, d), o)) :=
  ModAlg3.liftableTriples_exists

end GroupIso.GroupIsoSec.ModAlg2

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable ModAlg2

/-- **Matching the socle and its quotient, and lifting the triples** (`group:module-transport`), for a
nonempty answer `(v₀, g₀) K_V` of the quotient instance. Given socle data with
`0 < dim U = dim U' < a`, the complete coset of compatible pairs of the instance is computable in
time `p^{O(a)} · poly(InSize)`, and its encoding is polynomial in the size of the instance alone
(succinct generators, `group:lifting-the-triples`).

Proof: the composition of the three stages `diagTriples_step` (the triples compatible on both
layers), `liftableTriples_step` (the liftable triples, by `group:h1-transport`) and
`liftPairs_step` (the compatible pairs). -/
theorem layer_some_step : ∃ layer : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out → ModuleCompatInst.Out,
    ComputableInPolyTime layer encLayerIn ModuleCompatInst.encOut ∧
    (∃ c k, ∀ x, (ModuleCompatInst.encOut (layer x)).length ≤
      c * ((ModuleCompatInst.enc x.1.1).length + 1) ^ k) ∧
    ∀ I d r, I.Valid → InstSocleSpec I d → d.1.s = d.2.s → 0 < d.1.s → d.1.s < I.a →
      r.isSome → (quotInst I d).Spec r → I.Spec (layer ((I, d), r)) := by
  obtain ⟨diag, hdiagP, hdiag⟩ := diagTriples_step
  obtain ⟨lift, hliftP, hlift⟩ := liftableTriples_step
  obtain ⟨pairs, hpairsP, ⟨c, k, hsize⟩, hpairs⟩ := liftPairs_step
  refine ⟨fun x => pairs (x.1, lift (x.1, diag x)), ?_, ⟨c, k, fun x => hsize _⟩,
    fun I d r hI hd hs h0 hlt hr hq => ?_⟩
  · have h1 : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) ×
        ModuleCompatInst.Out => (x.1, diag x)) encLayerIn encTripleIn :=
      (ComputableInPolyTime.fst _ _).prod hdiagP
    have h2 : ComputableInPolyTime (fun x : (ModuleCompatInst × (SocleOut × SocleOut)) ×
        ModuleCompatInst.Out => (x.1, lift (x.1, diag x))) encLayerIn encTripleIn :=
      (ComputableInPolyTime.fst _ _).prod (hliftP.comp h1)
    exact hpairsP.comp h2
  · have hL : LayerOK I d := ⟨hI, hd, hs, h0, hlt⟩
    exact hpairs I d _ hL fun hQ θ θ' β hθ hθ' hβ =>
      hlift I d _ hL hQ θ θ' β hθ hθ' hβ (hdiag I d r hL hr hq hQ θ θ' β hθ hθ' hβ)

end GroupIso.GroupIsoSec.ModAlg
