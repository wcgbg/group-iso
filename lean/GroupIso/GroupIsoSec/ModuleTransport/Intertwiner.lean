import GroupIso.GroupIsoSec.ModuleTransport.IsoAlg
import GroupIso.GroupIsoSec.ModuleTransport.Twist

/-!
# Intertwiners of sums of simple modules

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: "For the witness and each source
stabilizer generator, match the simple summands to obtain a linear intertwiner". An intertwiner
over `g ∈ Γ` is an isomorphism from `M` to the twist `M'^{β_g}`, with action `q ↦ θ'(β_g q)`. The
computation has two parts:

* `twist_step` (proved in `Twist.lean`): the matrices `θ'(β_g q_r)` of the twisted module on the
  generators `q_r` of `Q`;
* `semisimpleIso_step` (proved in `IsoAlg.lean`): an isomorphism between two isomorphic sums of
  simple modules given on the same generators.

`intertwiner_step` composes them.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-- **The twisted module** (`group:matching-sums-simple-modules`). For `g ∈ Γ`, the matrices of `q ↦ θ'(β_g q)` on
the generators of `Q` are computable in polynomial time: a straight-line program for `g` in the
generators of `Γ` (`Cited.sims71_membership`), evaluated on the listed images `β(Γgens)`, gives
`β_g` as a permutation of `Q`; for each generator `q_r`, a straight-line program for the left
multiplication by `β_g q_r` in the left multiplications by the generators of `Q` (again
`Cited.sims71_membership`), evaluated on the matrices `θ'(q_s)`, gives `θ'(β_g q_r)` (`twistL`,
`twistL_spec`). -/
theorem twist_step : ∃ tw : ModuleCompatInst × List ℕ → List FMat,
    ComputableInPolyTime tw (encPair ModuleCompatInst.enc encPermL) (encList encFMat) ∧
    ∀ I g σ, I.Valid → PermRep I.base.m g σ → ∀ (hg : σ ∈ I.base.Γ)
      (hQ : IsGroupTable I.base.Q) θ' β,
      I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
      I.base.BetaOK hQ β →
        (tw (I, g)).length = I.base.qgens.length ∧
        I.base.QHomOK hQ ((tw (I, g)).map (decMat (decFp I.base.p) I.a I.a))
          (letI := hQ.group; θ'.comp (β ⟨σ, hg⟩).toMonoidHom) := by
  obtain ⟨memb, hmembP, hmemb⟩ := Cited.sims71_membership
  refine ⟨fun x => twistL memb x.1 x.2, ?_, fun I g σ hI hσ hg hQ θ' β hθ' hβ =>
    twistL_spec hmemb I g σ hI hσ hg hQ θ' β hθ' hβ⟩
  have h := (twistT_polyTime hmembP).comp (g := fun x : ModuleCompatInst × List ℕ =>
    (ModuleCompatInst.equivTuple x.1, x.2))
    ((mc_equivTuple_polyTime.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact h

/-- **An isomorphism of isomorphic sums of simple modules** (`group:matching-sums-simple-modules`). Given two sums of
simple modules on the same generators of `Q` that are isomorphic, an isomorphism is computable in
time `p^{O(a)} · poly(InSize)`: decompose both modules into simple summands (`decomp`), match each
summand of the first with an unused isomorphic summand of the second (a nonzero map between simple
summands is an isomorphism, found by linear equations), and add the matched isomorphisms
(`isoAlg`). The matching succeeds because the multiplicity of each type is intrinsic,
`dim Hom_Q(S, M) = m_S dim End_Q(S)` (`group:matching-sums-simple-modules`; `card_iso_eq`). -/
theorem semisimpleIso_step : ∃ iso : (ℕ × ℕ × ℕ) × List FMat × List FMat → FMat,
    ComputableInPolyTime iso (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encList encFMat) (encList encFMat))) encFMat ∧
    ∀ (A : ActedTable) (hQ : IsGroupTable A.Q), A.p.Prime → A.QGensOK hQ → ∀ a budget,
      A.p ^ a ≤ budget → ∀ gens₁ gens₂ : List FMat, gens₁.length = A.qgens.length →
      gens₂.length = A.qgens.length → ∀ θ₁ θ₂,
      A.QHomOK hQ (gens₁.map (decMat (decFp A.p) a a)) θ₁ →
      A.QHomOK hQ (gens₂.map (decMat (decFp A.p) a a)) θ₂ →
      (letI := hQ.group; socle θ₁ = ⊤) → (letI := hQ.group; socle θ₂ = ⊤) →
      (∃ α₀ : GL (Fin a) (ZMod A.p), letI := hQ.group; ∀ q, α₀.val * θ₁ q = θ₂ q * α₀.val) →
        ∃ α : GL (Fin a) (ZMod A.p), decMat (decFp A.p) a a (iso ((A.p, a, budget), gens₁, gens₂)) =
          α.val ∧ letI := hQ.group; ∀ q, α.val * θ₁ q = θ₂ q * α.val := by
  refine ⟨fun x => isoAlg x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2, isoAlg_polyTime, ?_⟩
  intro A hQ hp hgens a budget hb gens₁ gens₂ hlen₁ hlen₂ θ₁ θ₂ hθ₁ hθ₂ hss₁ hss₂ ⟨α₀, hα₀⟩
  have := Fact.mk hp
  obtain ⟨hu, hc⟩ := isoAlg_spec hgens hb hlen₁ hlen₂ hθ₁ hθ₂ hss₁ hss₂ α₀ hα₀
  exact ⟨hu.unit, hu.unit_spec.symm, hc⟩

/-- Twisting by an automorphism of the group does not change the socle. -/
theorem socle_comp_mulEquiv {K : Type*} [CommRing K] {G : Type*} [Group G] {a : ℕ}
    (θ : G →* Matrix (Fin a) (Fin a) K) (σ : G ≃* G) :
    socle (θ.comp σ.toMonoidHom) = socle θ := by
  have hinv : ∀ W, Invariant (θ.comp σ.toMonoidHom) W ↔ Invariant θ W := fun W =>
    ⟨fun h q v hv => by simpa using h (σ.symm q) v hv, fun h q v hv => h (σ q) v hv⟩
  have hsimp : ∀ W, IsSimpleSub (θ.comp σ.toMonoidHom) W ↔ IsSimpleSub θ W := fun W => by
    simp only [IsSimpleSub, hinv]
  unfold socle
  congr 1
  ext W
  exact hsimp W

/-- **Intertwiners of sums of simple modules** (`group:matching-sums-simple-modules`). For two sums of simple
modules and `g ∈ Γ` such that a twist of `M` by `g` is isomorphic to `M'`, an isomorphism `α`
with `α θ(q) = θ'(β_g q) α` is computable in time `p^{O(a)} · poly(InSize)`: the twisted module
by `twist_step`, and the isomorphism by `semisimpleIso_step`. -/
theorem intertwiner_step : ∃ inter : ModuleCompatInst × List ℕ → FMat,
    ComputableInPolyTime inter (encPair ModuleCompatInst.enc encPermL) encFMat ∧
    ∀ I g σ, I.Valid → Semisimple I → PermRep I.base.m g σ →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β → σ ∈ Matchable I hQ θ θ' β →
          ∃ α : GL (Fin I.a) (ZMod I.base.p),
            decMat (decFp I.base.p) I.a I.a (inter (I, g)) = α.val ∧
              (α, σ) ∈ I.Compatible hQ θ θ' β := by
  obtain ⟨tw, htwP, htw⟩ := twist_step
  obtain ⟨iso, hisoP, hiso⟩ := semisimpleIso_step
  refine ⟨fun x => iso ((x.1.base.p, x.1.a, x.1.budget), x.1.θ, tw x), ?_, ?_⟩
  · have hb : ComputableInPolyTime (fun I : ModuleCompatInst => I.budget) ModuleCompatInst.enc
        encUnary := by
      have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT
          encUnary := by
        polytime
      exact h.comp mc_equivTuple_polyTime
    have h1 : ComputableInPolyTime (fun x : ModuleCompatInst × List ℕ =>
        ((x.1.base.p, x.1.a, x.1.budget), x.1.θ, tw x))
        (encPair ModuleCompatInst.enc encPermL) (encPair (encPair encUnary (encPair encUnary
          encUnary)) (encPair (encList encFMat) (encList encFMat))) :=
      (((mc_p_polyTime.prod (mc_a_polyTime.prod hb)).comp (ComputableInPolyTime.fst _ _)).prod
        ((mc_θ_polyTime.comp (ComputableInPolyTime.fst _ _)).prod htwP))
    exact hisoP.comp (g := fun x : ModuleCompatInst × List ℕ =>
      ((x.1.base.p, x.1.a, x.1.budget), x.1.θ, tw x)) h1
  · intro I g σ hI hss hσ hQ θ θ' β hθ hθ' hβ hm
    obtain ⟨α₀, hg, hc₀⟩ := hm
    let := hQ.group
    obtain ⟨hlen, htwOK⟩ := htw I g σ hI hσ hg hQ θ' β hθ' hβ
    have hs := hss hQ θ θ' hθ hθ'
    obtain ⟨α, hα, hc⟩ := hiso I.base hQ hI.base.prime hI.base.gens I.a I.budget hI.budget I.θ
      (tw (I, g)) hI.theta_len.1 hlen θ (θ'.comp (β ⟨σ, hg⟩).toMonoidHom) hθ htwOK hs.1
      (by rw [socle_comp_mulEquiv]; exact hs.2) ⟨α₀, fun q => hc₀ q⟩
    exact ⟨α, hα, hg, fun q => hc q⟩

end GroupIso.GroupIsoSec.ModAlg
