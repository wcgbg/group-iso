import GroupIso.MatrixGroup.AltDom.ActSections
import GroupIso.MatrixGroup.AltDom.ActPolyTime
import GroupIso.MatrixGroup.AltReal.Main
import GroupIso.MatrixGroup.LC.LocalSteps

/-!
# `thm:alternating-dominant-actions`, item 2: the alternating actions

`thm:alternating-dominant-actions`, proof `thm:alternating-dominant-actions`. The sub-step `alternating_actions`
moved here unchanged from `GroupIso.MatrixGroup.AltDom.Steps`. It is proved from:

* the algorithm `W4AltDom.actAlg` (`GroupIso.MatrixGroup.AltDom.ActDefs`) with the block action
  (`LC.block_action`), the point transporter (`Cited.sims71_transporter`, for the orbits of `H` on
  the blocks and the transversal words, `thm:alternating-dominant-actions` with `struct:permutation-operations`)
  and the realisation (`app_matrix_alternating_realization`);
* its polynomial time (`W4AltDom.actAlg_polyTime`);
* the validity of the realisation instance of an alternating block (`W4AltDom.realInst_valid`,
  `app:matrix-alternating-realization` from item 1 of `thm:large-component`);
* the data of each alternating block (`W4AltDom.blockOutR_ok`);
* the assembled homomorphism and presentation (`W4AltDom.RHom`, `W4AltDom.RHom_homOnMats`,
  `W4AltDom.RHom_assembled`);
* the section bound of the assembled image (`W4AltDom.RHom_sectionBound`, `thm:alternating-dominant-actions`).
-/

namespace GroupIso.W4AltDom

open Turing.MultiTapeTM GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open Matrix

section Glue

variable {J : AltDomInst}

set_option hygiene false in
local notation "𝔭" => J.base.base.p
set_option hygiene false in
local notation "𝔡" => J.base.base.d
set_option hygiene false in
local notation "𝓗" => J.base.base.H
set_option hygiene false in
local notation "𝔬" => J.base.flag
set_option hygiene false in
local notation "𝔱" => FlagOut.t J.base.flag

/-- Homomorphisms agreeing on the listed generators of `H` are equal. -/
theorem homOnMats_unique {M : Type*} [Monoid M] {vals : List M} {R R' : 𝓗 →* M}
    (hR : HomOnMats J.base.base.gens vals R) (hR' : HomOnMats J.base.base.gens vals R') :
    R = R' := by
  refine MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage fun g hg => ?_
  obtain ⟨M', hM', hgM⟩ := hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM'
  exact (hR j hj g hgM).trans (hR' j hj g hgM).symm

/-- **Correctness of `actAlg`**, from the specifications of its parameters, for `c₀ ≥ 69` and
`C_* ≥ 5`. -/
theorem actAlg_spec {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
    {rz : AltRealInst → AltRealOut} (hba : BASpec ba) (htr : TrSpec tr) (hrz : RZSpec rz)
    {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) (hC : 5 ≤ C_star) (hJ : J.Valid c₀ C_star)
    {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s)) :
    AltActionsSpec 𝓗 𝔬 C_star J.comp J.base.base.gens (actAlg ba tr rz (J, bits)) := by
  have : Fact (𝔭).Prime := ⟨hJ.1.1.prime⟩
  -- the realisation homomorphisms of the representatives
  have hfam_ex : ∀ r, ∃ (π : BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1))
      (μ : BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
        (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)),
      r < 𝔱 → IsAltLocal 𝓗 𝔬 J.comp.1 r →
        HomOnMats (realGens ba tr J r) ((rz (realInst ba tr J r)).2.2.2.2.1.map
          (MatrixGroup.decPerm (rz (realInst ba tr J r)).1)) π ∧
        HomOnMats (realGens ba tr J r) ((rz (realInst ba tr J r)).2.2.2.2.2.map
          (decMatP 𝔭 (rz (realInst ba tr J r)).2.1)) μ ∧
        DeletedPresentation ⊥ ⊤ (BG ba tr J r) (rz (realInst ba tr J r)).1
          (rz (realInst ba tr J r)).2.1 (tensLin 𝔭 (dr J r) (rz (realInst ba tr J r)).1
            (rz (realInst ba tr J r)).2.1 (rz (realInst ba tr J r)).2.2.2.1) π μ ∧
        Nat.card (MonoidHom.mrange μ) ≤ 𝔭 ^ (5 * dr J r) := by
    intro r
    by_cases h : r < 𝔱 ∧ IsAltLocal 𝓗 𝔬 J.comp.1 r
    · have hV := realInst_valid hba htr (by omega) hJ h.1 h.2
      obtain ⟨⟨lt, -, -, -, hSP, π, μ, hπ, hμ, hSμπ, hDP⟩, -⟩ := hrz _ hV
      refine ⟨π, μ, fun _ _ => ⟨hπ, hμ, hDP, ?_⟩⟩
      have : Finite (realInst ba tr J r).base.H := by
        have : Fact (realInst ba tr J r).base.p.Prime := ⟨hJ.1.1.prime⟩
        have : Finite (GLin (ZMod (realInst ba tr J r).base.p) (Vec (realInst ba tr J r).base.p
          (realInst ba tr J r).base.d)) := LCSel.finite_glin
        exact Subtype.finite
      calc Nat.card (MonoidHom.mrange μ)
          ≤ ((realInst ba tr J r).Sg.subgroupOf (realInst ba tr J r).base.H).index :=
            card_mrange_le μ _ fun x hx => by
              have := (hSμπ ⟨x.1, Subgroup.mem_subgroupOf.1 hx⟩).1
              exact this
        _ ≤ 𝔭 ^ (5 * dr J r) := hV.2.2.2.2.2
    · exact ⟨1, 1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose piF muF hfam using hfam_ex
  have hfam' : FamOK ba tr rz J piF muF := fun r hr ha => hfam r hr ha
  have hlen := length_altList (ba := ba) (tr := tr) (rz := rz) (J := J) bits
  refine ⟨⟨hlen, fun s hs => ⟨?_, fun b hb => ?_⟩⟩, ⟨by simp [actAlg], ?_⟩, fun R' hR' => ?_⟩
  · -- the alternating blocks are those with data
    show IsAltLocal 𝓗 𝔬 J.comp.1 s ↔ ((altList ba tr rz J bits).getD s none).isSome
    rw [altList_getD bits hs, ← hbits s hs]
    cases bits.getD s false <;> simp
  · -- the data of an alternating block
    obtain ⟨hbs, rfl⟩ := altList_some hs hb
    exact blockOutR_ok hba htr hrz hc₀ hJ hs ((hbits s hs).1 hbs)
  · -- the assembled presentation
    exact ⟨RHom (piF := piF) (muF := muF) hba htr hc₀ hJ bits hbits,
      RHom_homOnMats hba htr hc₀ hJ hbits hfam',
      fun h s s' b b' hb hb' hU => RHom_assembled hba htr hc₀ hJ hbits hfam' h s s' b b' hb hb' hU⟩
  · -- the section bound
    have hR := RHom_homOnMats (piF := piF) (muF := muF) hba htr hc₀ hJ hbits hfam'
    rw [homOnMats_unique hR' hR]
    exact RHom_sectionBound hba htr hc₀ hC hJ hbits hfam' (altTotal_le hJ.1.2 hlen
      fun s hs b hb => by
        obtain ⟨hbs, rfl⟩ := altList_some hs hb
        exact (blockOutR_ok hba htr hrz hc₀ hJ hs ((hbits s hs).1 hbs)).2.2.2)

end Glue

end GroupIso.W4AltDom

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM GroupIso.MatrixGroup

/-- **The alternating actions and their assembly** (item 2 of `thm:alternating-dominant-actions`; proof `thm:alternating-dominant-actions`). For sufficiently large constants,
given the data of `thm:large-component` and the list of alternating blocks (as decided by
`alt_recognize`), the data of every alternating block (`AltBlockOK`) and the matrices of the
generators of `H` on the assembled auxiliary space `⊕_s A_s` are computable in time
`p^{O(d)}·poly(insize)`, with the section bound `p^{C_* d}` for the assembled image
(`AltActionsSpec`).

Moved unchanged from `GroupIso.MatrixGroup.AltDom.Steps`. Proof (`thm:alternating-dominant-actions`), with
`c₁ = 69` and `C₁ = 5`: the algorithm `W4AltDom.actAlg` (`W4AltDom.actAlg_polyTime`,
`W4AltDom.actAlg_spec`). The orbits of `H` on the blocks and the transversal words `t_s` come from
the point transporter on `F_p^d ⊔ blocks` (`Cited.sims71_transporter`, as in
`struct:permutation-operations`); the representative `r` of each orbit is its first block, and
the basis of `U_r` modulo `L_r` is transported to every block `s` of the orbit by `t_s`.
`app:matrix-alternating-realization` is applied once per representative, to the full stabiliser
image of `r` in its transported basis (the hypotheses: `W4AltDom.realInst_valid`), listing also the
block matrices of `t_s⁻¹ ℓ t_s` for the lifts `ℓ` of every block `s` of the orbit and of
`t_{gs}⁻¹ g t_s` for the generators `g` of `H`; so one realisation gives the data of every block of
the orbit (`W4AltDom.blockOutR_ok`) and the matrices of the generators, which form a homomorphism
`R` since the intermediate transversals cancel (`W4AltDom.RHom`, `W4AltDom.RHom_homOnMats`,
`W4AltDom.RHom_assembled`). The section bound (`thm:alternating-dominant-actions`): `W4AltDom.RHom_sectionBound`.

Cited inputs: `Cited.sims71_transporter`, and those of `LC.block_action`
(`Cited.sims71_pointwiseStabilizer`, `Cited.sims71_order`) and of
`app_matrix_alternating_realization` (`Cited.sims71_order`). -/
theorem alternating_actions : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∃ C₁ : ℕ, ∀ C_star ≥ C₁,
    ∃ alg : AltDomInst × List Bool → List (Option AltBlockOut) × List FMat,
      ComputableInPolyTime alg (encPair AltDomInst.enc (encList encBool)) encAltPart ∧
      ∀ (J : AltDomInst) (bits : List Bool), J.Valid c₀ C_star →
        (∀ s < FlagOut.t J.base.flag,
          (bits.getD s false = true ↔ IsAltLocal J.base.base.H J.base.flag J.comp.1 s)) →
        AltActionsSpec J.base.base.H J.base.flag C_star J.comp J.base.base.gens
          (alg (J, bits)) := by
  obtain ⟨ba, hbaP, hba⟩ := LC.block_action
  obtain ⟨tr, htrP, htr⟩ := Cited.sims71_transporter
  obtain ⟨rz, hrzP, hrz⟩ := app_matrix_alternating_realization
  exact ⟨69, fun c₀ hc₀ => ⟨5, fun C_star hC => ⟨W4AltDom.actAlg ba tr rz,
    W4AltDom.actAlg_polyTime hbaP htrP hrzP,
    fun J bits hJ hbits => W4AltDom.actAlg_spec hba htr hrz hc₀ hC hJ hbits⟩⟩⟩

end GroupIso.MatrixGroup.W3AltDom
