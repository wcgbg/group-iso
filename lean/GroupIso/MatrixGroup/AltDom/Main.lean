import GroupIso.MatrixGroup.AltDom.Item1
import GroupIso.MatrixGroup.AltDom.Regular
import GroupIso.MatrixGroup.AltDom.Recognize
import GroupIso.MatrixGroup.AltDom.Actions

/-!
# `thm:alternating-dominant-actions`, assembled

`thm:alternating-dominant-actions`, proof `thm:alternating-dominant-actions`. The theorem
`thm_alternating_dominant_actions` moved here unchanged from `GroupIso.MatrixGroup.Alternating`
(that module is imported by the large-component files whose results the proof uses). It is
proved from:

* item 1, the block actions: `LC.block_action` (a sub-step of `thm:large-component`) and the
  recognition `alt_recognize` (proved in `GroupIso.MatrixGroup.AltDom.Recognize`), through
  `item1Dec_iff` (`GroupIso.MatrixGroup.AltDom.Item1`);
* item 1, `N_blk/C`: the generators of `N_blk` of `app:matrix-links` (`nblkLifts`, from
  `Cited.sims71_pointwiseStabilizer` and `Cited.sims71_succinctGens`) and the regular action
  `nblk_regular` (proved, by coset enumeration with `Cited.sims71_membership`,
  `GroupIso.MatrixGroup.AltDom.Regular`);
* item 1, the permutation actions on blocks and factors: proved (`permsAlg`,
  `GroupIso.MatrixGroup.AltDom.Perms`);
* item 2: `alternating_actions` (`GroupIso.MatrixGroup.AltDom.Actions`, proved, with the running
  time `W4AltDom.actAlg_polyTime` of its algorithm), with the section bound of each alternating
  block and the dimension bound proved (`sectionBound_altBlock`, `altTotal_le`);
* the section bounds of item 1: proved (`GroupIso.MatrixGroup.AltDom.Sections`, from
  [GMP17, Prop 6.1] for the permutation images).

* `altDomAlg`: the algorithm; `altDomAlg_polyTime`; `altDomAlg_spec`.
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup

/-- The recognised alternating blocks, as a list of booleans. -/
def bitsOf (rec : AltDomInst × ℕ → Bool) (J : AltDomInst) : List Bool :=
  (List.range (FlagOut.t J.base.flag)).map fun s => rec (J, s)

/-- **The algorithm of `thm:alternating-dominant-actions`**, from the block action `ba`, the
recognition `rec`, the pointwise stabiliser `ps`, the succinct generators `sc`, the regular action
`reg` of `N_blk/C` and the alternating actions `act`. -/
def altDomAlg (ba : LargeCompInst × ℕ → LC.BlockOut) (rec : AltDomInst × ℕ → Bool)
    (ps : PermGrp × List ℕ → ElemsOut) (sc : PermGrp → List ℕ)
    (reg : AltDomInst × List FMat → ℕ × List (List ℕ))
    (act : AltDomInst × List Bool → List (Option AltBlockOut) × List FMat) (J : AltDomInst) :
    AltDomOut :=
  (item1Alg ba rec J, (nblkLifts ps sc J, reg (J, nblkLifts ps sc J)), (permsAlg J).1,
    (permsAlg J).2, act (J, bitsOf rec J))

theorem bitsOf_polyTime {rec : AltDomInst × ℕ → Bool}
    (hrec : ComputableInPolyTime rec (encPair AltDomInst.enc encUnary) encBool) :
    ComputableInPolyTime (bitsOf rec) AltDomInst.enc (encList encBool) := by
  have ht := LC.t_polyTime.comp (LC.flag_polyTime.comp base_polyTime)
  dsimp only [Function.comp_def] at ht
  unfold bitsOf
  exact mapWithInput (f := fun (J : AltDomInst) s => rec (J, s)) (range.comp ht) hrec

/-- **`altDomAlg` runs in polynomial time.** -/
theorem altDomAlg_polyTime {ba : LargeCompInst × ℕ → LC.BlockOut}
    (hba : ComputableInPolyTime ba (encPair LargeCompInst.enc encUnary) LC.encBlockOut)
    {rec : AltDomInst × ℕ → Bool}
    (hrec : ComputableInPolyTime rec (encPair AltDomInst.enc encUnary) encBool)
    {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary))
    {reg : AltDomInst × List FMat → ℕ × List (List ℕ)}
    (hreg : ComputableInPolyTime reg (encPair AltDomInst.enc (encList QTMTInst.encFMat))
      (encPair encUnary (encList (encList encUnary))))
    {act : AltDomInst × List Bool → List (Option AltBlockOut) × List FMat}
    (hact : ComputableInPolyTime act (encPair AltDomInst.enc (encList encBool)) encAltPart) :
    ComputableInPolyTime (altDomAlg ba rec ps sc reg act) AltDomInst.enc encAltDomOut := by
  have h1 := item1Alg_polyTime hba hrec
  have hL := nblkLifts_polyTime hps hsc
  have hR : ComputableInPolyTime (fun J : AltDomInst => reg (J, nblkLifts ps sc J))
      AltDomInst.enc (encPair encUnary (encList (encList encUnary))) :=
    hreg.comp (g := fun J : AltDomInst => (J, nblkLifts ps sc J)) (id'.prod hL)
  have hP1 : ComputableInPolyTime (fun J : AltDomInst => (permsAlg J).1) AltDomInst.enc
      (encList (encList encUnary)) := (fst _ _).comp permsAlg_polyTime
  have hP2 : ComputableInPolyTime (fun J : AltDomInst => (permsAlg J).2) AltDomInst.enc
      (encList (encList encUnary)) := (snd _ _).comp permsAlg_polyTime
  have hX : ComputableInPolyTime (fun J : AltDomInst => act (J, bitsOf rec J)) AltDomInst.enc
      encAltPart :=
    hact.comp (g := fun J : AltDomInst => (J, bitsOf rec J)) (id'.prod (bitsOf_polyTime hrec))
  exact h1.prod ((hL.prod hR).prod (hP1.prod (hP2.prod hX)))

/-- **Correctness of `altDomAlg`**, from the specifications of its sub-algorithms, for
`c₀ ≥ 69` and `C_* ≥ c₀ + 6`. -/
theorem altDomAlg_spec {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) (hC : c₀ + 6 ≤ C_star)
    {ba : LargeCompInst × ℕ → LC.BlockOut}
    (hba : ∀ J : LargeCompInst, J.Valid → ∀ s < FlagOut.t J.flag,
      LC.BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
        (FlagOut.U J.base.p J.base.d J.flag s) (ba (J, s)))
    {rec : AltDomInst × ℕ → Bool}
    (hrec : ∀ J : AltDomInst, J.Valid c₀ C_star → ∀ s < FlagOut.t J.base.flag,
      (rec (J, s) = true ↔ IsAltLocal J.base.base.H J.base.flag J.comp.1 s))
    {ps : PermGrp × List ℕ → ElemsOut} (hps : LCLinks.PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : LCLinks.SCSpec sc)
    {reg : AltDomInst × List FMat → ℕ × List (List ℕ)}
    (hreg : ∀ J : AltDomInst, J.Valid c₀ C_star → ∀ ls : List FMat,
        LiftsOK J.base.base.p J.base.base.d J.base.base.H ls →
        matGroup J.base.base.p J.base.base.d ls ⊔ opc J.base.base.H =
          nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag →
        ∃ φ : nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag →*
            Equiv.Perm (Fin (reg (J, ls)).1),
          HomOnMats ls ((reg (J, ls)).2.map (decPerm (reg (J, ls)).1)) φ ∧
          φ.ker = (centralC J.base.base.H J.comp.2.1).subgroupOf
            (nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag))
    {act : AltDomInst × List Bool → List (Option AltBlockOut) × List FMat}
    (hact : ∀ (J : AltDomInst) (bits : List Bool), J.Valid c₀ C_star →
        (∀ s < FlagOut.t J.base.flag,
          (bits.getD s false = true ↔ IsAltLocal J.base.base.H J.base.flag J.comp.1 s)) →
        AltActionsSpec J.base.base.H J.base.flag C_star J.comp J.base.base.gens (act (J, bits)))
    (J : AltDomInst) (hJ : J.Valid c₀ C_star) :
    AltDomSpec J.base.base.H J.base.flag c₀ C_star J.comp J.base.base.gens
      (altDomAlg ba rec ps sc reg act J) := by
  obtain ⟨hV, hcomp⟩ := hJ
  have hJ' : J.Valid c₀ C_star := ⟨hV, hcomp⟩
  have : Fact J.base.base.p.Prime := ⟨hV.1.prime⟩
  have hS := hV.2
  have hrec' := hrec J hJ'
  have hbits : ∀ s < FlagOut.t J.base.flag, ((bitsOf rec J).getD s false = true ↔
      IsAltLocal J.base.base.H J.base.flag J.comp.1 s) := by
    intro s hs
    rw [bitsOf, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map,
      List.getElem_range]
    exact hrec' s hs
  have hX := hact J (bitsOf rec J) hJ' hbits
  obtain ⟨hL1, hL2⟩ := nblkLifts_spec hps hsc hJ'
  obtain ⟨hpermA, hpermB, hpermC⟩ := permsAlg_spec hS hcomp.item2 J.base.base.gens
  refine ⟨item1Alg_spec hc₀ rfl rfl hS hcomp (hba J.base hV) hrec', ⟨hL1, hL2,
    hreg J hJ' _ hL1 hL2⟩, ⟨hpermA, hpermB, hpermC⟩, ⟨hX.blocks.1, fun s hs => ?_⟩,
    hX.assembled, ⟨fun s hs h1 => ?_, sectionBound_nblk hS (by omega) hcomp.item2,
    fun π _ => sectionBound_blockPerm hS (by omega) π,
    fun π _ => sectionBound_factorPerm hS (by omega) hcomp.item2 π, hX.sections⟩,
    altTotal_le hS hX.blocks.1 fun s hs b hb => ((hX.blocks.2 s hs).2 b hb).2.2.2⟩
  · -- item 2: the data of an alternating block, with its section bound
    refine ⟨(hX.blocks.2 s hs).1, fun b hb => ?_⟩
    obtain ⟨hlifts, hgen, ⟨π, μ, hπ, hμ, htriv, hcard, hP⟩, hdim⟩ := (hX.blocks.2 s hs).2 b hb
    exact ⟨hlifts, hgen, π, μ, hπ, hμ, htriv, hcard,
      sectionBound_altBlock hS hs (by omega) hP hcard hdim, hP⟩
  · -- the section bound for the item-1 blocks
    rcases h1 with hb | ⟨hcl, hsmall⟩
    · exact blockSectionBound_bounded hS hs (by omega) hb
    · exact blockSectionBound_classical hS hs (by omega) (hcomp.item1 s hs) hcl hsmall

end GroupIso.MatrixGroup.W3AltDom

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- **`thm:alternating-dominant-actions`**. For sufficiently large constants
`c₀`, `C_*`, given `H ≤ GL(d, p)` and the data of `thm:large-component`, the alternating-dominant
actions of items 1–2 are computable in time `p^{O(d)}·poly(insize)`: the bounded and unselected
classical block actions, the quotient `N_blk/C`, the permutation actions on blocks and factors,
and the auxiliary representations `h ↦ perm(π_h) ⊗ μ_h` of the alternating blocks assembled
into an `H`-equivariant presentation; all images have nonalternating simple sections of order
at most `T_cl`, and `Σ dim A_s ≤ 4d/3`.

Moved unchanged from `GroupIso.MatrixGroup.Alternating`. Proof (`thm:alternating-dominant-actions`): the
algorithm `W3AltDom.altDomAlg` (`altDomAlg_polyTime`, `altDomAlg_spec`), with `c₀ ≥ 69` and
`C_* ≥ c₀ + 6`, from the proved `LC.block_action`, `W3AltDom.alt_recognize`
(`GroupIso.MatrixGroup.AltDom.Recognize`, from `LC.classical_coords`) and `W3AltDom.nblk_regular`,
`W3AltDom.alternating_actions` (`GroupIso.MatrixGroup.AltDom.Actions`, proved, with the running
time `W4AltDom.actAlg_polyTime` of its algorithm), and the cited
`Cited.sims71_pointwiseStabilizer`, `Cited.sims71_succinctGens` (generators of `N_blk`),
`Cited.sims71_membership` (the coset enumeration of `N_blk/C`), `Cited.sims71_transporter` (the
transversals of the alternating blocks) and `Cited.gmp17_simpleSection_bound` (the permutation
images). -/
theorem thm_alternating_dominant_actions : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁, ∃ C₁ : ℕ, ∀ C_star ≥ C₁,
    ∃ alg : AltDomInst → AltDomOut,
      ComputableInPolyTime alg AltDomInst.enc encAltDomOut ∧
      ∀ J : AltDomInst, J.Valid c₀ C_star →
        AltDomSpec J.base.base.H J.base.flag c₀ C_star J.comp J.base.base.gens (alg J) := by
  obtain ⟨ba, hbaP, hba⟩ := LC.block_action
  obtain ⟨ps, hpsP, hps⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨sc, hscP, hsc⟩ := Cited.sims71_succinctGens
  obtain ⟨cR, hR⟩ := W3AltDom.alt_recognize
  obtain ⟨cN, hN⟩ := W3AltDom.nblk_regular
  obtain ⟨cA, hA⟩ := W3AltDom.alternating_actions
  refine ⟨max 69 (max cR (max cN cA)), fun c₀ hc₀ => ?_⟩
  obtain ⟨CR, hR'⟩ := hR c₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀)
  obtain ⟨CN, hN'⟩ := hN c₀ (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hc₀)
  obtain ⟨CA, hA'⟩ := hA c₀ (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hc₀)
  refine ⟨max (c₀ + 6) (max CR (max CN CA)), fun C_star hC => ?_⟩
  obtain ⟨rec, hrecP, hrec⟩ := hR' C_star
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨reg, hregP, hreg⟩ := hN' C_star
    (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hC)
  obtain ⟨act, hactP, hact⟩ := hA' C_star
    (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hC)
  refine ⟨W3AltDom.altDomAlg ba rec ps sc reg act,
    W3AltDom.altDomAlg_polyTime hbaP hrecP hpsP hscP hregP hactP, fun J hJ => ?_⟩
  exact W3AltDom.altDomAlg_spec (le_trans (le_max_left _ _) hc₀)
    (le_trans (le_max_left _ _) hC) hba hrec hps hsc hreg hact J hJ

end GroupIso.MatrixGroup
