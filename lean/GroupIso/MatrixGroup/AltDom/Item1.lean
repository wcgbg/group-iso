import GroupIso.MatrixGroup.AltDom.Perms
import GroupIso.MatrixGroup.LC.LocalSteps

/-!
# `thm:alternating-dominant-actions`: item 1

`thm:alternating-dominant-actions` (item 1), proof `thm:alternating-dominant-actions`. Proved from the block action
(`GroupIso.MatrixGroup.LC.block_action`), the recognition of the alternating blocks
(`alt_recognize`), the generators of `N_blk` of `app:matrix-links` (`LCLinks.nGens`, from
`Cited.sims71_pointwiseStabilizer` and `Cited.sims71_succinctGens`) and the regular action of
`N_blk/C` (`nblk_regular`).

* `item1Dec_iff` (`thm:alternating-dominant-actions`): for `c₀ ≥ 69` a block belongs to item 1 (bounded, or
  classical with `|S_s/Z(S_s)| ≤ T_cl`) exactly when it is bounded (no local component), or its
  component is not alternating and the selected product `D` acts trivially on it (no natural
  coordinates in item 4 of `thm:large-component`). The classical and alternating components
  exclude each other (`not_alt_of_classical`); a classical component has `|S_s/Z(S_s)| > T_cl`
  exactly when it lies in the support of a selected factor (`DSpec.covers` and
  `LCSel.factor_block_cqIso`), i.e. when `D` acts nontrivially on the block.
* `item1Alg`: the lifts of the block stabilisers of the item-1 blocks; `item1Alg_spec` (the field
  `item1_blocks` of `AltDomSpec`), `item1Alg_polyTime`.
* `nblkLifts`: lifts generating `N_blk` modulo `O_p(H)` (`nblkLifts_spec`, `nblkLifts_polyTime`).
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup

/-! ### The item-1 blocks -/

/-- The local output of block `s`. -/
def locGet (J : AltDomInst) (s : ℕ) : LocalOut := J.comp.1.getD s none

/-- The coordinate output of block `s`. -/
def coordGet (J : AltDomInst) (s : ℕ) : CoordOut := J.comp.2.2.2.1.getD s none

/-- **The item-1 test**: the block is bounded (no local component), or its component is not
alternating and has no natural coordinates. -/
def item1Dec (rec : AltDomInst × ℕ → Bool) (J : AltDomInst) (s : ℕ) : Bool :=
  !(locGet J s).isSome || (!rec (J, s) && !(coordGet J s).isSome)

/-- **The lifts of item 1**: for each block of item 1, lifts generating its stabiliser modulo the
block kernel (`ba` is the block action); `[]` for the other blocks. -/
def item1Alg (ba : LargeCompInst × ℕ → LC.BlockOut) (rec : AltDomInst × ℕ → Bool)
    (J : AltDomInst) : List (List FMat) :=
  (List.range (FlagOut.t J.base.flag)).map fun s =>
    if item1Dec rec J s then (ba (J.base, s)).2.1 else []

section Blocks

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **A classical local component is not alternating** for `c₀ ≥ 69`
(`LCSel.cqNonalt_of_classical`, `LCSel.not_cqNonalt_of_alt`). -/
theorem not_alt_of_classical (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 69 ≤ c₀)
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hcl : IsClassicalLocal H o loc s) :
    ¬ IsAltLocal H o loc s := by
  have hna := LCSel.cqNonalt_of_classical hS hc₀ hs hloc hcl
  rintro ⟨sg, w, hsw, x, -, hN, ρ, -, m, ι, -⟩
  obtain ⟨-, hN', hq⟩ := LCSel.isQuasisimpleMod_localS hloc (by
    rw [hsw] at hloc; exact hloc.1)
  exact LCSel.not_cqNonalt_of_alt hq ι hna

/-- **An unbounded component that is not alternating is classical** (the standard module of
item 1 of `thm:large-component` is classical or fully deleted). -/
theorem classical_of_not_alt {c₀ : ℕ} {loc : List LocalOut} {s : ℕ} {sg : List FMat}
    {w : List (List FVec)} (hsw : loc.getD s none = some (sg, w))
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hna : ¬ IsAltLocal H o loc s) :
    IsClassicalLocal H o loc s := by
  rw [hsw] at hloc
  obtain ⟨-, -, -, -, -, -, -, hcon⟩ := hloc
  have hA := LCSel.localS_some (H := H) (o := o) hsw
  rw [← hA] at hcon
  obtain ⟨x, hx, hN, ρ, hρ, hstd⟩ := hcon
  rcases hstd with hcl | halt
  · exact ⟨sg, w, hsw, x, hx, hN, ρ, hρ, hcl⟩
  · exact absurd ⟨sg, w, hsw, x, hx, hN, ρ, hρ, halt⟩ hna

/-- **Natural coordinates exactly on the supports of the selected factors** (items 3–4 of
`thm:large-component`): `D` acts nontrivially on the block `s` iff `s` lies in the support of a
selected factor. -/
theorem coords_isSome_iff (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ} {comp : LargeCompOut}
    (hcomp : LargeCompSpec H o c₀ C_star comp) {s : ℕ} (hs : s < FlagOut.t o) :
    (comp.2.2.2.1.getD s none).isSome ↔
      ∃ f ∈ comp.2.1, IsSelected H o C_star comp.1 f ∧ s ∈ f.1 := by
  have hD : ¬ liftGroup H comp.2.2.1 ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ↔
      ∃ f ∈ comp.2.1, IsSelected H o C_star comp.1 f ∧ s ∈ f.1 := by
    rw [hcomp.item3.eq]
    constructor
    · intro hnot
      by_contra hno
      apply hnot
      refine sup_le (flag_opc_le_blockKer H o hS s hs) (iSup₂_le fun f hf => iSup_le fun hsel => ?_)
      by_contra hle
      exact hno ⟨f, hf, hsel, (hcomp.item2.supp f hf s hs).2 hle⟩
    · rintro ⟨f, hf, hsel, hsf⟩ hle
      refine (hcomp.item2.supp f hf s hs).1 hsf (le_trans ?_ hle)
      exact le_sup_of_le_right (le_iSup₂_of_le (f := fun g (_ : g ∈ comp.2.1) =>
        ⨆ (_ : IsSelected H o C_star comp.1 g), factorQ H g) f hf (le_iSup_of_le hsel le_rfl))
  rw [← hD]
  obtain ⟨h1, h2⟩ := hcomp.item4_coords.2 s hs
  constructor
  · intro hsome hle
    rw [h2 hle] at hsome
    exact Bool.false_ne_true hsome
  · intro hnot
    have := h1 hnot
    revert this
    cases comp.2.2.2.1.getD s none with
    | none => intro h; exact h.elim
    | some _ => intro _; rfl

/-- **The item-1 test is correct** (`thm:alternating-dominant-actions`), for `c₀ ≥ 69` and a correct
recognition of the alternating blocks. -/
theorem item1Dec_iff {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) {rec : AltDomInst × ℕ → Bool}
    {J : AltDomInst} (hp : J.base.base.p = p) (hd : J.base.base.d = d)
    (hS : FlagOut.Spec p d J.base.flag H)
    (hcomp : LargeCompSpec H J.base.flag c₀ C_star J.comp)
    (hrec : ∀ s < FlagOut.t J.base.flag, (rec (J, s) = true ↔ IsAltLocal H J.base.flag J.comp.1 s))
    {s : ℕ} (hs : s < FlagOut.t J.base.flag) :
    item1Dec rec J s = true ↔ IsItem1Block H J.base.flag c₀ C_star J.comp.1 s := by
  subst hp hd
  have hloc := hcomp.item1 s hs
  unfold item1Dec locGet coordGet
  cases hsw : J.comp.1.getD s none with
  | none =>
    rw [hsw] at hloc
    simp only [Option.isSome_none, Bool.not_false, Bool.true_or, true_iff]
    exact Or.inl hloc
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    have hunb : ¬ IsBoundedBlock H J.base.flag c₀ s := by rw [hsw] at hloc; exact hloc.1
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true']
    rw [Bool.eq_false_iff, Ne, hrec s hs, Bool.eq_false_iff, Ne, coords_isSome_iff hS hcomp hs]
    constructor
    · rintro ⟨hna, hnsel⟩
      have hcl := classical_of_not_alt hsw hloc hna
      refine Or.inr ⟨hcl, ?_⟩
      by_contra hbig
      obtain ⟨f, hf, hsel, hsf⟩ := hcomp.item3.covers s hs hcl (lt_of_not_ge hbig)
      exact hnsel ⟨f, hf, hsel, hsf⟩
    · rintro (hb | ⟨hcl, hsmall⟩)
      · exact absurd hb hunb
      refine ⟨not_alt_of_classical hS hc₀ hs hloc hcl, ?_⟩
      rintro ⟨f, hf, hsel, hsf⟩
      have hiso := LCSel.factor_block_cqIso hS hcomp.item1 hcomp.item2 hf hsf
      have := hsel.2
      rw [hiso.card_eq] at this
      exact absurd hsmall (not_le.2 this)

/-- **Correctness of `item1Alg`**: the field `item1_blocks` of `AltDomSpec`. -/
theorem item1Alg_spec {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) {ba : LargeCompInst × ℕ → LC.BlockOut}
    {rec : AltDomInst × ℕ → Bool} {J : AltDomInst} (hp : J.base.base.p = p)
    (hd : J.base.base.d = d) (hS : FlagOut.Spec p d J.base.flag H)
    (hcomp : LargeCompSpec H J.base.flag c₀ C_star J.comp)
    (hba : ∀ s < FlagOut.t J.base.flag, LC.BlockSpec H (FlagOut.L p d J.base.flag s)
      (FlagOut.U p d J.base.flag s) (ba (J.base, s)))
    (hrec : ∀ s < FlagOut.t J.base.flag,
      (rec (J, s) = true ↔ IsAltLocal H J.base.flag J.comp.1 s)) :
    (item1Alg ba rec J).length = FlagOut.t J.base.flag ∧ ∀ s < FlagOut.t J.base.flag,
      (IsItem1Block H J.base.flag c₀ C_star J.comp.1 s →
        LiftsOK p d H ((item1Alg ba rec J).getD s []) ∧
        matGroup p d ((item1Alg ba rec J).getD s []) ⊔
          blockKer H (FlagOut.L p d J.base.flag s) (FlagOut.U p d J.base.flag s) =
            stabSub H (FlagOut.U p d J.base.flag s)) ∧
      (¬ IsItem1Block H J.base.flag c₀ C_star J.comp.1 s → (item1Alg ba rec J).getD s [] = []) := by
  refine ⟨by simp [item1Alg], fun s hs => ?_⟩
  have hget : (item1Alg ba rec J).getD s [] =
      if item1Dec rec J s then (ba (J.base, s)).2.1 else [] := by
    rw [item1Alg, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map,
      List.getElem_range]
  have hiff := item1Dec_iff hc₀ hp hd hS hcomp hrec hs
  rw [hget]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h1))]
    exact ⟨(hba s hs).lifts, (hba s hs).gen⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (hiff.1 h)))]

end Blocks

/-! ### Polynomial time of `item1Alg` -/

theorem locGet_isSome_polyTime : ComputableInPolyTime (fun q : AltDomInst × ℕ =>
    (locGet q.1 q.2).isSome) (encPair AltDomInst.enc encUnary) encBool := by
  have hl : ComputableInPolyTime (fun q : AltDomInst × ℕ => locGet q.1 q.2)
      (encPair AltDomInst.enc encUnary) LC.encLocalOut :=
    listGetDWithInput ((fst _ _).comp (comp_polyTime.comp (fst _ _))) (snd _ _) none
  exact (by polytime : ComputableInPolyTime (fun x : LocalOut => x.isSome) LC.encLocalOut
    encBool).comp hl

theorem coordGet_isSome_polyTime : ComputableInPolyTime (fun q : AltDomInst × ℕ =>
    (coordGet q.1 q.2).isSome) (encPair AltDomInst.enc encUnary) encBool := by
  have hl : ComputableInPolyTime (fun q : AltDomInst × ℕ => coordGet q.1 q.2)
      (encPair AltDomInst.enc encUnary) LC.encCoordOut :=
    listGetDWithInput ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      (comp_polyTime.comp (fst _ _)))))) (snd _ _) none
  exact (by polytime : ComputableInPolyTime (fun x : CoordOut => x.isSome) LC.encCoordOut
    encBool).comp hl

theorem item1Dec_polyTime {rec : AltDomInst × ℕ → Bool}
    (hrec : ComputableInPolyTime rec (encPair AltDomInst.enc encUnary) encBool) :
    ComputableInPolyTime (fun q : AltDomInst × ℕ => item1Dec rec q.1 q.2)
      (encPair AltDomInst.enc encUnary) encBool := by
  have h3 : ComputableInPolyTime (fun q : AltDomInst × ℕ => (rec (q.1, q.2)))
      (encPair AltDomInst.enc encUnary) encBool :=
    hrec.comp (g := fun q : AltDomInst × ℕ => (q.1, q.2)) ((fst _ _).prod (snd _ _))
  exact (by polytime : ComputableInPolyTime (fun x : Bool × Bool × Bool =>
      !x.1 || (!x.2.1 && !x.2.2)) (encPair encBool (encPair encBool encBool)) encBool).comp
    (g := fun q : AltDomInst × ℕ =>
      ((locGet q.1 q.2).isSome, rec (q.1, q.2), (coordGet q.1 q.2).isSome))
    (locGet_isSome_polyTime.prod (h3.prod coordGet_isSome_polyTime))

/-- **`item1Alg` runs in polynomial time.** -/
theorem item1Alg_polyTime {ba : LargeCompInst × ℕ → LC.BlockOut}
    (hba : ComputableInPolyTime ba (encPair LargeCompInst.enc encUnary) LC.encBlockOut)
    {rec : AltDomInst × ℕ → Bool}
    (hrec : ComputableInPolyTime rec (encPair AltDomInst.enc encUnary) encBool) :
    ComputableInPolyTime (item1Alg ba rec) AltDomInst.enc (encList (encList QTMTInst.encFMat)) := by
  have ht := LC.t_polyTime.comp (LC.flag_polyTime.comp base_polyTime)
  dsimp only [Function.comp_def] at ht
  have hb : ComputableInPolyTime (fun q : AltDomInst × ℕ => (ba (q.1.base, q.2)).2.1)
      (encPair AltDomInst.enc encUnary) (encList QTMTInst.encFMat) :=
    (fst _ _).comp ((snd _ _).comp (hba.comp (g := fun q : AltDomInst × ℕ => (q.1.base, q.2))
      ((base_polyTime.comp (fst _ _)).prod (snd _ _))))
  have hf : ComputableInPolyTime (fun q : AltDomInst × ℕ =>
      if item1Dec rec q.1 q.2 then (ba (q.1.base, q.2)).2.1 else [])
      (encPair AltDomInst.enc encUnary) (encList QTMTInst.encFMat) :=
    ite' (item1Dec_polyTime hrec) hb (const [])
  unfold item1Alg
  exact mapWithInput (f := fun (J : AltDomInst) s =>
    if item1Dec rec J s then (ba (J.base, s)).2.1 else []) (range.comp ht) hf

/-! ### `N_blk` -/

/-- The instance of `app:matrix-links` underlying an instance. -/
def linksOf (J : AltDomInst) : LinksInst := ⟨J.base, J.comp.1⟩

/-- **Lifts generating `N_blk`** modulo `O_p(H)` (the algorithm `nGens` of `app:matrix-links`,
with the pointwise stabiliser `ps` and succinct generators `sc`). -/
def nblkLifts (ps : PermGrp × List ℕ → ElemsOut) (sc : PermGrp → List ℕ) (J : AltDomInst) :
    List FMat :=
  LCLinks.nGens (linksOf J) ps sc

theorem linksOf_polyTime : ComputableInPolyTime linksOf AltDomInst.enc LinksInst.enc := by
  have h : ComputableInPolyTime (fun J : AltDomInst => (J.base, J.comp.1)) AltDomInst.enc
      (encPair LargeCompInst.enc (encList LC.encLocalOut)) :=
    base_polyTime.prod ((fst _ _).comp comp_polyTime)
  have he : ComputableInPolyTime LinksInst.equivTuple.symm
      (encPair LargeCompInst.enc (encList LC.encLocalOut)) LinksInst.enc :=
    of_eq fun t => by simp only [LinksInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact he.comp (g := fun J : AltDomInst => (J.base, J.comp.1)) h

theorem nblkLifts_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut)
    {sc : PermGrp → List ℕ} (hsc : ComputableInPolyTime sc PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (nblkLifts ps sc) AltDomInst.enc (encList QTMTInst.encFMat) :=
  (LCLinks.nGens_polyTime hps hsc).comp linksOf_polyTime

/-- **`nblkLifts` generates `N_blk`** modulo `O_p(H)`. -/
theorem nblkLifts_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : LCLinks.PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : LCLinks.SCSpec sc) {c₀ C_star : ℕ} {J : AltDomInst}
    (hJ : J.Valid c₀ C_star) :
    LiftsOK J.base.base.p J.base.base.d J.base.base.H (nblkLifts ps sc J) ∧
      matGroup J.base.base.p J.base.base.d (nblkLifts ps sc J) ⊔ opc J.base.base.H =
        nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag := by
  obtain ⟨hV, hcomp⟩ := hJ
  have : Fact J.base.base.p.Prime := ⟨hV.1.prime⟩
  have hL : (linksOf J).Valid c₀ := ⟨hV, hcomp.local_len, hcomp.item1⟩
  obtain ⟨hlifts, hiff⟩ := LCLinks.nGens_spec hps hsc hL
  refine ⟨hlifts, ?_⟩
  ext g
  have := hiff g
  refine this.trans ⟨fun h => h.2, fun h => ⟨mem_H_of_nblk hV.2 h, h⟩⟩

end GroupIso.MatrixGroup.W3AltDom
