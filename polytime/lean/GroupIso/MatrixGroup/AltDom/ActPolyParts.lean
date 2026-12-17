import GroupIso.MatrixGroup.AltDom.ActDefs
import GroupIso.MatrixGroup.LC.LocalBlkPolyTime
import GroupIso.MatrixGroup.AltReal.PolyTime

/-!
# `thm:alternating-dominant-actions`, item 2: polynomial-time pieces of the alternating actions

`thm:alternating-dominant-actions`. Compositional certificates for the pieces of `W4AltDom.actAlg`
(`GroupIso.MatrixGroup.AltDom.ActDefs`), over an arbitrary encoded context, given the three
parameters (the block action `ba`, the point transporter `tr`, the realisation `rz`) in polynomial
time:

* the projections of an instance;
* the orbits and transversals (`bpt`, `trAns`, `sameOrb`, `trMat`, `repOf`, `basOfR`);
* the block matrices and the realisation instance (`imgB`, `blkMat2`, `chunk`, `realGens`,
  `locGens`, `realInst`, `chunkOff`);
* the assembled matrices (`szA`, `aA`, `mA`, `offA` as the length of a flattened list, `fixPerm`,
  `inBlk`, `ownerA`, `entryL`, `rMatL`, `cIdx`, `piC`, `muC`, `genMat`);
* the block data (`ambMat`, `blockOutR`, `altList`).

The total auxiliary dimension `offA alt alt.length` is bounded by the encoded length of the
realisation outputs, since these list `a` and `m` in unary (`encAltRealOut`); every loop is a
`map` or `find?` over a list of polynomial length, so no growth bound is needed.
-/

namespace GroupIso.W5AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
open GroupIso.MatrixGroup.W3Local GroupIso.W4AltDom
open LCLinks (matOpsF normF)
open QTMTInst (encFVec encFMat)

/-- The encoding of the data of one alternating block. -/
noncomputable abbrev encAltBlockOut : AltBlockOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encFMat (encPair (encList encFMat)
    (encPair (encList (encList encUnary)) (encList encFMat)))))

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### Projections -/

@[fun_prop]
theorem altBase_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun c => (J c).base) enc LargeCompInst.enc :=
  (fst _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime AltDomInst.equivTuple AltDomInst.enc
    (encPair LargeCompInst.enc encLargeCompOut)).comp hJ)

@[fun_prop]
theorem altComp_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun c => (J c).comp) enc encLargeCompOut :=
  (snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime AltDomInst.equivTuple AltDomInst.enc
    (encPair LargeCompInst.enc encLargeCompOut)).comp hJ)

@[fun_prop]
theorem lcBase_polyTime' {L : γ → LargeCompInst}
    (hL : ComputableInPolyTime L enc LargeCompInst.enc) :
    ComputableInPolyTime (fun c => (L c).base) enc MatGrpInst.enc :=
  LC.base_polyTime.comp hL

@[fun_prop]
theorem lcFlag_polyTime' {L : γ → LargeCompInst}
    (hL : ComputableInPolyTime L enc LargeCompInst.enc) :
    ComputableInPolyTime (fun c => (L c).flag) enc encFlagOut :=
  LC.flag_polyTime.comp hL

theorem mgTuple_polyTime' {M : γ → MatGrpInst} (hM : ComputableInPolyTime M enc MatGrpInst.enc) :
    ComputableInPolyTime (fun c => MatGrpInst.equivTuple (M c)) enc MatGrpInst.encTuple :=
  (of_eq fun _ => rfl : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc
    MatGrpInst.encTuple).comp hM

@[fun_prop]
theorem mgP_polyTime' {M : γ → MatGrpInst} (hM : ComputableInPolyTime M enc MatGrpInst.enc) :
    ComputableInPolyTime (fun c => (M c).p) enc encUnary :=
  (fst _ _).comp (mgTuple_polyTime' hM)

@[fun_prop]
theorem mgD_polyTime' {M : γ → MatGrpInst} (hM : ComputableInPolyTime M enc MatGrpInst.enc) :
    ComputableInPolyTime (fun c => (M c).d) enc encUnary :=
  (fst _ _).comp ((snd _ _).comp (mgTuple_polyTime' hM))

@[fun_prop]
theorem mgGens_polyTime' {M : γ → MatGrpInst} (hM : ComputableInPolyTime M enc MatGrpInst.enc) :
    ComputableInPolyTime (fun c => (M c).gens) enc (encList encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (mgTuple_polyTime' hM)))

@[fun_prop]
theorem mgBudget_polyTime' {M : γ → MatGrpInst}
    (hM : ComputableInPolyTime M enc MatGrpInst.enc) :
    ComputableInPolyTime (fun c => (M c).budget) enc encUnary :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (mgTuple_polyTime' hM)))

@[fun_prop]
theorem flagT_polyTime' {o : γ → FlagOut} (ho : ComputableInPolyTime o enc encFlagOut) :
    ComputableInPolyTime (fun c => FlagOut.t (o c)) enc encUnary :=
  LC.t_polyTime.comp ho

@[fun_prop]
theorem stabGrp_polyTime' {L : γ → LargeCompInst}
    (hL : ComputableInPolyTime L enc LargeCompInst.enc) :
    ComputableInPolyTime (fun c => stabGrp (L c)) enc PermGrp.enc :=
  stabGrp_polyTime.comp hL

attribute [local fun_prop] W3Local.allVecs_polyTime' basL_polyTime' W3Local.normF_polyTime'

@[fun_prop]
theorem lSpanL_polyTime' {o : γ → FlagOut} {s : γ → ℕ}
    (ho : ComputableInPolyTime o enc encFlagOut) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => lSpanL (o c) (s c)) enc (encList encFVec) :=
  lSpanL_polyTime.comp (g := fun c => (o c, s c)) (ho.prod hs)

@[fun_prop]
theorem uSpanL_polyTime' {o : γ → FlagOut} {s : γ → ℕ}
    (ho : ComputableInPolyTime o enc encFlagOut) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => uSpanL (o c) (s c)) enc (encList encFVec) :=
  uSpanL_polyTime.comp (g := fun c => (o c, s c)) (ho.prod hs)

@[fun_prop]
theorem spanEqL_polyTime' {p d : γ → ℕ} {l1 l2 : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (h1 : ComputableInPolyTime l1 enc (encList encFVec))
    (h2 : ComputableInPolyTime l2 enc (encList encFVec)) :
    ComputableInPolyTime (fun c => spanEqL (p c) (d c) (l1 c) (l2 c)) enc encBool :=
  spanEqL_polyTime.comp (g := fun c => ((p c, d c), l1 c, l2 c)) ((hp.prod hd).prod (h1.prod h2))

@[fun_prop]
theorem matOpsF_evalL_polyTime' {p d : γ → ℕ} {gs : γ → List FMat} {P : γ → SLP}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encFMat))
    (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun c => matOpsF.evalL (p c, d c) (gs c) (P c)) enc (encList encFMat) :=
  LCLinks.matOpsF_evalL_polyTime.comp (g := fun c => (((p c, d c), gs c), P c))
    (((hp.prod hd).prod hgs).prod hP)

/-! ### Orbits and transversals -/

section Orbits

@[fun_prop]
theorem bpt_polyTime' {J : γ → AltDomInst} {s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => bpt (J c) (s c)) enc encUnary := by
  unfold bpt
  polytime

variable {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
    (encPair (encOption (encPair encPermL encPermLs)) SLP.enc))
include htr

theorem trAns_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => trAns tr (J c) (r c) (s c)) enc
      (encPair (encOption (encPair encPermL encPermLs)) SLP.enc) :=
  htr.comp (g := fun c => (stabGrp (J c).base, bpt (J c) (r c), bpt (J c) (s c)))
    ((stabGrp_polyTime' (altBase_polyTime' hJ)).prod
      ((bpt_polyTime' hJ hr).prod (bpt_polyTime' hJ hs)))

theorem sameOrb_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => sameOrb tr (J c) (r c) (s c)) enc encBool :=
  optionIsSome ((fst _ _).comp (trAns_polyTime' htr hJ hr hs))

theorem trMat_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => trMat tr (J c) (r c) (s c)) enc encFMat := by
  have h2 := (snd _ _).comp (trAns_polyTime' htr hJ hr hs)
  unfold trMat
  polytime

theorem repOf_polyTime' {J : γ → AltDomInst} {s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => repOf tr (J c) (s c)) enc encUnary := by
  have h := sameOrb_polyTime' htr (hJ.comp (fst enc encUnary)) (snd _ _) (hs.comp (fst _ _))
  unfold repOf
  polytime

theorem basOfR_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => basOfR tr (J c) (r c) (s c)) enc (encList encFVec) := by
  have h := trMat_polyTime' htr (hJ.comp (fst enc encFVec)) (hr.comp (fst _ _))
    (hs.comp (fst _ _))
  have hb : ComputableInPolyTime (fun c => basL (J c).base.base.p (J c).base.base.d
      (J c).base.flag (r c)) enc (encList encFVec) := by polytime
  unfold basOfR
  exact mapWithInput (f := fun c v => mulVecF (J c).base.base.p (J c).base.base.d
    (trMat tr (J c) (r c) (s c)) v) hb (by polytime)

end Orbits

/-! ### Block images and two-basis block matrices -/

@[fun_prop]
theorem blkImgL_polyTime' {p d : γ → ℕ} {o : γ → FlagOut} {M : γ → FMat} {s : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ho : ComputableInPolyTime o enc encFlagOut) (hM : ComputableInPolyTime M enc encFMat)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => blkImgL (p c) (d c) (o c) (M c) (s c)) enc encUnary := by
  have hU : ComputableInPolyTime (fun c => uSpanL (o c) (s c)) enc (encList encFVec) := by
    polytime
  have hmap : ComputableInPolyTime (fun c => (uSpanL (o c) (s c)).map
      (fun v => mulVecF (p c) (d c) (M c) v)) enc (encList encFVec) :=
    mapWithInput (f := fun c v => mulVecF (p c) (d c) (M c) v) hU (by polytime)
  have htest : ComputableInPolyTime (fun q : γ × ℕ =>
      spanEqL (p q.1) (d q.1) (uSpanL (o q.1) q.2)
      ((uSpanL (o q.1) (s q.1)).map (fun v => mulVecF (p q.1) (d q.1) (M q.1) v)))
      (encPair enc encUnary) encBool :=
    spanEqL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _))
      (uSpanL_polyTime' (ho.comp (fst _ _)) (snd _ _)) (hmap.comp (fst _ _))
  unfold blkImgL
  exact optionGetDWithInput (findWithInput (test := fun c s' => spanEqL (p c) (d c)
    (uSpanL (o c) s') ((uSpanL (o c) (s c)).map (fun v => mulVecF (p c) (d c) (M c) v)))
    (range.comp (flagT_polyTime' ho)) htest) (const 0)

@[fun_prop]
theorem imgB_polyTime' {J : γ → AltDomInst} {M : γ → FMat} {s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hM : ComputableInPolyTime M enc encFMat)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => imgB (J c) (M c) (s c)) enc encUnary := by
  unfold imgB
  polytime

@[fun_prop]
theorem blkMat2_polyTime' {p d : γ → ℕ} {b1 b2 Lsp : γ → List FVec} {M : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (h1 : ComputableInPolyTime b1 enc (encList encFVec))
    (h2 : ComputableInPolyTime b2 enc (encList encFVec))
    (hL : ComputableInPolyTime Lsp enc (encList encFVec))
    (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun c => blkMat2 (p c) (d c) (b1 c) (b2 c) (Lsp c) (M c)) enc
      encFMat := by
  unfold blkMat2
  polytime

theorem locGens_polyTime' {J : γ → AltDomInst} {r : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => locGens (J c) (r c)) enc (encList encFMat) := by
  have hl : ComputableInPolyTime (fun c => (J c).comp.1) enc (encList LC.encLocalOut) :=
    (fst _ _).comp (altComp_polyTime' hJ)
  have ho : ComputableInPolyTime (fun c => (J c).comp.1.getD (r c) none) enc LC.encLocalOut :=
    listGetDWithInput hl hr none
  unfold locGens
  exact optionGetDWithInput (optionMapWithInput (f := fun _ q => q.1) ho
    ((fst _ _).comp (snd _ _))) (const [])

theorem homogMk_polyTime' {M : γ → MatGrpInst} {S : γ → List FMat}
    (hM : ComputableInPolyTime M enc MatGrpInst.enc)
    (hS : ComputableInPolyTime S enc (encList encFMat)) :
    ComputableInPolyTime (fun c => (⟨M c, S c⟩ : HomogInst)) enc HomogInst.enc := by
  have h : ComputableInPolyTime HomogInst.equivTuple.symm (encPair MatGrpInst.enc
      (encList encFMat)) HomogInst.enc :=
    of_eq fun _ => by rw [HomogInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun c => (M c, S c)) (hM.prod hS)

theorem matGrpMk_polyTime' {p d b : γ → ℕ} {gs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encFMat))
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => (⟨p c, d c, gs c, b c⟩ : MatGrpInst)) enc MatGrpInst.enc := by
  have h : ComputableInPolyTime MatGrpInst.equivTuple.symm MatGrpInst.encTuple MatGrpInst.enc :=
    of_eq fun _ => by rw [MatGrpInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun c => (p c, d c, gs c, b c)) (hp.prod (hd.prod (hgs.prod hb)))

@[fun_prop]
theorem ambMat_polyTime' {p d n N : γ → ℕ} {bas : γ → List FVec} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hbas : ComputableInPolyTime bas enc (encList encFVec))
    (hn : ComputableInPolyTime n enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) :
    ComputableInPolyTime (fun c => ambMat (p c) (d c) (bas c) (n c) (N c) (E c)) enc
      encFMat := by
  unfold ambMat
  polytime

/-! ### The assembled matrices: offsets and owners -/

theorem szA_eq (alt : List (Option AltBlockOut)) (s : ℕ) :
    szA alt s = (alt.getD s none).elim 0 (fun b => b.1 * b.2.1) := by
  unfold szA
  cases alt.getD s none <;> rfl

theorem aA_eq (alt : List (Option AltBlockOut)) (s : ℕ) :
    aA alt s = (alt.getD s none).elim 0 (fun b => b.1) := by
  unfold aA
  cases alt.getD s none <;> rfl

theorem mA_eq (alt : List (Option AltBlockOut)) (s : ℕ) :
    mA alt s = (alt.getD s none).elim 0 (fun b => b.2.1) := by
  unfold mA
  cases alt.getD s none <;> rfl

theorem foldl_add_eq (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc s' => acc + f s') a =
      a + (l.map fun s' => List.range (f s')).flatten.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.flatten_cons, List.length_append,
      List.length_range]
    omega

theorem offA_eq' (alt : List (Option AltBlockOut)) (s : ℕ) :
    offA alt s = ((List.range s).map fun s' => List.range (szA alt s')).flatten.length := by
  unfold offA
  rw [foldl_add_eq, Nat.zero_add]

@[fun_prop]
theorem szA_polyTime' {alt : γ → List (Option AltBlockOut)} {s : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => szA (alt c) (s c)) enc encUnary := by
  simp only [szA_eq]
  exact optionElimWithInput (encC := encUnary) (body := fun _ b => b.1 * b.2.1)
    (listGetDWithInput halt hs none) (const 0) (by polytime)

@[fun_prop]
theorem aA_polyTime' {alt : γ → List (Option AltBlockOut)} {s : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => aA (alt c) (s c)) enc encUnary := by
  simp only [aA_eq]
  exact optionElimWithInput (encC := encUnary) (body := fun _ b => b.1)
    (listGetDWithInput halt hs none) (const 0) (by polytime)

@[fun_prop]
theorem mA_polyTime' {alt : γ → List (Option AltBlockOut)} {s : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => mA (alt c) (s c)) enc encUnary := by
  simp only [mA_eq]
  exact optionElimWithInput (encC := encUnary) (body := fun _ b => b.2.1)
    (listGetDWithInput halt hs none) (const 0) (by polytime)

@[fun_prop]
theorem offA_polyTime' {alt : γ → List (Option AltBlockOut)} {s : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => offA (alt c) (s c)) enc encUnary := by
  simp only [offA_eq']
  have h : ComputableInPolyTime (fun q : γ × ℕ => List.range (szA (alt q.1) q.2))
      (encPair enc encUnary) (encList encUnary) :=
    range.comp (szA_polyTime' (halt.comp (fst _ _)) (snd _ _))
  exact (length_list _).comp ((flatten encUnary).comp
    (mapWithInput (f := fun c s' => List.range (szA (alt c) s')) (range.comp hs) h))

@[fun_prop]
theorem fixPerm_polyTime' {a : γ → ℕ} {l : γ → List ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun c => fixPerm (a c) (l c)) enc (encList encUnary) := by
  unfold fixPerm
  polytime

@[fun_prop]
theorem inBlk_polyTime' {alt : γ → List (Option AltBlockOut)} {s i : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hs : ComputableInPolyTime s enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => inBlk (alt c) (s c) (i c)) enc encBool := by
  unfold inBlk
  polytime

@[fun_prop]
theorem ownerA_polyTime' {alt : γ → List (Option AltBlockOut)} {t i : γ → ℕ}
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (ht : ComputableInPolyTime t enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun c => ownerA (alt c) (t c) (i c)) enc (encOption encUnary) := by
  unfold ownerA
  exact findWithInput (test := fun c s => inBlk (alt c) s (i c)) (range.comp ht)
    (inBlk_polyTime' (halt.comp (fst _ _)) (snd _ _) (hi.comp (fst _ _)))

theorem entryL_eq (p : ℕ) (alt : List (Option AltBlockOut)) (t : ℕ) (τ : ℕ → ℕ)
    (pis : ℕ → List ℕ) (mus : ℕ → FMat) (i i' : ℕ) :
    entryL p alt t τ pis mus i i' = (ownerA alt t i').elim [0] (fun s =>
      if (inBlk alt (τ s) i && ((i - offA alt (τ s)) / mA alt s ==
          (fixPerm (aA alt s) (pis s)).getD ((i' - offA alt s) / mA alt s) 0)) then
        [velt ((mus s).getD ((i - offA alt (τ s)) % mA alt s) []) ((i' - offA alt s) % mA alt s)
          % max p 1]
      else [0]) := by
  unfold entryL
  cases ownerA alt t i' with
  | none => rfl
  | some s =>
    simp only [Option.elim, Bool.and_eq_true, beq_iff_eq]

@[fun_prop]
theorem entryL_polyTime' {p : γ → ℕ} {alt : γ → List (Option AltBlockOut)} {t : γ → ℕ}
    {τ : γ → ℕ → ℕ} {pis : γ → ℕ → List ℕ} {mus : γ → ℕ → FMat} {i i' : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (ht : ComputableInPolyTime t enc encUnary)
    (hτ : ComputableInPolyTime (fun q : γ × ℕ => τ q.1 q.2) (encPair enc encUnary) encUnary)
    (hpis : ComputableInPolyTime (fun q : γ × ℕ => pis q.1 q.2) (encPair enc encUnary)
      (encList encUnary))
    (hmus : ComputableInPolyTime (fun q : γ × ℕ => mus q.1 q.2) (encPair enc encUnary) encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hi' : ComputableInPolyTime i' enc encUnary) :
    ComputableInPolyTime
      (fun c => entryL (p c) (alt c) (t c) (τ c) (pis c) (mus c) (i c) (i' c))
      enc QTMTInst.encElt := by
  simp only [entryL_eq]
  have halt' : ComputableInPolyTime (fun q : γ × ℕ => alt q.1) (encPair enc encUnary)
      (encList (encOption encAltBlockOut)) := halt.comp (fst _ _)
  have hp' : ComputableInPolyTime (fun q : γ × ℕ => p q.1) (encPair enc encUnary) encUnary :=
    hp.comp (fst _ _)
  have hi1 : ComputableInPolyTime (fun q : γ × ℕ => i q.1) (encPair enc encUnary) encUnary :=
    hi.comp (fst _ _)
  have hi2 : ComputableInPolyTime (fun q : γ × ℕ => i' q.1) (encPair enc encUnary) encUnary :=
    hi'.comp (fst _ _)
  have hs : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair enc encUnary) encUnary :=
    snd _ _
  have hoτ := offA_polyTime' halt' hτ
  have hos := offA_polyTime' halt' hs
  have hm := mA_polyTime' halt' hs
  have ha := aA_polyTime' halt' hs
  have hc : ComputableInPolyTime (fun q : γ × ℕ => inBlk (alt q.1) (τ q.1 q.2) (i q.1) &&
      ((i q.1 - offA (alt q.1) (τ q.1 q.2)) / mA (alt q.1) q.2 ==
        (fixPerm (aA (alt q.1) q.2) (pis q.1 q.2)).getD
          ((i' q.1 - offA (alt q.1) q.2) / mA (alt q.1) q.2) 0))
      (encPair enc encUnary) encBool := by
    polytime
  have hv : ComputableInPolyTime (fun q : γ × ℕ =>
      [velt ((mus q.1 q.2).getD ((i q.1 - offA (alt q.1) (τ q.1 q.2)) % mA (alt q.1) q.2) [])
        ((i' q.1 - offA (alt q.1) q.2) % mA (alt q.1) q.2) % max (p q.1) 1])
      (encPair enc encUnary) QTMTInst.encElt := by
    polytime
  exact optionElimWithInput (encC := QTMTInst.encElt) (body := fun c s =>
      if (inBlk (alt c) (τ c s) (i c) && ((i c - offA (alt c) (τ c s)) / mA (alt c) s ==
          (fixPerm (aA (alt c) s) (pis c s)).getD ((i' c - offA (alt c) s) / mA (alt c) s) 0))
      then
        [velt ((mus c s).getD ((i c - offA (alt c) (τ c s)) % mA (alt c) s) [])
          ((i' c - offA (alt c) s) % mA (alt c) s) % max (p c) 1]
      else [0]) (ownerA_polyTime' halt ht hi') (const [0]) (ite hc hv (const [0]))

theorem rMatL_polyTime' {p : γ → ℕ} {alt : γ → List (Option AltBlockOut)} {t T : γ → ℕ}
    {τ : γ → ℕ → ℕ} {pis : γ → ℕ → List ℕ} {mus : γ → ℕ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (ht : ComputableInPolyTime t enc encUnary) (hT : ComputableInPolyTime T enc encUnary)
    (hτ : ComputableInPolyTime (fun q : γ × ℕ => τ q.1 q.2) (encPair enc encUnary) encUnary)
    (hpis : ComputableInPolyTime (fun q : γ × ℕ => pis q.1 q.2) (encPair enc encUnary)
      (encList encUnary))
    (hmus : ComputableInPolyTime (fun q : γ × ℕ => mus q.1 q.2) (encPair enc encUnary) encFMat) :
    ComputableInPolyTime (fun c => rMatL (p c) (alt c) (t c) (T c) (τ c) (pis c) (mus c)) enc
      encFMat := by
  -- the context `((c, i), i')`
  have hc : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.1) (encPair (encPair enc encUnary)
      encUnary) enc := (fst _ _).comp (fst _ _)
  have hc' : ComputableInPolyTime (fun q : ((γ × ℕ) × ℕ) × ℕ => (q.1.1.1, q.2))
      (encPair (encPair (encPair enc encUnary) encUnary) encUnary) (encPair enc encUnary) :=
    ((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _)
  have hent : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      entryL (p q.1.1) (alt q.1.1) (t q.1.1) (τ q.1.1) (pis q.1.1) (mus q.1.1) q.1.2 q.2)
      (encPair (encPair enc encUnary) encUnary) QTMTInst.encElt :=
    entryL_polyTime' (τ := fun (q : (γ × ℕ) × ℕ) (s : ℕ) => τ q.1.1 s)
      (pis := fun (q : (γ × ℕ) × ℕ) (s : ℕ) => pis q.1.1 s)
      (mus := fun (q : (γ × ℕ) × ℕ) (s : ℕ) => mus q.1.1 s) (hp.comp hc) (halt.comp hc)
      (ht.comp hc) (hτ.comp hc') (hpis.comp hc') (hmus.comp hc') ((snd _ _).comp (fst _ _))
      (snd _ _)
  have hl : ComputableInPolyTime (fun q : γ × ℕ => List.range (T q.1)) (encPair enc encUnary)
      (encList encUnary) := range.comp (hT.comp (fst _ _))
  have hrow := mapWithInput (f := fun (q : γ × ℕ) (i' : ℕ) => entryL (p q.1) (alt q.1) (t q.1)
    (τ q.1) (pis q.1) (mus q.1) q.2 i') hl hent
  have hl2 : ComputableInPolyTime (fun c => List.range (T c)) enc (encList encUnary) :=
    range.comp hT
  have := mapWithInput (f := fun (c : γ) (i : ℕ) => (List.range (T c)).map fun i' =>
      entryL (p c) (alt c) (t c) (τ c) (pis c) (mus c) i i') hl2 hrow
  exact this

/-! ### The realisation of a representative -/

section Real

variable {ba : LargeCompInst × ℕ → LC.BlockOut}
  (hba : ComputableInPolyTime ba (encPair LargeCompInst.enc encUnary) LC.encBlockOut)
  {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
    (encPair (encOption (encPair encPermL encPermLs)) SLP.enc))

include hba in
theorem lifts_polyTime' {J : γ → AltDomInst} {s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => (ba ((J c).base, s c)).2.1) enc (encList encFMat) :=
  (fst _ _).comp ((snd _ _).comp (hba.comp (g := fun c => ((J c).base, s c))
    ((altBase_polyTime' hJ).prod hs)))

include hba htr

theorem chunk_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => chunk ba tr (J c) (r c) (s c)) enc (encList encFMat) := by
  have hso := sameOrb_polyTime' htr hJ hr hs
  have hJ' := hJ.comp (fst enc encFMat)
  have hr' := hr.comp (fst enc encFMat)
  have hs' := hs.comp (fst enc encFMat)
  have hb1 := basOfR_polyTime' htr hJ' hr' hs'
  have hb2 := basOfR_polyTime' htr hJ' hr' (imgB_polyTime' hJ' (snd _ _) hs')
  have h1 : ComputableInPolyTime (fun c => (ba ((J c).base, s c)).2.1.map (fun M =>
      blkMat2 (J c).base.base.p (J c).base.base.d (basOfR tr (J c) (r c) (s c))
        (basOfR tr (J c) (r c) (s c)) (lSpanL (J c).base.flag (s c)) M)) enc
      (encList encFMat) :=
    mapWithInput (f := fun c M => blkMat2 (J c).base.base.p (J c).base.base.d
        (basOfR tr (J c) (r c) (s c)) (basOfR tr (J c) (r c) (s c))
        (lSpanL (J c).base.flag (s c)) M) (lifts_polyTime' hba hJ hs) (by polytime)
  have hg : ComputableInPolyTime (fun c => (J c).base.base.gens) enc (encList encFMat) := by
    polytime
  have h2 : ComputableInPolyTime (fun c => (J c).base.base.gens.map (fun M =>
      blkMat2 (J c).base.base.p (J c).base.base.d (basOfR tr (J c) (r c) (s c))
        (basOfR tr (J c) (r c) (imgB (J c) M (s c)))
        (lSpanL (J c).base.flag (imgB (J c) M (s c))) M)) enc (encList encFMat) :=
    mapWithInput (f := fun c M => blkMat2 (J c).base.base.p (J c).base.base.d
        (basOfR tr (J c) (r c) (s c)) (basOfR tr (J c) (r c) (imgB (J c) M (s c)))
        (lSpanL (J c).base.flag (imgB (J c) M (s c))) M) hg (by polytime)
  unfold chunk
  exact ite hso ((listAppend encFMat).comp (h1.prod h2)) (const [])

theorem realGens_polyTime' {J : γ → AltDomInst} {r : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => realGens ba tr (J c) (r c)) enc (encList encFMat) := by
  have h := chunk_polyTime' hba htr (hJ.comp (fst enc encUnary)) (hr.comp (fst _ _)) (snd _ _)
  have ht : ComputableInPolyTime (fun c => List.range (FlagOut.t (J c).base.flag)) enc
      (encList encUnary) := by polytime
  unfold realGens
  exact (flatten encFMat).comp (mapWithInput (f := fun c s => chunk ba tr (J c) (r c) s) ht h)

theorem chunkOff_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => chunkOff ba tr (J c) (r c) (s c)) enc encUnary := by
  have h := chunk_polyTime' hba htr (hJ.comp (fst enc encUnary)) (hr.comp (fst _ _)) (snd _ _)
  have ht : ComputableInPolyTime (fun c => List.range (s c)) enc (encList encUnary) :=
    range.comp hs
  unfold chunkOff
  exact (length_list _).comp ((flatten encFMat).comp
    (mapWithInput (f := fun c s => chunk ba tr (J c) (r c) s) ht h))

theorem realInst_polyTime' {J : γ → AltDomInst} {r : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => realInst ba tr (J c) (r c)) enc HomogInst.enc := by
  have hJ' := hJ.comp (fst enc encFMat)
  have hr' := hr.comp (fst enc encFMat)
  have hb := basOfR_polyTime' htr hJ' hr' hr'
  have hmap : ComputableInPolyTime (fun c => (locGens (J c) (r c)).map
      (fun M => blkMat2 (J c).base.base.p (J c).base.base.d (basOfR tr (J c) (r c) (r c))
        (basOfR tr (J c) (r c) (r c)) (lSpanL (J c).base.flag (r c)) M)) enc (encList encFMat) :=
    mapWithInput (f := fun c M => blkMat2 (J c).base.base.p (J c).base.base.d
        (basOfR tr (J c) (r c) (r c)) (basOfR tr (J c) (r c) (r c))
        (lSpanL (J c).base.flag (r c)) M) (locGens_polyTime' hJ hr) (by polytime)
  have hn : ComputableInPolyTime (fun c => (basL (J c).base.base.p (J c).base.base.d
      (J c).base.flag (r c)).length) enc encUnary := by polytime
  have hM := matGrpMk_polyTime' (p := fun c => (J c).base.base.p)
    (b := fun c => (J c).base.base.budget)
    (by polytime) hn (realGens_polyTime' hba htr hJ hr) (by polytime)
  unfold realInst
  exact homogMk_polyTime' hM hmap

end Real

/-! ### Block data -/

section Data

variable {ba : LargeCompInst × ℕ → LC.BlockOut}
  (hba : ComputableInPolyTime ba (encPair LargeCompInst.enc encUnary) LC.encBlockOut)
  {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  (htr : ComputableInPolyTime tr (encPair PermGrp.enc (encPair encUnary encUnary))
    (encPair (encOption (encPair encPermL encPermLs)) SLP.enc))
  {rz : AltRealInst → AltRealOut} (hrz : ComputableInPolyTime rz HomogInst.enc encAltRealOut)

include hba htr hrz

theorem rzReal_polyTime' {J : γ → AltDomInst} {r : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => rz (realInst ba tr (J c) (r c))) enc encAltRealOut :=
  hrz.comp (realInst_polyTime' hba htr hJ hr)

theorem blockOutR_polyTime' {J : γ → AltDomInst} {r s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => blockOutR ba tr rz (J c) (r c) (s c)) enc encAltBlockOut := by
  have ho := rzReal_polyTime' hba htr hrz hJ hr
  have h1 : ComputableInPolyTime (fun c => (rz (realInst ba tr (J c) (r c))).1) enc encUnary :=
    (fst _ _).comp ho
  have h2 : ComputableInPolyTime (fun c => (rz (realInst ba tr (J c) (r c))).2.1) enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ho)
  have h4 : ComputableInPolyTime (fun c => (rz (realInst ba tr (J c) (r c))).2.2.2.1) enc
      encFMat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho)))
  have h5 : ComputableInPolyTime (fun c => (rz (realInst ba tr (J c) (r c))).2.2.2.2.1) enc
      (encList (encList encUnary)) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))
  have h6 : ComputableInPolyTime (fun c => (rz (realInst ba tr (J c) (r c))).2.2.2.2.2) enc
      (encList encFMat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))
  have hb := basOfR_polyTime' htr hJ hr hs
  have hl := lifts_polyTime' hba hJ hs
  have hoff := chunkOff_polyTime' hba htr hJ hr hs
  have hamb : ComputableInPolyTime (fun c => ambMat (J c).base.base.p (J c).base.base.d
      (basOfR tr (J c) (r c) (s c))
      (basL (J c).base.base.p (J c).base.base.d (J c).base.flag (r c)).length
      ((rz (realInst ba tr (J c) (r c))).1 * (rz (realInst ba tr (J c) (r c))).2.1)
      (rz (realInst ba tr (J c) (r c))).2.2.2.1) enc encFMat :=
    ambMat_polyTime' (by polytime) (by polytime) hb (by polytime)
      ((by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * q.2)
        (encPair encUnary encUnary) encUnary).comp
        (g := fun c => ((rz (realInst ba tr (J c) (r c))).1,
          (rz (realInst ba tr (J c) (r c))).2.1)) (h1.prod h2)) h4
  unfold blockOutR
  dsimp only
  exact h1.prod (h2.prod (hamb.prod (hl.prod
    ((listTakeWithInput (listDropWithInput h5 hoff) ((length_list _).comp hl)).prod
      (listTakeWithInput (listDropWithInput h6 hoff) ((length_list _).comp hl))))))

theorem altList_polyTime' {J : γ → AltDomInst} {bits : γ → List Bool}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hbits : ComputableInPolyTime bits enc (encList encBool)) :
    ComputableInPolyTime (fun c => altList ba tr rz (J c) (bits c)) enc
      (encList (encOption encAltBlockOut)) := by
  have hJ' := hJ.comp (fst enc encUnary)
  have hrep := repOf_polyTime' htr hJ' (snd _ _)
  have hblk := blockOutR_polyTime' hba htr hrz hJ' hrep (snd _ _)
  have hbit : ComputableInPolyTime (fun q : γ × ℕ => (bits q.1).getD q.2 false)
      (encPair enc encUnary) encBool := listGetDWithInput (hbits.comp (fst _ _)) (snd _ _) false
  have ht : ComputableInPolyTime (fun c => List.range (FlagOut.t (J c).base.flag)) enc
      (encList encUnary) := by polytime
  unfold altList
  exact mapWithInput (f := fun c s => if (bits c).getD s false then
      some (blockOutR ba tr rz (J c) (repOf tr (J c) s) s) else none) ht
    (ite hbit ((optionSome _).comp hblk) (const none))

omit hrz in
theorem cIdx_polyTime' {J : γ → AltDomInst} {r s j : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => cIdx ba tr (J c) (r c) (s c) (j c)) enc encUnary := by
  have h1 := chunkOff_polyTime' hba htr hJ hr hs
  have h2 := (length_list _).comp (lifts_polyTime' hba hJ hs)
  unfold cIdx
  exact addU_polyTime' (addU_polyTime' h1 h2) hj

theorem piC_polyTime' {J : γ → AltDomInst} {j s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hj : ComputableInPolyTime j enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => piC ba tr rz (J c) (j c) (s c)) enc (encList encUnary) := by
  have hrep := repOf_polyTime' htr hJ hs
  have ho := rzReal_polyTime' hba htr hrz hJ hrep
  have h5 : ComputableInPolyTime (fun c =>
      (rz (realInst ba tr (J c) (repOf tr (J c) (s c)))).2.2.2.2.1) enc
      (encList (encList encUnary)) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))
  have hi := cIdx_polyTime' hba htr hJ hrep hs hj
  unfold piC
  exact listGetDWithInput h5 hi []

theorem muC_polyTime' {J : γ → AltDomInst} {j s : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc) (hj : ComputableInPolyTime j enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => muC ba tr rz (J c) (j c) (s c)) enc encFMat := by
  have hrep := repOf_polyTime' htr hJ hs
  have ho := rzReal_polyTime' hba htr hrz hJ hrep
  have h2 : ComputableInPolyTime (fun c =>
      (rz (realInst ba tr (J c) (repOf tr (J c) (s c)))).2.1) enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ho)
  have h6 : ComputableInPolyTime (fun c =>
      (rz (realInst ba tr (J c) (repOf tr (J c) (s c)))).2.2.2.2.2) enc (encList encFMat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ho))))
  have hi := cIdx_polyTime' hba htr hJ hrep hs hj
  have hlt : ComputableInPolyTime (fun c =>
      decide (cIdx ba tr (J c) (repOf tr (J c) (s c)) (s c) (j c) <
        (rz (realInst ba tr (J c) (repOf tr (J c) (s c)))).2.2.2.2.2.length)) enc
      encBool :=
    unary_lt' hi ((length_list _).comp h6)
  unfold muC
  exact ite_decide hlt (listGetDWithInput h6 hi []) (idMatL_polyTime' h2)

theorem genMat_polyTime' {J : γ → AltDomInst} {alt : γ → List (Option AltBlockOut)}
    {j : γ → ℕ}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (halt : ComputableInPolyTime alt enc (encList (encOption encAltBlockOut)))
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => genMat ba tr rz (J c) (alt c) (j c)) enc encFMat := by
  have hJ' := hJ.comp (fst enc encUnary)
  have hj' := hj.comp (fst enc encUnary)
  have hτ : ComputableInPolyTime (fun q : γ × ℕ => imgB (J q.1) ((J q.1).base.base.gens.getD
      (j q.1) []) q.2) (encPair enc encUnary) encUnary := by
    have hg : ComputableInPolyTime (fun q : γ × ℕ => (J q.1).base.base.gens.getD (j q.1) [])
        (encPair enc encUnary) encFMat := listGetDWithInput (by polytime) hj' []
    exact imgB_polyTime' hJ' hg (snd _ _)
  have hpis := piC_polyTime' hba htr hrz hJ' hj' (snd _ _)
  have hmus := muC_polyTime' hba htr hrz hJ' hj' (snd _ _)
  have hT : ComputableInPolyTime (fun c => offA (alt c) (alt c).length) enc encUnary :=
    offA_polyTime' halt ((length_list _).comp halt)
  unfold genMat
  exact rMatL_polyTime'
    (τ := fun (c : γ) (s : ℕ) => imgB (J c) ((J c).base.base.gens.getD (j c) []) s)
    (pis := fun (c : γ) (s : ℕ) => piC ba tr rz (J c) (j c) s)
    (mus := fun (c : γ) (s : ℕ) => muC ba tr rz (J c) (j c) s) (by polytime) halt (by polytime)
    hT hτ hpis hmus

end Data

end Compositional

end GroupIso.W5AltDom
