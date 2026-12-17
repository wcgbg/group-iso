import GroupIso.Deg2.R1.PT3

/-!
# Step R1: polynomial time of the call of the single grade and of `findR1`

The call of the single grade `gradeCall` (`gradeCall_pt`) and the algorithm `findR1` of step
R1(a)–(b) (`findR1_pt`, `rewrite:step-flag`) run in polynomial time. The grade functions of
`Deg2/R1/Defs.lean` agree with their versions on the grade data (`gMods_eq`, `gSrc_eq`, …), and the
instance of the grade is assembled through the tuple form of instances (`gTup`).
-/

namespace GroupIso.Deg2.R1.PT

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg
  GroupIso.Deg2.Alg3.CPT Turing.MultiTapeTM ComputableInPolyTime

/-! ### The grade functions on the grade data -/

section Eq

variable (g : CallSt) (lv : List (List ℕ)) (θ : ℕ)

theorem compAt_eq : compAt g θ = compAtX (gdOf g lv θ) := rfl

theorem gComp_eq : gComp g θ = gCompX (gdOf g lv θ) := rfl

theorem gDigits_eq : gDigits g θ = gDigitsX (gdOf g lv θ) := rfl

theorem gKey_eq (t : ℕ) : gKey g θ t = gKeyX (gdOf g lv θ) t := by
  unfold gKey gKeyX revL
  rw [← Bool.cond_eq_ite]
  rfl

theorem gMods_eq : gMods g θ = gModsX (gdOf g lv θ) := by
  have e : gKey g θ = gKeyX (gdOf g lv θ) := funext (gKey_eq g lv θ)
  unfold gMods gModsX newKeyX gLen
  simp only [e, beq_eq_keyEqN]
  rfl

theorem headD_filter {α : Type} (l : List α) (P : α → Bool) (d : α) :
    (l.find? P).getD d = (l.filter P).headD d := by
  rw [find?_eq_head?_filter]
  cases l.filter P <;> rfl

theorem gIdx_eq (key : ℕ × ℕ) : gIdx g θ key = gIdxX (gdOf g lv θ) key := by
  unfold gIdx gIdxX
  rw [headD_filter, gMods_eq g lv θ]
  simp only [beq_eq_keyEqN]

theorem gDims_eq : gDims g lv θ = gDimsX (gdOf g lv θ) := by
  unfold gDims gDimsX
  rw [gMods_eq g lv θ]
  rfl

theorem gReps_eq : gReps g lv θ = gRepsX (gdOf g lv θ) (QTMTInst.equivTuple g.1).2.2.2.2.1 := by
  unfold gReps gRepsX gRowX
  rw [gMods_eq g lv θ]
  rfl

theorem gShape_eq : FpA.shapeT (gShape g θ) = gShapeTX (gdOf g lv θ) := by
  unfold gShape gShapeTX FpA.shapeT gFac
  simp only [List.map_cons, List.map_nil, List.map_map, gKey_eq g lv θ, gIdx_eq g lv θ]
  rfl

theorem gFacD_eq : gFacD g lv θ = gFacDX (gdOf g lv θ) := by
  funext t
  unfold gFacD gFacDX
  rw [gKey_eq g lv θ]
  rfl

theorem gDimC_eq (cap : ℕ) : gDimC g lv θ cap = gDimCX (gdOf g lv θ) cap := by
  unfold gDimC gDimCX facDsX LPT.capMulStep
  rw [gFacD_eq g lv θ]
  simp only [List.foldl_map]
  rfl

theorem gSrc_eq : gSrc g lv θ = gSrcX (gdOf g lv θ) := by
  unfold gSrc gSrcX gSrcK facDsX
  rw [gDimC_eq g lv θ, gFacD_eq g lv θ]
  rfl

end Eq

/-! ### The grade data and the instance of the grade -/

/-- The inputs `(g, lv, θ)` of the grade. -/
noncomputable abbrev encG : CallSt × List (List ℕ) × ℕ ↪ List Bool :=
  encPair encCallSt (encPair (encList (encList encUnary)) encUnary)

theorem gdOf_pt : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => gdOf q.1 q.2.1 q.2.2)
    encG encGD := by
  have e : (fun q : CallSt × List (List ℕ) × ℕ => gdOf q.1 q.2.1 q.2.2) = fun q =>
      ((QTMTInst.equivTuple q.1.1).2.2.2.2.2.2.2.2.2.1.length, (QTMTInst.equivTuple q.1.1).2.2.2.1,
        q.2.1, (QTMTInst.equivTuple q.1.1).2.2.2.2.2.1, q.2.2) := by
    funext q
    obtain ⟨⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩, lv, θ⟩ := q
    rfl
  rw [e]
  have h : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => QTMTInst.equivTuple q.1.1)
      encG encQT := tupleC_polyTime.comp (fst _ _)
  polytime

/-- The tuple of the restriction of the call to `Z_{θ+1}`. -/
def cTup (q : CallSt × List (List ℕ) × ℕ) : QTMTInst.Tuple :=
  QTMTInst.equivTuple (corrCall q.1 (outOf (kaps q.1 q.2.1) (q.2.2 + 1))).1

theorem cTup_pt : ComputableInPolyTime cTup encG encQT := by
  have hk : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => kaps q.1 q.2.1) encG
      (encList encUnary) :=
    kaps_pt.comp (g := fun q : CallSt × List (List ℕ) × ℕ => (q.1, q.2.1)) (by polytime)
  have hc : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ =>
      corrCall q.1 (outOf (kaps q.1 q.2.1) (q.2.2 + 1))) encG encCallSt := by
    exact corrCall_pt.comp (g := fun q : CallSt × List (List ℕ) × ℕ =>
      (q.1, outOf (kaps q.1 q.2.1) (q.2.2 + 1))) ((fst _ _).prod (outOf_pt' hk (by polytime)))
  unfold cTup
  exact tupleC_polyTime.comp hc

/-- The tuple form of the instance of the grade (before taking bases of `N` and `P`). -/
def gTup (q : CallSt × List (List ℕ) × ℕ) : QTMTInst.Tuple :=
  ((cTup q).1, (cTup q).2.1, (cTup q).2.2.1, gDimsX (gdOf q.1 q.2.1 q.2.2),
    gRepsX (gdOf q.1 q.2.1 q.2.2) (QTMTInst.equivTuple q.1.1).2.2.2.2.1,
    gShapeTX (gdOf q.1 q.2.1 q.2.2),
    LPT.selVs (gSrcX (gdOf q.1 q.2.1 q.2.2)) (cTup q).2.2.2.2.2.2.1,
    LPT.selVs (gSrcX (gdOf q.1 q.2.1 q.2.2)) (cTup q).2.2.2.2.2.2.2.1,
    LPT.selVs (gSrcX (gdOf q.1 q.2.1 q.2.2)) (cTup q).2.2.2.2.2.2.2.2.1,
    selV (gSrcX (gdOf q.1 q.2.1 q.2.2)) (cTup q).2.2.2.2.2.2.2.2.2.1,
    selV (gSrcX (gdOf q.1 q.2.1 q.2.2)) (cTup q).2.2.2.2.2.2.2.2.2.2.1,
    (cTup q).2.2.2.2.2.2.2.2.2.2.2)

theorem gTup_pt : ComputableInPolyTime gTup encG encQT := by
  have h1 := cTup_pt
  have h2 := gdOf_pt
  have h3 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => QTMTInst.equivTuple q.1.1)
      encG encQT := tupleC_polyTime.comp (fst _ _)
  have h4 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ =>
      gRepsX (gdOf q.1 q.2.1 q.2.2) (QTMTInst.equivTuple q.1.1).2.2.2.2.1) encG
      (encList (encList QTMTInst.encFMat)) :=
    gRepsX_pt.comp (g := fun q : CallSt × List (List ℕ) × ℕ =>
      (gdOf q.1 q.2.1 q.2.2, (QTMTInst.equivTuple q.1.1).2.2.2.2.1)) (h2.prod (by clear h1 h2; polytime))
  have h5 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => gDimsX (gdOf q.1 q.2.1 q.2.2))
      encG (encList encUnary) := gDimsX_pt.comp h2
  have h6 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ =>
      gShapeTX (gdOf q.1 q.2.1 q.2.2)) encG (encList (encList encFT)) := gShapeTX_pt.comp h2
  have h7 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ => gSrcX (gdOf q.1 q.2.1 q.2.2))
      encG (encList encUnary) := gSrcX_pt.comp h2
  clear h2 h3
  unfold gTup
  polytime

theorem gInst_eq (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) :
    gInst g lv θ = QTMTInst.equivTuple.symm (LPT.basTupT (gTup (g, lv, θ))) := by
  apply QTMTInst.equivTuple.injective
  rw [Equiv.apply_symm_apply]
  simp only [gTup, ← gDims_eq g lv θ, ← gReps_eq g lv θ, ← gShape_eq g lv θ, ← gSrc_eq g lv θ]
  rfl

theorem gInstB_pt : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ =>
    QTMTInst.equivTuple.symm (LPT.basTupT (gTup q))) encG QTMTInst.enc :=
  qtmtOfTuple_polyTime.comp (LPT.basTupT_pt.comp gTup_pt)

/-! ### The bookkeeping and the call of the grade -/

/-- The bookkeeping of the grade on the grade data. -/
def gBookX (q : CallSt × List (List ℕ) × ℕ) : Book :=
  ((gModsX (gdOf q.1 q.2.1 q.2.2)).map (fun key => q.1.2.1.getD key.1 0),
    (gModsX (gdOf q.1 q.2.1 q.2.2)).map (fun key => q.1.2.2.1.getD key.1 []),
    (gModsX (gdOf q.1 q.2.1 q.2.2)).map (fun key => q.1.2.2.2.1.getD key.1 0),
    [q.1.2.2.2.2.1.getD (compAtX (gdOf q.1 q.2.1 q.2.2)).1 []], 0, origDim q.1)

theorem gBook0_eq (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) : gBook0 g θ = gBookX (g, lv, θ) := by
  unfold gBook0 gBookX
  rw [gMods_eq g lv θ]
  rfl

theorem gBookX_pt : ComputableInPolyTime gBookX encG encBook := by
  have h := gdOf_pt
  unfold gBookX origDim
  polytime

theorem gradeCall_eq (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) (r : ℕ) :
    gradeCall g lv θ r = (QTMTInst.equivTuple.symm (LPT.basTupT (gTup (g, lv, θ))),
      ((gBookX (g, lv, θ)).1, (gBookX (g, lv, θ)).2.1, (gBookX (g, lv, θ)).2.2.1,
        (gBookX (g, lv, θ)).2.2.2.1,
        bnumC r (QTMTInst.equivTuple.symm (LPT.basTupT (gTup (g, lv, θ))), gBookX (g, lv, θ)),
        origDim g)) := by
  unfold gradeCall
  rw [gInst_eq, gBook0_eq g lv θ]

/-- **The call of the single grade runs in polynomial time.** -/
theorem gradeCall_pt (r : ℕ) : ComputableInPolyTime
    (fun q : CallSt × List (List ℕ) × ℕ => gradeCall q.1 q.2.1 q.2.2 r) encG encCallSt := by
  have e : (fun q : CallSt × List (List ℕ) × ℕ => gradeCall q.1 q.2.1 q.2.2 r) = fun q =>
      (QTMTInst.equivTuple.symm (LPT.basTupT (gTup q)),
        ((gBookX q).1, (gBookX q).2.1, (gBookX q).2.2.1, (gBookX q).2.2.2.1,
          bnumC r (QTMTInst.equivTuple.symm (LPT.basTupT (gTup q)), gBookX q), origDim q.1)) :=
    funext fun q => gradeCall_eq q.1 q.2.1 q.2.2 r
  rw [e]
  have h1 := gInstB_pt
  have h2 := gBookX_pt
  have h3 := LPT.bnumC_pt r
  have h4 : ComputableInPolyTime (fun q : CallSt × List (List ℕ) × ℕ =>
      bnumC r (QTMTInst.equivTuple.symm (LPT.basTupT (gTup q)), gBookX q)) encG encUnary :=
    h3.comp (g := fun q : CallSt × List (List ℕ) × ℕ =>
      (QTMTInst.equivTuple.symm (LPT.basTupT (gTup q)), gBookX q)) (h1.prod h2)
  clear h3
  unfold origDim
  polytime

/-! ### The algorithm -/

/-- `jumpθ` with its default, on the search data. -/
def jumpD (q : SD × List ℕ) : ℕ := ((List.range q.2.length).filter fun θ => jumpT (q, θ)).headD 0

theorem getD_head? {α : Type} (l : List α) (d : α) : l.head?.getD d = l.headD d := by
  cases l <;> rfl

theorem jumpθ_getD (g : CallSt) (ks : List ℕ) : (jumpθ g ks).getD 0 = jumpD (sdOf g, ks) := by
  rw [jumpθ_eq]
  unfold jumpS jumpD
  rw [getD_head?]

theorem jumpD_pt : ComputableInPolyTime jumpD (encPair encSD (encList encUnary)) encUnary := by
  unfold jumpD
  have h : ComputableInPolyTime (fun q : SD × List ℕ =>
      (List.range q.2.length).filter fun θ => jumpT (q, θ))
      (encPair encSD (encList encUnary)) (encList encUnary) :=
    filterWith jumpT_pt ComputableInPolyTime.id' (by polytime)
  exact (ComputableInPolyTime.headD (encA := encUnary) 0).comp h

/-- The call in adapted coordinates. -/
def GOf (f : CallSt) : CallSt := bcCall f (adData f)

/-- The levels of the adapted bases. -/
def LVOf (f : CallSt) : List (List ℕ) := levsOf (adData f)

/-- The search data and the grade labels. -/
def SOf (f : CallSt) : SD × List ℕ := (sdOf (GOf f), kaps (GOf f) (LVOf f))

theorem GOf_pt : ComputableInPolyTime GOf encCallSt encCallSt :=
  bcCall_pt.comp (g := fun f : CallSt => (f, adData f)) (ComputableInPolyTime.id'.prod adData_pt)

theorem LVOf_pt : ComputableInPolyTime LVOf encCallSt (encList (encList encUnary)) :=
  levsOf_pt.comp adData_pt

theorem SOf_pt : ComputableInPolyTime SOf encCallSt (encPair encSD (encList encUnary)) :=
  (sdOf_pt.comp GOf_pt).prod
    (kaps_pt.comp (g := fun f : CallSt => (GOf f, LVOf f)) (GOf_pt.prod LVOf_pt))

/-- The basis of a term of the induced flag in the original coordinates. -/
def backB (q : CallSt × ℕ) : List FVec :=
  mvs (QTMTInst.equivTuple q.1.1).1.1 (QTMTInst.equivTuple q.1.1).2.2.2.2.2.2.2.2.2.1.length
    (tT (QTMTInst.equivTuple q.1.1) (adData q.1)) (wS (SOf q.1).1 (SOf q.1).2 q.2)

theorem backB_pt : ComputableInPolyTime backB (encPair encCallSt encUnary)
    (encList QTMTInst.encFVec) := by
  have h1 : ComputableInPolyTime (fun q : CallSt × ℕ => QTMTInst.equivTuple q.1.1)
      (encPair encCallSt encUnary) encQT := tupleC_polyTime.comp (fst _ _)
  have h2 : ComputableInPolyTime (fun q : CallSt × ℕ => adData q.1) (encPair encCallSt encUnary)
      (encList encAd) := adData_pt.comp (fst _ _)
  have h3 : ComputableInPolyTime (fun q : CallSt × ℕ => SOf q.1) (encPair encCallSt encUnary)
      (encPair encSD (encList encUnary)) := SOf_pt.comp (fst _ _)
  unfold backB
  polytime

theorem findR1_eq (r : ℕ) (f : CallSt) : findR1 r f = (midS (SOf f)).elim
    (none, gradeCall (GOf f) (LVOf f) (jumpD (SOf f)) r) (fun θ => (some (backB (f, θ)), f)) := by
  unfold findR1
  rw [midθ_eq, jumpθ_getD]
  rfl

/-- **The algorithm of step R1(a)–(b) runs in polynomial time.** -/
theorem findR1_pt (r : ℕ) : ComputableInPolyTime (findR1 r) encCallSt
    (encPair (encOption (encList QTMTInst.encFVec)) encCallSt) := by
  rw [show findR1 r = fun f => (midS (SOf f)).elim
    (none, gradeCall (GOf f) (LVOf f) (jumpD (SOf f)) r) (fun θ => (some (backB (f, θ)), f)) from
    funext (findR1_eq r)]
  have hg : ComputableInPolyTime (fun f : CallSt => gradeCall (GOf f) (LVOf f) (jumpD (SOf f)) r)
      encCallSt encCallSt :=
    (gradeCall_pt r).comp (g := fun f : CallSt => (GOf f, LVOf f, jumpD (SOf f)))
      (GOf_pt.prod (LVOf_pt.prod (jumpD_pt.comp SOf_pt)))
  have hb : ComputableInPolyTime (fun q : CallSt × ℕ => ((some (backB q) : Option (List FVec)), q.1))
      (encPair encCallSt encUnary) (encPair (encOption (encList QTMTInst.encFVec)) encCallSt) :=
    ((optionSome _).comp backB_pt).prod (fst _ _)
  exact optionElimWithInput (midS_pt.comp SOf_pt) ((const none).prod hg) hb

end GroupIso.Deg2.R1.PT
