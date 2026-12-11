import GroupIso.Deg2.Alg.Algorithm
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Polynomial time of the local steps of the recursive transporter

The local steps `startF` and `resumeF` of `Deg2/Alg/Algorithm.lean` are polynomial-time when the
steps they call are (`AlgsPT`), and so are the watchdogs. Together with `run_polyTime` this gives
the polynomial running time of `rewrite:common-algorithm` (`transport:local-size`, `sec:deg2`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- The encoding of the tuple form of `QTMTInst`. -/
abbrev encQT : QTMTInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList QTMTInst.encFVec)
              (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec encUnary))))))))))

theorem tuple_polyTime : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQT :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem tupleC_polyTime :
    ComputableInPolyTime (fun f : CallSt => QTMTInst.equivTuple f.1) encCallSt encQT :=
  tuple_polyTime.comp (ComputableInPolyTime.fst _ _)

@[fun_prop]
theorem cpOf_polyTime : ComputableInPolyTime cpOf encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).1.1) encCallSt
    encUnary by polytime)

@[fun_prop]
theorem cmOf_polyTime : ComputableInPolyTime cmOf encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.1) encCallSt
    encUnary by polytime)

@[fun_prop]
theorem cgensOf_polyTime : ComputableInPolyTime cgensOf encCallSt encPermLs := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.1) encCallSt
    _ by polytime)

@[fun_prop]
theorem cNOf_polyTime : ComputableInPolyTime cNOf encCallSt (encList QTMTInst.encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.1)
    encCallSt _ by polytime)

@[fun_prop]
theorem cPOf_polyTime : ComputableInPolyTime cPOf encCallSt (encList QTMTInst.encFVec) := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.1)
    encCallSt _ by polytime)

@[fun_prop]
theorem cxOf_polyTime : ComputableInPolyTime cxOf encCallSt QTMTInst.encFVec := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.1) encCallSt _ by polytime)

theorem zeroQ_polyTime : ComputableInPolyTime zeroQ encCallSt encBool := by
  have := FpLA.memSpan_polyTime
  have := cpOf_polyTime
  have := cNOf_polyTime
  have := cPOf_polyTime
  have := cxOf_polyTime
  unfold zeroQ
  polytime

/-- Polynomial-time certificates of the steps. -/
structure AlgsPT (A : Algs) : Prop where
  flag : ComputableInPolyTime A.flag encCallSt (encPair (encOption encPlan) encCallSt)
  q1 : ComputableInPolyTime A.q1 encQIn encCallSt
  f1 : ComputableInPolyTime A.f1 encFIn encCallSt
  prep : ComputableInPolyTime A.prep encCallSt encCallSt
  split : ComputableInPolyTime A.split encCallSt encPlan
  q3 : ComputableInPolyTime A.q3 encQIn encCallSt
  f3 : ComputableInPolyTime A.f3 encFIn encCallSt
  loc : ComputableInPolyTime A.loc encCallSt encLocOut
  sg : ComputableInPolyTime A.sg (encPair encUnary encPermLs) (encList encUnary)

variable {A : Algs}

theorem planOf_polyTime (hf : ComputableInPolyTime A.flag encCallSt (encPair (encOption encPlan) encCallSt))
    (hs : ComputableInPolyTime A.split encCallSt encPlan) :
    ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan := by
  unfold planOf
  polytime

theorem qOf_eq (tag : ℕ) (f : CallSt) (j : ℕ) :
    qOf A tag f j = if tag = 0 then A.q1 (f, planOf A tag f, j) else A.q3 (f, planOf A tag f, j) := by
  unfold qOf qA; split_ifs <;> rfl

theorem fOf_eq (tag : ℕ) (f : CallSt) (j : ℕ) (ans : List ℕ × List (List ℕ)) :
    fOf A tag f j ans =
      if tag = 0 then A.f1 (f, planOf A tag f, j, ans) else A.f3 (f, planOf A tag f, j, ans) := by
  unfold fOf fA; split_ifs <;> rfl

theorem qOf_polyTime
    (hp : ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan)
    (h1 : ComputableInPolyTime A.q1 encQIn encCallSt) (h3 : ComputableInPolyTime A.q3 encQIn encCallSt) :
    ComputableInPolyTime (fun x : ℕ × CallSt × ℕ => qOf A x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encCallSt encUnary)) encCallSt := by
  have hpl : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ => planOf A x.1 x.2.1)
      (encPair encUnary (encPair encCallSt encUnary)) encPlan :=
    hp.comp (g := fun x : ℕ × CallSt × ℕ => (x.1, x.2.1)) (by polytime)
  have hargs : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ => (x.2.1, planOf A x.1 x.2.1, x.2.2))
      (encPair encUnary (encPair encCallSt encUnary)) encQIn := by
    clear hp h1 h3; polytime
  have hq1 := h1.comp hargs
  have hq3 := h3.comp hargs
  clear hp h1 h3 hargs hpl
  simp only [qOf_eq]
  polytime

theorem fOf_polyTime
    (hp : ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan)
    (h1 : ComputableInPolyTime A.f1 encFIn encCallSt) (h3 : ComputableInPolyTime A.f3 encFIn encCallSt) :
    ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × (List ℕ × List (List ℕ)) =>
      fOf A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary (encPair encPermL encPermLs))))
      encCallSt := by
  have hpl : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × (List ℕ × List (List ℕ)) =>
      planOf A x.1 x.2.1)
      (encPair encUnary (encPair encCallSt (encPair encUnary (encPair encPermL encPermLs))))
      encPlan :=
    hp.comp (g := fun x : ℕ × CallSt × ℕ × (List ℕ × List (List ℕ)) => (x.1, x.2.1)) (by polytime)
  have hargs : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × (List ℕ × List (List ℕ)) =>
      (x.2.1, planOf A x.1 x.2.1, x.2.2.1, x.2.2.2))
      (encPair encUnary (encPair encCallSt (encPair encUnary (encPair encPermL encPermLs))))
      encFIn := by
    clear hp h1 h3; polytime
  have hq1 := h1.comp hargs
  have hq3 := h3.comp hargs
  clear hp h1 h3 hargs hpl
  simp only [fOf_eq]
  polytime

/-- The encoding of local-step results. -/
noncomputable abbrev encR : Res Frame TransOut ↪ List Bool := encRes encFrame QTMTInst.encOut

theorem callQ_polyTime
    (hq : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ => qOf A x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encCallSt encUnary)) encCallSt) :
    ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => callQ A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encR := by
  have hq' : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => qOf A x.1 x.2.1 x.2.2.1)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encCallSt :=
    hq.comp (g := fun x : ℕ × CallSt × ℕ × TransOut => (x.1, x.2.1, x.2.2.1)) (by polytime)
  clear hq
  unfold callQ
  polytime

theorem nextC_polyTime
    (hp : ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan)
    (hc : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => callQ A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encR) :
    ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => nextC A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encR := by
  have hpl : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => planOf A x.1 x.2.1)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encPlan :=
    hp.comp (g := fun x : ℕ × CallSt × ℕ × TransOut => (x.1, x.2.1)) (by polytime)
  have hc' : ComputableInPolyTime
      (fun x : ℕ × CallSt × ℕ × TransOut => callQ A x.1 x.2.1 (x.2.2.1 + 1) x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encR :=
    hc.comp (g := fun x : ℕ × CallSt × ℕ × TransOut => (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2))
      (by polytime)
  clear hp hc
  unfold nextC
  polytime

theorem beginSplit_polyTime
    (hp : ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan)
    (hc : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => callQ A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))) encR) (tag : ℕ) :
    ComputableInPolyTime (fun f : CallSt => beginSplit A tag f) encCallSt encR := by
  have hpl : ComputableInPolyTime (fun f : CallSt => planOf A tag f) encCallSt encPlan :=
    hp.comp (g := fun f : CallSt => (tag, f)) (by polytime)
  have hc' : ComputableInPolyTime (fun f : CallSt => callQ A tag f 0 none) encCallSt encR :=
    hc.comp (g := fun f : CallSt => (tag, f, 0, none)) (by polytime)
  clear hp hc
  unfold beginSplit
  polytime

theorem localStep_polyTime (hl : ComputableInPolyTime A.loc encCallSt encLocOut) :
    ComputableInPolyTime (fun f : CallSt => localStep A f) encCallSt encR := by
  unfold localStep
  polytime

theorem afterFlag_polyTime (hprep : ComputableInPolyTime A.prep encCallSt encCallSt)
    (hl : ComputableInPolyTime (fun f : CallSt => localStep A f) encCallSt encR)
    (hb : ComputableInPolyTime (fun f : CallSt => beginSplit A 1 f) encCallSt encR) :
    ComputableInPolyTime (fun f : CallSt => afterFlag A f) encCallSt encR := by
  have hb' := hb.comp hprep
  have hl' := hl.comp hprep
  have hn : ComputableInPolyTime (fun f : CallSt => bnum (A.prep f)) encCallSt encUnary := by
    clear hl hb hb' hl'
    unfold bnum; polytime
  clear hl hb
  unfold afterFlag
  polytime

@[fun_prop]
theorem idL_polyTime : ComputableInPolyTime idL encUnary (encList encUnary) := by
  unfold idL; polytime

theorem startCall_polyTime
    (hf : ComputableInPolyTime A.flag encCallSt (encPair (encOption encPlan) encCallSt))
    (ha : ComputableInPolyTime (fun f : CallSt => afterFlag A f) encCallSt encR)
    (hb : ComputableInPolyTime (fun f : CallSt => beginSplit A 0 f) encCallSt encR) :
    ComputableInPolyTime (fun f : CallSt => startCall A f) encCallSt encR := by
  have hz := zeroQ_polyTime
  have hm := idL_polyTime.comp cmOf_polyTime
  have hg := cgensOf_polyTime
  have ha' : ComputableInPolyTime (fun f : CallSt => afterFlag A (A.flag f).2) encCallSt encR :=
    ha.comp (g := fun f : CallSt => (A.flag f).2) (by clear ha hb; polytime)
  have hel : ComputableInPolyTime
      (fun f : CallSt => (A.flag f).1.elim (afterFlag A (A.flag f).2) fun _ => beginSplit A 0 f)
      encCallSt encR :=
    ComputableInPolyTime.optionElimWithInput (encB := encPlan) (by clear ha ha' hb; polytime) ha'
      (hb.comp (g := fun p : CallSt × Plan => p.1) (ComputableInPolyTime.fst _ _))
  clear ha ha' hb hf
  unfold startCall
  polytime

theorem startF_polyTime (hs : ComputableInPolyTime (fun f : CallSt => startCall A f) encCallSt encR) :
    ComputableInPolyTime (fun p : ℕ × Frame => startF A p.2) (encPair encUnary encFrame) encR := by
  unfold startF
  exact ComputableInPolyTime.optionElimWithInput
    (encB := encPair encUnary (encPair encUnary (encPair (encOption encPermL) QTMTInst.encOut)))
    (by polytime) (hs.comp (g := fun p : ℕ × Frame => p.2.1) (by polytime)) (by polytime)

theorem compress_polyTime {sg : ℕ × List (List ℕ) → List ℕ}
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime (fun x : ℕ × List (List ℕ) => compress sg x.1 x.2)
      (encPair encUnary encPermLs) encPermLs := by
  unfold compress
  polytime

theorem addPiece_polyTime {sg : ℕ × List (List ℕ) → List ℕ}
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime
      (fun x : ℕ × TransOut × List ℕ × List (List ℕ) => addPiece sg x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair QTMTInst.encOut (encPair encPermL encPermLs))) QTMTInst.encOut := by
  have hc := compress_polyTime hsg
  clear hsg
  unfold addPiece
  polytime

/-- The encoding of the arguments `(tag, f, j, acc)` of the split continuations. -/
noncomputable abbrev encTFJA : ℕ × CallSt × ℕ × TransOut ↪ List Bool :=
  encPair encUnary (encPair encCallSt (encPair encUnary QTMTInst.encOut))

theorem accAfter_polyTime
    (hp : ComputableInPolyTime (fun x : ℕ × CallSt => planOf A x.1 x.2) (encPair encUnary encCallSt)
      encPlan)
    (hsg : ComputableInPolyTime A.sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime
      (fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        accAfter A x.1.1 x.1.2.1 x.1.2.2.1 x.2.1 x.1.2.2.2 x.2.2)
      (encPair encTFJA (encPair encPermL QTMTInst.encOut)) QTMTInst.encOut := by
  have ha := addPiece_polyTime hsg
  have hm := cmOf_polyTime
  have hpl : ComputableInPolyTime
      (fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut => planOf A x.1.1 x.1.2.1)
      (encPair encTFJA (encPair encPermL QTMTInst.encOut)) encPlan :=
    hp.comp (g := fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut => (x.1.1, x.1.2.1))
      (by polytime)
  have hbody : ComputableInPolyTime
      (fun y : ((ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        addPiece A.sg (cmOf y.1.1.2.1) y.1.1.2.2.2
          (permMulL (cmOf y.1.1.2.1) (permMulL (cmOf y.1.1.2.1)
            ((planOf A y.1.1.1 y.1.1.2.1).1.getD y.1.1.2.2.1 []) y.1.2.1) y.2.1) y.2.2)
      (encPair (encPair encTFJA (encPair encPermL QTMTInst.encOut)) (encPair encPermL encPermLs))
      QTMTInst.encOut := by
    have hpl' : ComputableInPolyTime
        (fun y : ((ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
          planOf A y.1.1.1 y.1.1.2.1)
        (encPair (encPair encTFJA (encPair encPermL QTMTInst.encOut)) (encPair encPermL encPermLs))
        encPlan :=
      hpl.comp (g := fun y : ((ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut) ×
        (List ℕ × List (List ℕ)) => y.1) (ComputableInPolyTime.fst _ _)
    clear hp hsg hpl
    polytime
  clear hp hsg ha
  unfold accAfter
  exact ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
    (by clear hbody hpl; polytime) (by clear hbody hpl; polytime) hbody

theorem locW_polyTime (hl : ComputableInPolyTime A.loc encCallSt encLocOut) :
    ComputableInPolyTime (fun f : CallSt => locW A f) encCallSt encPermL := by
  unfold locW
  polytime

@[fun_prop]
theorem mulOut_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × TransOut => mulOut x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL QTMTInst.encOut)) QTMTInst.encOut := by
  unfold mulOut
  polytime

theorem fibStep_polyTime
    (hfo : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × (List ℕ × List (List ℕ)) =>
      fOf A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encCallSt (encPair encUnary (encPair encPermL encPermLs))))
      encCallSt) :
    ComputableInPolyTime (fun y : (ℕ × CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        fibStep A y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
      (encPair encTFJA (encPair encPermL encPermLs)) encR := by
  have h : ComputableInPolyTime (fun y : (ℕ × CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
      fOf A y.1.1 y.1.2.1 y.1.2.2.1 y.2) (encPair encTFJA (encPair encPermL encPermLs)) encCallSt :=
    hfo.comp (g := fun y : (ℕ × CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
      (y.1.1, y.1.2.1, y.1.2.2.1, y.2)) (by clear hfo; polytime)
  clear hfo
  unfold fibStep
  polytime

theorem quotRet_polyTime
    (hn : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => nextC A x.1 x.2.1 x.2.2.1 x.2.2.2)
      encTFJA encR)
    (hfs : ComputableInPolyTime (fun y : (ℕ × CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        fibStep A y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
      (encPair encTFJA (encPair encPermL encPermLs)) encR) :
    ComputableInPolyTime (fun x : (ℕ × CallSt × ℕ × TransOut) × TransOut =>
        quotRet A x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair encTFJA QTMTInst.encOut) encR := by
  unfold quotRet
  exact ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
    (by clear hn hfs; polytime)
    (hn.comp (g := fun x : (ℕ × CallSt × ℕ × TransOut) × TransOut => x.1)
      (ComputableInPolyTime.fst _ _))
    (hfs.comp (g := fun y : ((ℕ × CallSt × ℕ × TransOut) × TransOut) × (List ℕ × List (List ℕ)) =>
      (y.1.1, y.2)) (by clear hn hfs; polytime))

theorem fibRet_polyTime
    (hn : ComputableInPolyTime (fun x : ℕ × CallSt × ℕ × TransOut => nextC A x.1 x.2.1 x.2.2.1 x.2.2.2)
      encTFJA encR)
    (hacc : ComputableInPolyTime
      (fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        accAfter A x.1.1 x.1.2.1 x.1.2.2.1 x.2.1 x.1.2.2.2 x.2.2)
      (encPair encTFJA (encPair encPermL QTMTInst.encOut)) QTMTInst.encOut) :
    ComputableInPolyTime (fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        fibRet A x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
      (encPair encTFJA (encPair encPermL QTMTInst.encOut)) encR := by
  unfold fibRet
  exact hn.comp (g := fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut =>
    (x.1.1, x.1.2.1, x.1.2.2.1, accAfter A x.1.1 x.1.2.1 x.1.2.2.1 x.2.1 x.1.2.2.2 x.2.2))
    (by clear hn; polytime)

/-- The encoding of continuation data. -/
noncomputable abbrev encK : ℕ × ℕ × Option (List ℕ) × TransOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encOption encPermL) QTMTInst.encOut))

theorem resumeK_polyTime
    (hq : ComputableInPolyTime (fun x : (ℕ × CallSt × ℕ × TransOut) × TransOut =>
        quotRet A x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair encTFJA QTMTInst.encOut) encR)
    (hfr : ComputableInPolyTime (fun x : (ℕ × CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        fibRet A x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
      (encPair encTFJA (encPair encPermL QTMTInst.encOut)) encR)
    (hw : ComputableInPolyTime (fun f : CallSt => locW A f) encCallSt encPermL) :
    ComputableInPolyTime
      (fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut =>
        resumeK A x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encK QTMTInst.encOut)) encR := by
  have hq' : ComputableInPolyTime
      (fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut =>
        quotRet A x.2.1.1 x.1 x.2.1.2.1 x.2.1.2.2.2 x.2.2)
      (encPair encCallSt (encPair encK QTMTInst.encOut)) encR :=
    hq.comp (g := fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut =>
      ((x.2.1.1, x.1, x.2.1.2.1, x.2.1.2.2.2), x.2.2)) (by clear hq hfr hw; polytime)
  have hfr' : ComputableInPolyTime
      (fun y : (CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut) × List ℕ =>
        fibRet A y.1.2.1.1 y.1.1 y.1.2.1.2.1 y.1.2.1.2.2.2 y.2 y.1.2.2)
      (encPair (encPair encCallSt (encPair encK QTMTInst.encOut)) encPermL) encR :=
    hfr.comp (g := fun y : (CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut) ×
      List ℕ => ((y.1.2.1.1, y.1.1, y.1.2.1.2.1, y.1.2.1.2.2.2), y.2, y.1.2.2))
      (by clear hq hfr hw hq'; polytime)
  have hel : ComputableInPolyTime
      (fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut =>
        x.2.1.2.2.1.elim (quotRet A x.2.1.1 x.1 x.2.1.2.1 x.2.1.2.2.2 x.2.2) fun aj =>
          fibRet A x.2.1.1 x.1 x.2.1.2.1 x.2.1.2.2.2 aj x.2.2)
      (encPair encCallSt (encPair encK QTMTInst.encOut)) encR :=
    ComputableInPolyTime.optionElimWithInput (encB := encPermL)
      (by clear hq hfr hw hq' hfr'; polytime) hq' hfr'
  have hw' : ComputableInPolyTime
      (fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut => locW A x.1)
      (encPair encCallSt (encPair encK QTMTInst.encOut)) encPermL :=
    hw.comp (g := fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut => x.1)
      (ComputableInPolyTime.fst _ _)
  have hm := cmOf_polyTime
  clear hq hfr hw hq' hfr'
  unfold resumeK
  polytime

theorem resumeF_polyTime
    (hk : ComputableInPolyTime
      (fun x : CallSt × (ℕ × ℕ × Option (List ℕ) × TransOut) × TransOut =>
        resumeK A x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encK QTMTInst.encOut)) encR) :
    ComputableInPolyTime (fun p : ℕ × Frame × TransOut => resumeF A p.2.1 p.2.2)
      (encPair encUnary (encPair encFrame QTMTInst.encOut)) encR := by
  unfold resumeF
  exact ComputableInPolyTime.optionElimWithInput (encB := encK) (by clear hk; polytime)
    (by clear hk; polytime)
    (hk.comp (g := fun y : (ℕ × Frame × TransOut) × (ℕ × ℕ × Option (List ℕ) × TransOut) =>
      (y.1.2.1.1, y.2, y.1.2.2)) (by clear hk; polytime))

theorem encLen_polyTime {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
  (ComputableInPolyTime.length_list encBool).comp (ComputableInPolyTime.bitsToList.comp
    (ComputableInPolyTime.of_eq (f := fun a => enc a) (encIn := enc) (encOut := encBits)
      fun _ => rfl))

theorem frameLen_polyTime : ComputableInPolyTime frameLen encFrame encUnary := by
  unfold frameLen; exact encLen_polyTime encFrame

theorem ansLen_polyTime : ComputableInPolyTime ansLen QTMTInst.encOut encUnary := by
  unfold ansLen; exact encLen_polyTime QTMTInst.encOut

theorem okFr_polyTime : ComputableInPolyTime (fun p : ℕ × Frame => okFr p.1 p.2)
    (encPair encUnary encFrame) encBool := by
  have := frameLen_polyTime
  unfold okFr
  polytime

theorem okAns_polyTime : ComputableInPolyTime (fun p : ℕ × TransOut => okAns p.1 p.2)
    (encPair encUnary QTMTInst.encOut) encBool := by
  have := ansLen_polyTime
  unfold okAns
  polytime

/-- **The local steps are polynomial-time** when the steps they call are. -/
theorem steps_polyTime (h : AlgsPT A) :
    ComputableInPolyTime (fun p : ℕ × Frame => startF A p.2) (encPair encUnary encFrame) encR ∧
      ComputableInPolyTime (fun p : ℕ × Frame × TransOut => resumeF A p.2.1 p.2.2)
        (encPair encUnary (encPair encFrame QTMTInst.encOut)) encR := by
  obtain ⟨hflag, hq1, hf1, hprep, hsplit, hq3, hf3, hloc, hsg⟩ := h
  have hp := planOf_polyTime hflag hsplit
  have hq := qOf_polyTime hp hq1 hq3
  have hfo := fOf_polyTime hp hf1 hf3
  have hc := callQ_polyTime hq
  have hn := nextC_polyTime hp hc
  have hb := beginSplit_polyTime hp hc
  have hl := localStep_polyTime hloc
  have ha := afterFlag_polyTime hprep hl (hb 1)
  have hs := startCall_polyTime hflag ha (hb 0)
  have hacc := accAfter_polyTime hp hsg
  have hw := locW_polyTime hloc
  have hq' := quotRet_polyTime hn (fibStep_polyTime hfo)
  have hfr := fibRet_polyTime hn hacc
  exact ⟨startF_polyTime hs, resumeF_polyTime (resumeK_polyTime hq' hfr hw)⟩

end GroupIso.Deg2.Alg
