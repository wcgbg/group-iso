import GroupIso.ThreeTensor.TTI.Machine
import GroupIso.Deg2.Alg.PolyTime

/-!
# Polynomial time of the machine steps of the recursive tensor comparison

Not a section of the paper: the machine steps `startF`, `resumeF` of `TTI/Machine.lean` are
polynomial-time when the local step, the fibre builder and the succinct generating set are
(`StepsPT`), and so are the watchdogs. With `GroupIso.Deg2.Alg.run_polyTime` this gives the
polynomial running time of the run (`tensor:cost-recursion`, `tensor:algorithm-running-time`, whose
`p^{O(d)}` bound is polynomial in the unary budget).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Res encRes cmOf addPiece compress permMulL
  cmOf_polyTime addPiece_polyTime encLen_polyTime)

/-- Polynomial-time certificates of the local work. -/
structure StepsPT (S : Steps) : Prop where
  loc : ComputableInPolyTime S.loc encCallSt encTLoc
  fib : ComputableInPolyTime S.fib encFibIn encCallSt
  sg : ComputableInPolyTime S.sg (encPair encUnary encPermLs) (encList encUnary)

variable {S : Steps}

/-- The encoding of the arguments `(f, j, acc)` of the split continuations. -/
noncomputable abbrev encFJA : CallSt × ℕ × TransOut ↪ List Bool :=
  encPair encCallSt (encPair encUnary QTMTInst.encOut)

theorem planOf_polyTime (hl : ComputableInPolyTime S.loc encCallSt encTLoc) :
    ComputableInPolyTime (planOf S) encCallSt encTPlan := by
  unfold planOf
  polytime

theorem plQ_polyTime : ComputableInPolyTime (fun x : CallSt × TPlan × ℕ => plQ x.1 x.2.1 x.2.2)
    (encPair encCallSt (encPair encTPlan encUnary)) encCallSt := by
  unfold plQ
  polytime

theorem plR_polyTime : ComputableInPolyTime (fun x : TPlan × ℕ => plR x.1 x.2)
    (encPair encTPlan encUnary) encPermL := by
  unfold plR
  polytime

theorem callQ_polyTime (hp : ComputableInPolyTime (planOf S) encCallSt encTPlan) :
    ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => callQ S x.1 x.2.1 x.2.2) encFJA
      encTR := by
  have hq : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => plQ x.1 (planOf S x.1) x.2.1)
      encFJA encCallSt :=
    plQ_polyTime.comp (g := fun x : CallSt × ℕ × TransOut => (x.1, planOf S x.1, x.2.1))
      (by polytime)
  clear hp
  unfold callQ
  polytime

theorem nextC_polyTime (hp : ComputableInPolyTime (planOf S) encCallSt encTPlan)
    (hc : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => callQ S x.1 x.2.1 x.2.2) encFJA
      encTR) :
    ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => nextC S x.1 x.2.1 x.2.2) encFJA
      encTR := by
  have hpl : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => planOf S x.1) encFJA
      encTPlan := hp.comp (g := fun x : CallSt × ℕ × TransOut => x.1) (ComputableInPolyTime.fst _ _)
  have hc' : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => callQ S x.1 (x.2.1 + 1) x.2.2)
      encFJA encTR :=
    hc.comp (g := fun x : CallSt × ℕ × TransOut => (x.1, x.2.1 + 1, x.2.2))
      (by clear hp hc; polytime)
  clear hp hc
  unfold nextC
  polytime

theorem startCall_polyTime (hl : ComputableInPolyTime S.loc encCallSt encTLoc)
    (hc : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => callQ S x.1 x.2.1 x.2.2) encFJA
      encTR) :
    ComputableInPolyTime (fun f : CallSt => startCall S f) encCallSt encTR := by
  have hc0 : ComputableInPolyTime (fun p : CallSt × TPlan => callQ S p.1 0 none)
      (encPair encCallSt encTPlan) encTR :=
    hc.comp (g := fun p : CallSt × TPlan => (p.1, 0, none)) (by clear hl hc; polytime)
  have hbody : ComputableInPolyTime
      (fun p : CallSt × TPlan => if 0 < p.2.1.length then callQ S p.1 0 none
        else ((none, none) : Res TFrame TransOut)) (encPair encCallSt encTPlan) encTR := by
    clear hl hc; polytime
  unfold startCall
  exact ComputableInPolyTime.optionElimWithInput (encB := encTPlan)
    (by clear hc hc0 hbody; polytime)
    (by clear hc hc0 hbody; polytime) hbody

theorem startF_polyTime
    (hs : ComputableInPolyTime (fun f : CallSt => startCall S f) encCallSt encTR) :
    ComputableInPolyTime (fun p : ℕ × TFrame => startF S p.2) (encPair encUnary encTFrame)
      encTR := by
  unfold startF
  exact ComputableInPolyTime.optionElimWithInput (encB := encTK)
    (by polytime) (hs.comp (g := fun p : ℕ × TFrame => p.2.1) (by polytime)) (by polytime)

theorem accAfter_polyTime (hp : ComputableInPolyTime (planOf S) encCallSt encTPlan)
    (hsg : ComputableInPolyTime S.sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime
      (fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        accAfter S x.1.1 x.1.2.1 x.2.1 x.1.2.2 x.2.2)
      (encPair encFJA (encPair encPermL QTMTInst.encOut)) QTMTInst.encOut := by
  have ha := addPiece_polyTime hsg
  have hm := cmOf_polyTime
  have hr : ComputableInPolyTime
      (fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut => plR (planOf S x.1.1) x.1.2.1)
      (encPair encFJA (encPair encPermL QTMTInst.encOut)) encPermL :=
    plR_polyTime.comp (g := fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
      (planOf S x.1.1, x.1.2.1)) (by clear hsg ha hm; polytime)
  have hbody : ComputableInPolyTime
      (fun y : ((CallSt × ℕ × TransOut) × List ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        addPiece S.sg (cmOf y.1.1.1) y.1.1.2.2
          (permMulL (cmOf y.1.1.1) (permMulL (cmOf y.1.1.1)
            (plR (planOf S y.1.1.1) y.1.1.2.1) y.1.2.1) y.2.1) y.2.2)
      (encPair (encPair encFJA (encPair encPermL QTMTInst.encOut)) (encPair encPermL encPermLs))
      QTMTInst.encOut := by
    have hr' : ComputableInPolyTime
        (fun y : ((CallSt × ℕ × TransOut) × List ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
          plR (planOf S y.1.1.1) y.1.1.2.1)
        (encPair (encPair encFJA (encPair encPermL QTMTInst.encOut)) (encPair encPermL encPermLs))
        encPermL :=
      hr.comp (g := fun y : ((CallSt × ℕ × TransOut) × List ℕ × TransOut) ×
        (List ℕ × List (List ℕ)) => y.1) (ComputableInPolyTime.fst _ _)
    clear hp hsg hr
    polytime
  clear hp hsg ha hr
  unfold accAfter
  exact ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
    (by clear hbody; polytime) (by clear hbody; polytime) hbody

theorem fibStep_polyTime (hfib : ComputableInPolyTime S.fib encFibIn encCallSt) :
    ComputableInPolyTime (fun y : (CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        fibStep S y.1.1 y.1.2.1 y.1.2.2 y.2)
      (encPair encFJA (encPair encPermL encPermLs)) encTR := by
  have h : ComputableInPolyTime (fun y : (CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
      S.fib (y.1.1, y.1.2.1, y.2)) (encPair encFJA (encPair encPermL encPermLs)) encCallSt :=
    hfib.comp (g := fun y : (CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
      (y.1.1, y.1.2.1, y.2)) (by clear hfib; polytime)
  clear hfib
  unfold fibStep
  polytime

theorem quotRet_polyTime
    (hn : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => nextC S x.1 x.2.1 x.2.2) encFJA
      encTR)
    (hfs : ComputableInPolyTime (fun y : (CallSt × ℕ × TransOut) × (List ℕ × List (List ℕ)) =>
        fibStep S y.1.1 y.1.2.1 y.1.2.2 y.2)
      (encPair encFJA (encPair encPermL encPermLs)) encTR) :
    ComputableInPolyTime (fun x : (CallSt × ℕ × TransOut) × TransOut =>
        quotRet S x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encPair encFJA QTMTInst.encOut) encTR := by
  unfold quotRet
  exact ComputableInPolyTime.optionElimWithInput (encB := encPair encPermL encPermLs)
    (by clear hn hfs; polytime)
    (hn.comp (g := fun x : (CallSt × ℕ × TransOut) × TransOut => x.1)
      (ComputableInPolyTime.fst _ _))
    (hfs.comp (g := fun y : ((CallSt × ℕ × TransOut) × TransOut) × (List ℕ × List (List ℕ)) =>
      (y.1.1, y.2)) (by clear hn hfs; polytime))

theorem fibRet_polyTime
    (hn : ComputableInPolyTime (fun x : CallSt × ℕ × TransOut => nextC S x.1 x.2.1 x.2.2) encFJA
      encTR)
    (hacc : ComputableInPolyTime
      (fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        accAfter S x.1.1 x.1.2.1 x.2.1 x.1.2.2 x.2.2)
      (encPair encFJA (encPair encPermL QTMTInst.encOut)) QTMTInst.encOut) :
    ComputableInPolyTime (fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        fibRet S x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encPair encFJA (encPair encPermL QTMTInst.encOut)) encTR := by
  unfold fibRet
  exact hn.comp (g := fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
    (x.1.1, x.1.2.1, accAfter S x.1.1 x.1.2.1 x.2.1 x.1.2.2 x.2.2))
    (by clear hn; polytime)

theorem resumeK_polyTime
    (hq : ComputableInPolyTime (fun x : (CallSt × ℕ × TransOut) × TransOut =>
        quotRet S x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encPair encFJA QTMTInst.encOut) encTR)
    (hfr : ComputableInPolyTime (fun x : (CallSt × ℕ × TransOut) × List ℕ × TransOut =>
        fibRet S x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encPair encFJA (encPair encPermL QTMTInst.encOut)) encTR) :
    ComputableInPolyTime (fun x : CallSt × TK × TransOut => resumeK S x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encTK QTMTInst.encOut)) encTR := by
  have hq' : ComputableInPolyTime
      (fun x : CallSt × TK × TransOut => quotRet S x.1 x.2.1.1 x.2.1.2.2 x.2.2)
      (encPair encCallSt (encPair encTK QTMTInst.encOut)) encTR :=
    hq.comp (g := fun x : CallSt × TK × TransOut => ((x.1, x.2.1.1, x.2.1.2.2), x.2.2))
      (by clear hq hfr; polytime)
  have hfr' : ComputableInPolyTime
      (fun y : (CallSt × TK × TransOut) × List ℕ =>
        fibRet S y.1.1 y.1.2.1.1 y.1.2.1.2.2 y.2 y.1.2.2)
      (encPair (encPair encCallSt (encPair encTK QTMTInst.encOut)) encPermL) encTR :=
    hfr.comp (g := fun y : (CallSt × TK × TransOut) × List ℕ =>
      ((y.1.1, y.1.2.1.1, y.1.2.1.2.2), y.2, y.1.2.2)) (by clear hq hfr hq'; polytime)
  unfold resumeK
  exact ComputableInPolyTime.optionElimWithInput (encB := encPermL)
    (by clear hq hfr hq' hfr'; polytime) hq' hfr'

theorem resumeF_polyTime
    (hk : ComputableInPolyTime (fun x : CallSt × TK × TransOut => resumeK S x.1 x.2.1 x.2.2)
      (encPair encCallSt (encPair encTK QTMTInst.encOut)) encTR) :
    ComputableInPolyTime (fun p : ℕ × TFrame × TransOut => resumeF S p.2.1 p.2.2)
      (encPair encUnary (encPair encTFrame QTMTInst.encOut)) encTR := by
  unfold resumeF
  exact ComputableInPolyTime.optionElimWithInput (encB := encTK) (by clear hk; polytime)
    (by clear hk; polytime)
    (hk.comp (g := fun y : (ℕ × TFrame × TransOut) × TK => (y.1.2.1.1, y.2, y.1.2.2))
      (by clear hk; polytime))

theorem frameLen_polyTime : ComputableInPolyTime frameLen encTFrame encUnary := by
  unfold frameLen; exact encLen_polyTime encTFrame

theorem ansLen_polyTime : ComputableInPolyTime ansLen QTMTInst.encOut encUnary := by
  unfold ansLen; exact encLen_polyTime QTMTInst.encOut

theorem okFr_polyTime : ComputableInPolyTime (fun p : ℕ × TFrame => okFr p.1 p.2)
    (encPair encUnary encTFrame) encBool := by
  have := frameLen_polyTime
  unfold okFr
  polytime

theorem okAns_polyTime : ComputableInPolyTime (fun p : ℕ × TransOut => okAns p.1 p.2)
    (encPair encUnary QTMTInst.encOut) encBool := by
  have := ansLen_polyTime
  unfold okAns
  polytime

/-- **The machine steps are polynomial-time** when the local work is. -/
theorem steps_polyTime (h : StepsPT S) :
    ComputableInPolyTime (fun p : ℕ × TFrame => startF S p.2) (encPair encUnary encTFrame) encTR ∧
      ComputableInPolyTime (fun p : ℕ × TFrame × TransOut => resumeF S p.2.1 p.2.2)
        (encPair encUnary (encPair encTFrame QTMTInst.encOut)) encTR := by
  obtain ⟨hloc, hfib, hsg⟩ := h
  have hp := planOf_polyTime hloc
  have hc := callQ_polyTime hp
  have hn := nextC_polyTime hp hc
  have hs := startCall_polyTime hloc hc
  have hacc := accAfter_polyTime hp hsg
  have hq := quotRet_polyTime hn (fibStep_polyTime hfib)
  have hfr := fibRet_polyTime hn hacc
  exact ⟨startF_polyTime hs, resumeF_polyTime (resumeK_polyTime hq hfr)⟩

end GroupIso.ThreeTensor.TTI
