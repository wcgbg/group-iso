import GroupIso.ThreeTensor.TTI2.Deep.T.T2Alg
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1
import GroupIso.MatrixGroup.LC.FacCentPolyTime
import GroupIso.ThreeTensor.Alg3.ComboP
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime

/-!
# Step T2: the test in polynomial time

Not a section of the paper: the test `t2Tst` of Step T2 (`TTI2/Deep/T/T2Alg.lean`) is computed
in polynomial time (`t2Tst_polyTime`): linear algebra over `F_p` on spaces of dimension at most
`(dim A₂)²`, the closure `envBasis`, and one call of `struct:algebra` (`Cited.ron90_quotient`).
-/

namespace GroupIso.W15T23

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime' matInvP_polyTime')
open GroupIso.ThreeTensor.W3Cubic (comboP comboP_polyTime)
open GroupIso.ThreeTensor.Alg2 (flatM unflatM flatM_polyTime unflatM_polyTime envBasis_polyTime)

/-! ### The annihilator dimension -/

theorem trL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => trL x.1 x.2)
    (encPair encUnary QTMTInst.encFMat) QTMTInst.encFMat := by
  unfold trL
  polytime

theorem getD_zero_eq_headD {α : Type*} (l : List α) (d : α) : l.getD 0 d = l.headD d := by
  cases l <;> rfl

theorem entL_polyTime : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ × ℕ => entL x.1 x.2.1 x.2.2)
    (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) (encList encUnary) := by
  have h2 : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ × ℕ => (x.1.2.2.getD x.2.1 []).getD x.2.2 [])
      (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) QTMTInst.encFMat := by
    have h1 : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ × ℕ => x.1.2.2.getD x.2.1 [])
        (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) (encList QTMTInst.encFMat) := by
      polytime
    polytime
  have h3 := (headD (encA := QTMTInst.encFVec) (encL := QTMTInst.encFMat) []).comp h2
  have h4 := (headD (encA := encList encUnary) (encL := QTMTInst.encFVec) []).comp h3
  have e : (fun x : AlgInst.QuotOut × ℕ × ℕ => entL x.1 x.2.1 x.2.2) =
      (List.headD · []) ∘ (List.headD · []) ∘
        (fun x : AlgInst.QuotOut × ℕ × ℕ => (x.1.2.2.getD x.2.1 []).getD x.2.2 []) := by
    funext x
    simp only [Function.comp_apply, entL, getD_zero_eq_headD]
  rw [e]
  exact h4

theorem degL_polyTime : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ => degL x.1 x.2)
    (encPair AlgInst.encQuotOut encUnary) encUnary := by
  have hg : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ => x.1.2.1.getD x.2 [])
      (encPair AlgInst.encQuotOut encUnary) (encList encUnary) := by
    polytime
  have hl : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ => (x.1.2.1.getD x.2 []).length)
      (encPair AlgInst.encQuotOut encUnary) encUnary :=
    (length encUnary (encL := encList encUnary)).comp hg
  unfold degL
  exact unary_sub' hl (const 1)

theorem coefM_polyTime : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ × ℕ => coefM x.1 x.2.1 x.2.2)
    (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) QTMTInst.encFMat := by
  have he := entL_polyTime
  have hd := degL_polyTime
  have hk : ComputableInPolyTime
      (fun q : ((AlgInst.QuotOut × ℕ × ℕ) × ℕ) × ℕ => [(entL q.1.1.1 q.2 q.1.1.2.2).getD q.1.2 0])
      (encPair (encPair (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) encUnary) encUnary) (encList encUnary) := by
    have hg3 : ComputableInPolyTime
        (fun q : ((AlgInst.QuotOut × ℕ × ℕ) × ℕ) × ℕ => (q.1.1.1, q.2, q.1.1.2.2))
        (encPair (encPair (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) encUnary) encUnary)
        (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) := by
      polytime
    have he' := he.comp hg3
    simp only [Function.comp_def] at he'
    polytime
  have hin : ComputableInPolyTime
      (fun q : (AlgInst.QuotOut × ℕ × ℕ) × ℕ =>
        (List.range q.1.2.1).map fun i => [(entL q.1.1 i q.1.2.2).getD q.2 0])
      (encPair (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) encUnary) QTMTInst.encFVec :=
    mapWithInput (f := fun (q : (AlgInst.QuotOut × ℕ × ℕ) × ℕ) i => [(entL q.1.1 i q.1.2.2).getD q.2 0])
      (list := fun q => List.range q.1.2.1) (by polytime) hk
  have hdeg : ComputableInPolyTime (fun x : AlgInst.QuotOut × ℕ × ℕ => degL x.1 x.2.2)
      (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) encUnary :=
    hd.comp (g := fun x : AlgInst.QuotOut × ℕ × ℕ => (x.1, x.2.2)) (by polytime)
  unfold coefM
  exact mapWithInput (f := fun (x : AlgInst.QuotOut × ℕ × ℕ) k =>
      (List.range x.2.1).map fun i => [(entL x.1 i x.2.2).getD k 0])
    (list := fun x => List.range (degL x.1 x.2.2)) (by polytime) hin

theorem stackL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List FVec => stackL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encList QTMTInst.encFVec)))) QTMTInst.encFMat := by
  have hc := comboP_polyTime
  have hu := unflatM_polyTime
  have hf := flatM_polyTime
  unfold stackL
  polytime

/-- The encoding of the inputs `(p, n, Bs, out, j)` of `annDim`. -/
abbrev encAD : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encPair AlgInst.encQuotOut encUnary)))

theorem kerL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ => kerL x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encAD (encList QTMTInst.encFVec) := by
  have g1 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ =>
      (x.2.2.2.1, x.2.2.1.length, x.2.2.2.2)) encAD
      (encPair AlgInst.encQuotOut (encPair encUnary encUnary)) := by polytime
  have g2 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ =>
      (x.2.2.2.1, x.2.2.2.2)) encAD (encPair AlgInst.encQuotOut encUnary) := by polytime
  have hc := coefM_polyTime.comp g1
  have hd := degL_polyTime.comp g2
  simp only [Function.comp_def] at hc hd
  have g3 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ =>
      (x.1, degL x.2.2.2.1 x.2.2.2.2, x.2.2.1.length, coefM x.2.2.2.1 x.2.2.1.length x.2.2.2.2))
      encAD FpLA.encMatIn := by
    clear g1 g2
    polytime
  have hk := FpLA.kernel_polyTime.comp g3
  simp only [Function.comp_def] at hk
  unfold kerL
  exact hk

theorem annDim_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ => annDim x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encAD encUnary := by
  have hk := kerL_polyTime
  have g1 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ =>
      (x.1, x.2.1, x.2.2.1, kerL x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) encAD
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
        (encList QTMTInst.encFVec)))) := by polytime
  have hs := stackL_polyTime.comp g1
  simp only [Function.comp_def] at hs
  have g2 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ =>
      (x.1, (stackL x.1 x.2.1 x.2.2.1 (kerL x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)).length, x.2.1,
        stackL x.1 x.2.1 x.2.2.1 (kerL x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))) encAD FpLA.encMatIn := by
    clear g1 hk
    polytime
  have hr := FpLA.rank_polyTime.comp g2
  simp only [Function.comp_def] at hr
  unfold annDim
  exact unary_sub' (by clear hr g2 hs g1 hk; polytime) hr

/-- The encoding of the inputs `(need, p, n, Bs, out)` of `tstQ`. -/
abbrev encTQ : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    AlgInst.encQuotOut)))

theorem tstQ_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut => tstQ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encTQ encBool := by
  have g1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) × ℕ =>
      (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2)) (encPair encTQ encUnary) encAD := by
    polytime
  have ha := annDim_polyTime.comp g1
  simp only [Function.comp_def] at ha
  have hg : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) × ℕ => q.1.2.2.2.2.1.getD q.2 0)
      (encPair encTQ encUnary) encUnary := by polytime
  have ht : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) × ℕ =>
      (q.1.2.2.2.2.1.getD q.2 0 == 1) &&
        decide (q.1.1 ≤ annDim q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2))
      (encPair encTQ encUnary) encBool := by
    clear g1
    polytime
  unfold tstQ
  exact anyWithInput (test := fun (x : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) j =>
      (x.2.2.2.2.1.getD j 0 == 1) && decide (x.1 ≤ annDim x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j))
    (list := fun x => List.range x.2.2.2.2.1.length) (by polytime) ht

/-! ### The test -/

open GroupIso.W9Deep (lcC1 qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime dG_polyTime
  blkJ_polyTime)

/-- The encoding of triples of listed vectors. -/
abbrev encTr3 : FVec × FVec × FVec ↪ List Bool :=
  encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec)

theorem quotA_polyTime : ComputableInPolyTime quotA AlgInst.enc AlgInst.encQuotOut :=
  (Classical.choose_spec GroupIso.Cited.ron90_quotient).1

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem dTr_polyTime : ComputableInPolyTime (dTr C) QTMTInst.enc (encList QTMTInst.encFMat) := by
  have hd := dG_polyTime hC
  have hb := blkJ_polyTime 1
  have g1 : ComputableInPolyTime (fun q : QTMTInst × FMat => (q.1.d 1, GroupIso.W9Deep.blkJ q.1 1 q.2))
      (encPair QTMTInst.enc QTMTInst.encFMat) (encPair encUnary QTMTInst.encFMat) :=
    ((qdk_polyTime 1).comp (fst _ _)).prod hb
  have ht := trL_polyTime.comp g1
  simp only [Function.comp_def] at ht
  unfold dTr
  exact mapWithInput (f := fun (I : QTMTInst) M => trL (I.d 1) (GroupIso.W9Deep.blkJ I 1 M))
    (list := GroupIso.W9Deep.dG C) hd ht

theorem fBL_polyTime : ComputableInPolyTime (fBL C) QTMTInst.enc (encList QTMTInst.encFMat) := by
  unfold fBL
  exact GroupIso.MatrixGroup.LCLinks.eMats_polyTime' qp_polyTime (qdk_polyTime 1) (dTr_polyTime hC)

theorem nL_polyTime : ComputableInPolyTime (nL C) QTMTInst.enc QTMTInst.encFMat := by
  have hs := GroupIso.W13T.sameType_polyTime hC
  have h1 := qdk_polyTime 1
  have h2 := qdk_polyTime 2
  have g1 : ComputableInPolyTime (fun I : QTMTInst => (I.d 1, I.d 2, (GroupIso.W13T.sameType C I).getD []))
      QTMTInst.enc (encPair encUnary (encPair encUnary QTMTInst.encFVec)) := by polytime
  have hm := GroupIso.W13T.matOfV_polyTime.comp g1
  simp only [Function.comp_def] at hm
  unfold nL
  exact hm

theorem opL_polyTime : ComputableInPolyTime (fun q : QTMTInst × FVec => opL C q.1 q.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h0 := (qdk_polyTime 0).comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have h2 := (qdk_polyTime 2).comp hI
  have hx := qx_polyTime.comp hI
  have hN := (nL_polyTime hC).comp hI
  simp only [Function.comp_def] at hp h0 h1 h2 hx hN
  have hTN := trL_polyTime.comp (g := fun q : QTMTInst × FVec => (q.1.d 1, nL C q.1)) (h1.prod hN)
  have hc := GroupIso.W11DeepT.cM_polyTime.comp (g := fun q : QTMTInst × FVec =>
    (q.1.field.p, q.1.d 0, q.1.d 1, q.1.d 2, q.2, q.1.x))
    (hp.prod (h0.prod (h1.prod (h2.prod ((snd _ _).prod hx)))))
  simp only [Function.comp_def] at hTN hc
  have hTC := trL_polyTime.comp (g := fun q : QTMTInst × FVec =>
    (q.1.d 1, GroupIso.W11DeepT.cM q.1.field.p (q.1.d 0) (q.1.d 1) (q.1.d 2) q.2 q.1.x)) (h1.prod hc)
  simp only [Function.comp_def] at hTC
  unfold opL
  exact matMulP_polyTime' hp h1 (matInvP_polyTime' hp h1 hTN) hTC

theorem gensL_polyTime : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => gensL C z.1 z.2)
    (encPair QTMTInst.enc encTr3) (encList QTMTInst.encFMat) := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => z.1)
      (encPair QTMTInst.enc encTr3) QTMTInst.enc := fst _ _
  have hF := (fBL_polyTime hC).comp hI
  have hO := opL_polyTime hC
  have h1 := hO.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) => (z.1, z.2.1)) (by polytime)
  have h2 := hO.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) => (z.1, z.2.2.1)) (by polytime)
  have h3 := hO.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) => (z.1, z.2.2.2)) (by polytime)
  simp only [Function.comp_def] at hF h1 h2 h3
  unfold gensL
  clear hO
  polytime

theorem bL_polyTime : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => bL C z.1 z.2)
    (encPair QTMTInst.enc encTr3) (encList QTMTInst.encFMat) := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => z.1)
      (encPair QTMTInst.enc encTr3) QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hg := gensL_polyTime hC
  simp only [Function.comp_def] at hp h1
  have he := envBasis_polyTime.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) =>
    (z.1.field.p, z.1.d 1, gensL C z.1 z.2)) (hp.prod (h1.prod hg))
  simp only [Function.comp_def] at he
  unfold bL
  exact he

theorem algI_polyTime : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => algI C z.1 z.2)
    (encPair QTMTInst.enc encTr3) AlgInst.enc := by
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary))) AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hI : ComputableInPolyTime (fun z : QTMTInst × (FVec × FVec × FVec) => z.1)
      (encPair QTMTInst.enc encTr3) QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hb := qbudget_polyTime.comp hI
  simp only [Function.comp_def] at hp h1 hb
  have ht := hs.comp (g := fun z : QTMTInst × (FVec × FVec × FVec) =>
    (z.1.field.p, z.1.d 1, bL C z.1 z.2, z.1.budget)) (hp.prod (h1.prod ((bL_polyTime hC).prod hb)))
  exact ht

theorem fdegL_polyTime : ComputableInPolyTime (fdegL C) QTMTInst.enc encUnary := by
  have hF := fBL_polyTime hC
  have hp := qp_polyTime
  have h1 := qdk_polyTime 1
  have hm : ComputableInPolyTime (fun I : QTMTInst => (fBL C I).map (flatM I.field.p (I.d 1)))
      QTMTInst.enc (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (I : QTMTInst) A => flatM I.field.p (I.d 1) A) (list := fBL C) hF
      (flatM_polyTime.comp (g := fun q : QTMTInst × FMat => (q.1.field.p, q.1.d 1, q.2))
        ((hp.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod (snd _ _))))
  have hs := FpLA.spanBasis_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, I.d 1 * I.d 1, (fBL C I).map (flatM I.field.p (I.d 1))))
    (hp.prod ((unary_mul' h1 h1).prod hm))
  simp only [Function.comp_def] at hs
  unfold fdegL
  exact (length QTMTInst.encFVec (encL := encList QTMTInst.encFVec)).comp hs

theorem needL_polyTime : ComputableInPolyTime (needL C) QTMTInst.enc encUnary := by
  have hf := fdegL_polyTime hC
  have h1 := qdk_polyTime 1
  unfold needL
  polytime

/-- **The test of Step T2 is computed in polynomial time.** -/
theorem t2Tst_polyTime : ComputableInPolyTime (t2Tst C) (encPair encCallSt encTr3) encBool := by
  have hI : ComputableInPolyTime (fun z : CallSt × (FVec × FVec × FVec) => z.1.1)
      (encPair encCallSt encTr3) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hIS : ComputableInPolyTime (fun z : CallSt × (FVec × FVec × FVec) => (z.1.1, z.2))
      (encPair encCallSt encTr3) (encPair QTMTInst.enc encTr3) := hI.prod (snd _ _)
  have hn := (needL_polyTime hC).comp hI
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hb := (bL_polyTime hC).comp hIS
  have hq := quotA_polyTime.comp ((algI_polyTime hC).comp hIS)
  simp only [Function.comp_def] at hn hp h1 hb hq
  have ht := tstQ_polyTime.comp (g := fun z : CallSt × (FVec × FVec × FVec) =>
    (needL C z.1.1, z.1.1.field.p, z.1.1.d 1, bL C z.1.1 z.2, quotA (algI C z.1.1 z.2)))
    (hn.prod (hp.prod (h1.prod (hb.prod hq))))
  simp only [Function.comp_def] at ht
  unfold t2Tst
  exact ht

end Poly

end GroupIso.W15T23
