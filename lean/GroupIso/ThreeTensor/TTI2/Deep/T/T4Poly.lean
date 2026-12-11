import GroupIso.ThreeTensor.TTI2.Deep.T.T4
import GroupIso.ThreeTensor.TTI2.Deep.T.CanonPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.SubTrPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1

/-!
# Step T4: polynomial time

Not a section of the paper: Step T4 (`t4With can fr`, `TTI2/Deep/T/T4.lean`) is computed in
polynomial time when the algorithm `can` of the canonical subspace and the algorithm `fr` of
`transport:frames` are (`t4With_polyTime`): the contractions at the unit vectors, the padded
matrices, the orthogonal complement and the images are list operations and kernel computations
over `F_p`.
-/

namespace GroupIso.W12T

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt tuple_polyTime compress compress_polyTime)
open GroupIso.Deg2.Alg2.FpA (elt vel unitV dotP)
open GroupIso.W11DeepT (TCore encTCore cM cM_polyTime)
open GroupIso.W5Deep (sgT sgT_polyTime)

theorem cMs_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × FVec => cMs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec))))
    (encList QTMTInst.encFMat) := by
  unfold cMs
  have hr : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × ℕ × FVec => List.range z.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec))))
      (encList encUnary) := by polytime
  refine mapWithInput (f := fun (z : ℕ × ℕ × ℕ × ℕ × FVec) (a : ℕ) =>
    cM z.1 z.2.1 z.2.2.1 z.2.2.2.1 (unitV z.2.1 a) z.2.2.2.2) hr ?_
  have hu := GroupIso.Deg2.Alg2.FpA.unitV_polyTime
  exact cM_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × ℕ × FVec) × ℕ =>
    (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, unitV q.1.2.1 q.2, q.1.2.2.2.2)) (by polytime)

theorem padM_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat => padM z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFMat := by
  unfold padM
  have h := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  polytime

theorem mvR_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × FVec => mvR z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFVec)))) QTMTInst.encFVec := by
  unfold mvR
  have h := GroupIso.Deg2.Alg2.FpA.dotP_polyTime
  polytime

theorem xPerp_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × List FVec => xPerp z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec))) (encList QTMTInst.encFVec) := by
  unfold xPerp
  have h := FpLA.kernel_polyTime
  polytime

theorem eB_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat × List FVec => eB z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encList QTMTInst.encFVec))))) (encList QTMTInst.encFVec) := by
  unfold eB
  have h := mvR_polyTime
  polytime

theorem coreOf_polyTime : ComputableInPolyTime (fun z : ℕ × TransOut => coreOf z.1 z.2)
    (encPair encUnary QTMTInst.encOut) encTCore := by
  have hc := compress_polyTime sgT_polyTime
  unfold coreOf
  refine optionElimWithInput (value := fun z : ℕ × TransOut => z.2)
    (fallback := fun _ => ((some none, [], []) : TCore))
    (body := fun z r => ((none, [r.1], compress sgT z.1 r.2) : TCore)) (snd _ _) (const _) ?_
  have hm : ComputableInPolyTime (fun q : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => q.1.1)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair encPermL encPermLs)) encUnary :=
    (fst _ _).comp (fst _ _)
  have hg : ComputableInPolyTime (fun q : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => q.2.2)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair encPermL encPermLs)) encPermLs :=
    (snd _ _).comp (snd _ _)
  have hu : ComputableInPolyTime (fun q : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => q.2.1)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair encPermL encPermLs)) encPermL :=
    (fst _ _).comp (snd _ _)
  have hk := hc.comp (g := fun q : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => (q.1.1, q.2.2))
    (hm.prod hg)
  have hl : ComputableInPolyTime (fun q : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => [q.2.1])
      (encPair (encPair encUnary QTMTInst.encOut) (encPair encPermL encPermLs)) encPermLs := by
    clear hk hc hm hg
    polytime
  exact (const _).prod (hl.prod hk)

section Algs

variable {can : ℕ × ℕ × ℕ × List FMat → List FVec}
  (hcan : ComputableInPolyTime can encCanIn (encList encFVec))
include hcan

theorem xB_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => xB can z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFVec) := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hb := GroupIso.W9Deep.qbudget_polyTime.comp hI
  have hT : ComputableInPolyTime (fun z : QTMTInst × FVec => z.2)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec := snd _ _
  have hC := cMs_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d 0, z.1.d 1, z.1.d 2, z.2)) (hp.prod (h0.prod (h1.prod (h2.prod hT))))
  have hn := unary_add' h2 h1
  have hP : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (cMs z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2).map
        (padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2)))
      (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (z : QTMTInst × FVec) (C : FMat) =>
      padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2) C) hC ?_
    exact padM_polyTime.comp (g := fun q : (QTMTInst × FVec) × FMat =>
      (q.1.1.d 2 + q.1.1.d 1, q.1.1.d 1, q.1.1.d 2, q.2))
      ((hn.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod ((h2.comp (fst _ _)).prod (snd _ _))))
  have hc := hcan.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d 2 + z.1.d 1, z.1.budget,
      (cMs z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2).map
        (padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2)))) (hp.prod (hn.prod (hb.prod hP)))
  unfold xB
  refine mapWithInput (f := fun (z : QTMTInst × FVec) (v : FVec) => v.take (z.1.d 2)) hc ?_
  exact (show ComputableInPolyTime (fun q : List FElt × ℕ => q.1.take q.2)
    (encPair QTMTInst.encFVec encUnary) QTMTInst.encFVec by polytime).comp
    (g := fun q : (QTMTInst × FVec) × FVec => (q.2, q.1.1.d 2)) ((snd _ _).prod (h2.comp (fst _ _)))

variable {fr : FramesInst → TransOut} (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut)
include hfr

/-- **Step T4 is computed in polynomial time** when the algorithm of the canonical subspace and
the algorithm of `transport:frames` are. -/
theorem t4With_polyTime : ComputableInPolyTime (t4With can fr) encCallSt encTCore := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hXx := (xB_polyTime hcan).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hXy := (xB_polyTime hcan).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hPx := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 2, xB can f.1 f.1.x))
    (hp.prod (h2.prod hXx))
  have hPy := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 2, xB can f.1 f.1.y))
    (hp.prod (h2.prod hXy))
  have hCx := cMs_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d 0, f.1.d 1, f.1.d 2, f.1.x)) (hp.prod (h0.prod (h1.prod (h2.prod hx))))
  have hCy := cMs_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d 0, f.1.d 1, f.1.d 2, f.1.y)) (hp.prod (h0.prod (h1.prod (h2.prod hy))))
  have hEx := eB_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 1, f.1.d 2,
    cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x, xB can f.1 f.1.x))
    (hp.prod (h1.prod (h2.prod (hCx.prod hXx))))
  have hEy := eB_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 1, f.1.d 2,
    cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y, xB can f.1 f.1.y))
    (hp.prod (h1.prod (h2.prod (hCy.prod hXy))))
  have hS1 := (subTr_polyTime hfr 1).comp (g := fun f : CallSt =>
    (f.1, eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
      (xB can f.1 f.1.x),
      eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
      (xB can f.1 f.1.y))) (hI.prod (hEx.prod hEy))
  have hS2 := (subTr_polyTime hfr 2).comp (g := fun f : CallSt =>
    (f.1, xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x),
      xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y))) (hI.prod (hPx.prod hPy))
  have hc1 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 1
    (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
      (xB can f.1 f.1.x))
    (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
      (xB can f.1 f.1.y)))) (hm.prod hS1)
  have hc2 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 2
    (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x))
    (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y)))) (hm.prod hS2)
  have hb := (show ComputableInPolyTime (fun l : List FVec => l.isEmpty)
    (encList QTMTInst.encFVec) encBool by polytime).comp hPx
  unfold t4With
  exact ite' hb hc1 hc2

end Algs

end GroupIso.W12T
