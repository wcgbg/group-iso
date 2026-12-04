import GroupIso.ThreeTensor.TTI2.Deep.T.T3Step
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1
import GroupIso.ThreeTensor.TTI2.Deep.T.SubTrPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Poly

/-!
# Step T3: polynomial time

Not a section of the paper: Step T3 (`t3With t3b`) is computed in polynomial time when Step T3(b)
(`t3b`) is (`t3With_polyTime`): the low-rank set is a filter of the at most `budget` marks by a
rank computation, and Step T3(a) is one call of `transport:frames` (`W12T.subTr`).
-/

namespace GroupIso.W14T23

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt tuple_polyTime)
open GroupIso.W11DeepT (TCore encTCore marks marks_polyTime cM cM_polyTime)
open GroupIso.W12T (coreOf subTr xPerp coreOf_polyTime xPerp_polyTime subTr_polyTime)

theorem lowB_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => lowB z.1 z.2.1 z.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) encBool := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × FVec => z.1)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hM := cM_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, z.1.d 0, z.1.d 1, z.1.d 2, z.2.2, z.2.1))
    (hp.prod (h0.prod (h1.prod (h2.prod ((snd _ _).comp (snd _ _) |>.prod
      ((fst _ _).comp (snd _ _)))))))
  have hr := FpLA.rank_polyTime.comp (g := fun z : QTMTInst × FVec × FVec =>
    (z.1.field.p, z.1.d 1, z.1.d 2, cM z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2.2 z.2.1))
    (hp.prod (h1.prod (h2.prod hM)))
  unfold lowB
  polytime

theorem wL_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => wL z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFVec) := by
  unfold wL
  refine filterWithInput (test := fun (z : QTMTInst × FVec) v => lowB z.1 z.2 v)
    (marks_polyTime.comp (fst _ _)) ?_
  exact lowB_polyTime.comp (g := fun q : (QTMTInst × FVec) × FVec => (q.1.1, q.1.2, q.2))
    (by polytime)

theorem t3With_polyTime {t3b : CallSt → TransOut}
    (h : ComputableInPolyTime t3b encCallSt QTMTInst.encOut) :
    ComputableInPolyTime (t3With t3b) encCallSt (encOption encTCore) := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hWx := wL_polyTime.comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hWy := wL_polyTime.comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hMk := marks_polyTime.comp hI
  have hB := FpLA.spanBasis_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d 0, wL f.1 f.1.x)) (hp.prod (h0.prod hWx))
  have hPx := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 0, wL f.1 f.1.x))
    (hp.prod (h0.prod hWx))
  have hPy := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 0, wL f.1 f.1.y))
    (hp.prod (h0.prod hWy))
  have hS := (subTr_polyTime GroupIso.W13Glue.frA_polyTime 0).comp (g := fun f : CallSt =>
    (f.1, xPerp f.1.field.p (f.1.d 0) (wL f.1 f.1.x), xPerp f.1.field.p (f.1.d 0) (wL f.1 f.1.y)))
    (hI.prod (hPx.prod hPy))
  have hc := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr GroupIso.W13Glue.frA f.1 0
    (xPerp f.1.field.p (f.1.d 0) (wL f.1 f.1.x)) (xPerp f.1.field.p (f.1.d 0) (wL f.1 f.1.y))))
    (hm.prod hS)
  unfold t3With
  clear hPx hPy hS hx hy hI
  polytime

end GroupIso.W14T23
