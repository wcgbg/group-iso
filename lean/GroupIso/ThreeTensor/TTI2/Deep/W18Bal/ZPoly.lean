import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZCall
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Poly

/-!
# The balanced one-pair pattern: the kernel case in polynomial time

The list algorithm of `TTI2/Deep/W18Bal/ZCall.lean` is computed in polynomial time: at most
`budget` listed marks, each with at most `budget` listed scalars of `𝕂` tested by one rank
computation (as the test of the explicitly tested domain, `W17Bal.inOm_polyTime`), a basis of
their span, the orthogonal complements (`W12T.xPerp`), and one call of an algorithm of
`transport:frames` (`W12T.subTr`).

* `zL_polyTime`, `z0_polyTime`, `kerOut_polyTime`.

Not a section of the paper.
-/

namespace GroupIso.W18Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime)
open GroupIso.W12T (coreOf subTr xPerp coreOf_polyTime xPerp_polyTime subTr_polyTime)
open GroupIso.W16Pair (ExtOut encExtOut)
open GroupIso.GroupIsoSec.ModAlg (allVecs)

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

/-- **The listed marks with a scalar are computed in polynomial time.** -/
theorem zL_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => zL C z.1 i z.2) encIT (encList encFVec) := by
  have hk := kAll_polyTime hC i
  have hg := goodB_polyTime hC i
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      allVecs z.1.field.p (z.1.d i) z.1.budget) encIT (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp (fst _ _))
      ((qdk_polyTime i).comp (fst _ _)) (qbudget_polyTime.comp (fst _ _))
  have ht : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).any fun c => goodB C y.1.1 i y.1.2 y.2 c)
      (encPair encIT encFVec) encBool :=
    anyWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodB C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  unfold zL
  exact filterWithInput (test := fun (z : QTMTInst × FVec) ξ =>
      (kAll C z.1 i).any fun c => goodB C z.1 i z.2 ξ c) hl ht

/-- **The zero test is computed in polynomial time.** -/
theorem z0_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => z0 C z.1 i z.2) encIT encBool := by
  have hz := zL_polyTime hC i
  have hb := FpLA.spanBasis_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d i, zL C z.1 i z.2))
    ((qp_polyTime.comp (fst _ _)).prod (((qdk_polyTime i).comp (fst _ _)).prod hz))
  have he : ComputableInPolyTime (fun l : List FVec => l.isEmpty) (encList encFVec) encBool := by
    polytime
  unfold z0
  exact he.comp hb

/-- **The kernel case is computed in polynomial time** when the algorithm `fr` of
`transport:frames` is. -/
theorem kerOut_polyTime {fr : GroupIso.Deg2.FramesInst → TransOut}
    (hfr : ComputableInPolyTime fr GroupIso.Deg2.FramesInst.enc QTMTInst.encOut) (i : ℕ) :
    ComputableInPolyTime (kerOut fr C i) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hd := (qdk_polyTime i).comp hI
  have hx := qx_polyTime.comp hI
  have hy := GroupIso.W15Alt.qy_polyTime.comp hI
  have hZx := (zL_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hZy := (zL_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hPx := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d i, zL C f.1 i f.1.x)) (hp.prod (hd.prod hZx))
  have hPy := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d i, zL C f.1 i f.1.y)) (hp.prod (hd.prod hZy))
  have hS := (subTr_polyTime hfr i).comp (g := fun f : CallSt =>
    (f.1, xPerp f.1.field.p (f.1.d i) (zL C f.1 i f.1.x),
      xPerp f.1.field.p (f.1.d i) (zL C f.1 i f.1.y))) (hI.prod (hPx.prod hPy))
  have hc := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 i
    (xPerp f.1.field.p (f.1.d i) (zL C f.1 i f.1.x))
    (xPerp f.1.field.p (f.1.d i) (zL C f.1 i f.1.y)))) (hm.prod hS)
  unfold kerOut
  clear hPx hPy hS hZx hZy hx hy hI hp hd hm hfr
  polytime

end GroupIso.W18Bal
