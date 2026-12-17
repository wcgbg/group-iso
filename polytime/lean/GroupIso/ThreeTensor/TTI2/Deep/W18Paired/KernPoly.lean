import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Kern
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Glue
import GroupIso.ThreeTensor.TTI2.Deep.T.T4Poly

/-!
# The patterns with at least two pairs: the exit of the marks with a scalar, dispatch and time

The exit of `TTI2/Deep/W18Paired/Kern.lean` (the first case of `tensor:g7-field-value-exits`) for the three orientations, before an algorithm `algV` for the remaining
inputs:

* `kerWith fr C algV`: the first orientation `i` at which the exit applies (`W18Paired.kerB`)
  gives its outcome `W18Paired.kerO`; if there is none, `algV`;
* `zL2_polyTime`, `zD_polyTime`, `kerB_polyTime`, `kerO_polyTime`, `kerWith_polyTime`: polynomial
  time (at most `budget` listed marks, each with at most `budget` listed scalars of `𝕂` tested as
  in `W18Paired.inOmP_polyTime`, one rank computation, the orthogonal complements `W12T.xPerp` and
  one call of an algorithm of `transport:frames`, `W12T.subTr`);
* `kerWith_ok`: `kerWith` meets `W16Pair.ExtOK` when `algV` does on the inputs at which no
  orientation has the exit.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (othJ othL lcC1 tCall qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W12T (coreOf subTr xPerp coreOf_polyTime xPerp_polyTime subTr_polyTime)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.W17Bal (kAll kAll_polyTime encIT emptyExt pairBal_polyTime)

/-- **The exit of the marks with a scalar, then `algV`**: the first orientation at which the exit
applies gives its outcome, and `algV` is used if there is none. -/
noncomputable def kerWith (fr : FramesInst → TransOut) (C : ℕ) (algV : CallSt → ExtOut)
    (g : CallSt) : ExtOut :=
  if kerB C g.1 0 then kerO fr C 0 g
  else if kerB C g.1 1 then kerO fr C 1 g
  else if kerB C g.1 2 then kerO fr C 2 g else algV g

/-- **`kerWith` is correct** when `algV` is correct on the inputs at which no orientation has the
exit. -/
theorem kerWith_ok {R : TRoot} {C : ℕ} {f : CallSt} {C₀ : ℕ} {fr : FramesInst → TransOut}
    (hfr : ∀ J : FramesInst, J.Valid 2 0 0 1 C₀ → J.Spec (fr J)) (hC : lcC1 ≤ C)
    (hf : G7Hyp R C f) {algV : CallSt → ExtOut}
    (hV : kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
      kerB C (tCall C f).1 2 = false → ExtOK R C f (algV (tCall C f))) :
    ExtOK R C f (kerWith fr C algV (tCall C f)) := by
  unfold kerWith
  by_cases h0 : kerB C (tCall C f).1 0 = true
  · rw [ite_eq_left h0]; exact kerO_ok hfr hC hf (by norm_num) h0
  rw [ite_eq_right h0]
  by_cases h1 : kerB C (tCall C f).1 1 = true
  · rw [ite_eq_left h1]; exact kerO_ok hfr hC hf (by norm_num) h1
  rw [ite_eq_right h1]
  by_cases h2 : kerB C (tCall C f).1 2 = true
  · rw [ite_eq_left h2]; exact kerO_ok hfr hC hf (by norm_num) h2
  rw [ite_eq_right h2]
  exact hV (by simpa using h0) (by simpa using h1) (by simpa using h2)

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

/-- **The listed marks with a scalar are computed in polynomial time.** -/
theorem zL2_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => zL2 C z.1 i z.2) encIT (encList encFVec) := by
  have hk := kAll_polyTime hC i
  have hg := goodP_polyTime hC i
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      allVecs z.1.field.p (z.1.d i) z.1.budget) encIT (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp (fst _ _))
      ((qdk_polyTime i).comp (fst _ _)) (qbudget_polyTime.comp (fst _ _))
  have ht : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).any fun c => goodP C y.1.1 i y.1.2 y.2 c)
      (encPair encIT encFVec) encBool :=
    anyWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodP C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  unfold zL2
  exact filterWithInput (test := fun (z : QTMTInst × FVec) ξ =>
      (kAll C z.1 i).any fun c => goodP C z.1 i z.2 ξ c) hl ht

/-- **The dimension of the span is computed in polynomial time.** -/
theorem zD_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => zD C z.1 i z.2) encIT encUnary := by
  have hz := zL2_polyTime hC i
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec => (zL2 C z.1 i z.2).length) encIT
      encUnary :=
    (by polytime : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec)
      encUnary).comp hz
  unfold zD
  exact FpLA.rank_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, (zL2 C z.1 i z.2).length, z.1.d i, zL2 C z.1 i z.2))
    ((qp_polyTime.comp (fst _ _)).prod (hl.prod (((qdk_polyTime i).comp (fst _ _)).prod hz)))

/-- **The test of the exit is computed in polynomial time.** -/
theorem kerB_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => kerB C I i) QTMTInst.enc encBool := by
  have hx : ComputableInPolyTime (fun I : QTMTInst => zD C I i I.x) QTMTInst.enc encUnary :=
    (zD_polyTime hC i).comp (g := fun I : QTMTInst => (I, I.x)) (id'.prod qx_polyTime)
  have hy : ComputableInPolyTime (fun I : QTMTInst => zD C I i I.y) QTMTInst.enc encUnary :=
    (zD_polyTime hC i).comp (g := fun I : QTMTInst => (I, I.y))
      (id'.prod GroupIso.W15Alt.qy_polyTime)
  have hb : ComputableInPolyTime (fun q : Bool × ℕ × ℕ × ℕ =>
      q.1 && (!(q.2.1 == q.2.2.1) || (decide (0 < q.2.1) && decide (q.2.1 < q.2.2.2))))
      (encPair encBool (encPair encUnary (encPair encUnary encUnary))) encBool := by polytime
  unfold kerB
  exact hb.comp (g := fun I : QTMTInst => (pairB C I i, zD C I i I.x, zD C I i I.y, I.d i))
    ((pairBal_polyTime hC i).prod (hx.prod (hy.prod (qdk_polyTime i))))

/-- **The outcome of the exit is computed in polynomial time** when the algorithm `fr` of
`transport:frames` is. -/
theorem kerO_polyTime {fr : FramesInst → TransOut}
    (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut) (i : ℕ) :
    ComputableInPolyTime (kerO fr C i) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hd := (qdk_polyTime i).comp hI
  have hx := qx_polyTime.comp hI
  have hy := GroupIso.W15Alt.qy_polyTime.comp hI
  have hZx := (zL2_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hZy := (zL2_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hDx := (zD_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have hDy := (zD_polyTime hC i).comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have hPx := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d i, zL2 C f.1 i f.1.x)) (hp.prod (hd.prod hZx))
  have hPy := xPerp_polyTime.comp (g := fun f : CallSt =>
    (f.1.field.p, f.1.d i, zL2 C f.1 i f.1.y)) (hp.prod (hd.prod hZy))
  have hS := (subTr_polyTime hfr i).comp (g := fun f : CallSt =>
    (f.1, xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.x),
      xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.y))) (hI.prod (hPx.prod hPy))
  have hc := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 i
    (xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.x))
    (xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.y)))) (hm.prod hS)
  have he : ComputableInPolyTime (fun f : CallSt => zD C f.1 i f.1.x == zD C f.1 i f.1.y)
      encCallSt encBool :=
    (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 == q.2)
      (encPair encUnary encUnary) encBool).comp
      (g := fun f : CallSt => (zD C f.1 i f.1.x, zD C f.1 i f.1.y)) (hDx.prod hDy)
  have hO : ComputableInPolyTime (fun f : CallSt => ((some (none, coreOf f.1.m (subTr fr f.1 i
      (xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.x))
      (xPerp f.1.field.p (f.1.d i) (zL2 C f.1 i f.1.y)))), false, [], []) : ExtOut))
      encCallSt encExtOut := by
    clear hPx hPy hS hZx hZy hx hy hI hp hd hm hfr he hDx hDy
    polytime
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  unfold kerO
  exact ComputableInPolyTime.ite he hO h0

/-- **`kerWith fr C algV` is computed in polynomial time** when `fr` and `algV` are. -/
theorem kerWith_polyTime {fr : FramesInst → TransOut}
    (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut) {algV : CallSt → ExtOut}
    (hV : ComputableInPolyTime algV encCallSt encExtOut) :
    ComputableInPolyTime (kerWith fr C algV) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hb : ∀ i, ComputableInPolyTime (fun g : CallSt => kerB C g.1 i) encCallSt encBool :=
    fun i => (kerB_polyTime hC i).comp hI
  unfold kerWith
  exact ComputableInPolyTime.ite (hb 0) (kerO_polyTime hC hfr 0)
    (ComputableInPolyTime.ite (hb 1) (kerO_polyTime hC hfr 1)
      (ComputableInPolyTime.ite (hb 2) (kerO_polyTime hC hfr 2) hV))

end GroupIso.W18Paired
