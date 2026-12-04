import GroupIso.ThreeTensor.TTI2.Deep.G7.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime

/-!
# Step G7: polynomial time

Not a section of the paper: the local step of Step G7 (`g7With tred core`, `TTI2/Deep/G7/Defs.lean`)
and its fibre builder are computed in polynomial time when the tensor reductions `tred` and the
remaining alternatives `core` are: the ordinary test is `W9Deep.zeroC`, and the direct test (ii)
of `tensor:affine-direct-exits` is one call of `FpLA.solve` on the system `sysMatC` followed by the
translated comparison `W9Deep.tInst`.
-/

namespace GroupIso.W12G7

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt encBook)
open GroupIso.ThreeTensor.TTI (TLoc encTLoc FibIn encFibIn)
open GroupIso.W9Deep (sysRow lZ sysRhs tInst zeroC qp_polyTime qx_polyTime qgens_polyTime
  lZ_polyTime sysRow_polyTime sysRhs_polyTime zeroC_polyTime tInst_polyTime encIN)

/-- The encoding of the outcomes of `core`. -/
noncomputable abbrev encCore : Option CallSt × TLoc ↪ List Bool :=
  encPair (encOption encCallSt) encTLoc

/-- **The system of the direct test is built in polynomial time.** -/
theorem sysMatC_polyTime : ComputableInPolyTime sysMatC QTMTInst.enc QTMTInst.encFMat := by
  unfold sysMatC
  refine flatMapWithInput (list := fun I : QTMTInst => List.range I.gens.length)
    (f := fun I s => (List.range I.x.length).map fun z =>
      sysRow I.field.p I.x.length 0 I.gens.length (lZ I s) [] s z)
    (by have h := qgens_polyTime; polytime) ?_
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) encIN QTMTInst.enc := fst _ _
  have hx1 : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x) encIN QTMTInst.encFVec :=
    qx_polyTime.comp hI
  have hr : ComputableInPolyTime (fun q : QTMTInst × ℕ => List.range q.1.x.length) encIN
      (encList encUnary) := by clear hI; polytime
  refine mapWithInput (f := fun (q : QTMTInst × ℕ) z => sysRow q.1.field.p q.1.x.length
    0 q.1.gens.length (lZ q.1 q.2) [] q.2 z) hr ?_
  let E2 := encPair encIN encUnary
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1) E2 QTMTInst.enc :=
    hI.comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.x) E2 QTMTInst.encFVec :=
    qx_polyTime.comp hI2
  have hg : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.gens) E2
    (encList encPermL) := qgens_polyTime.comp hI2
  have hp : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.field.p) E2 encUnary :=
    qp_polyTime.comp hI2
  have hL : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => lZ q.1.1 q.1.2) E2
    QTMTInst.encFMat := lZ_polyTime.comp (fst _ _)
  have hs : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.2) E2 encUnary :=
    (snd _ _).comp (fst _ _)
  have hz : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.2) E2 encUnary := snd _ _
  have hxl : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.x.length) E2 encUnary := by
    clear hI hI2 hg hp hL hs hz hx1 hr; polytime
  have hgl : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.gens.length) E2
    encUnary := by clear hI hI2 hx hp hL hs hz hxl hx1 hr; polytime
  have h0 : ComputableInPolyTime (fun _ : (QTMTInst × ℕ) × ℕ => (0 : ℕ)) E2 encUnary := const _
  have hnil : ComputableInPolyTime (fun _ : (QTMTInst × ℕ) × ℕ => ([] : List FVec)) E2
    (encList QTMTInst.encFVec) := const _
  exact sysRow_polyTime.comp (g := fun q : (QTMTInst × ℕ) × ℕ =>
    ((q.1.1.field.p, q.1.1.x.length, 0, q.1.1.gens.length),
      (lZ q.1.1 q.1.2, ([] : List FVec)), q.1.2, q.2))
    ((hp.prod (hxl.prod (h0.prod hgl))).prod ((hL.prod hnil).prod (hs.prod hz)))

/-- **The direct test is computed in polynomial time.** -/
theorem solC_polyTime : ComputableInPolyTime solC QTMTInst.enc (encOption QTMTInst.encFVec) := by
  have hp := qp_polyTime
  have hx := qx_polyTime
  have hg := qgens_polyTime
  have hA := sysMatC_polyTime
  have hR := sysRhs_polyTime
  have hn : ComputableInPolyTime (fun I : QTMTInst => I.gens.length * I.x.length) QTMTInst.enc
    encUnary := by clear hA hR; polytime
  have hm : ComputableInPolyTime (fun I : QTMTInst => I.x.length + I.gens.length * 0)
      QTMTInst.enc encUnary := by clear hA hR; polytime
  exact FpLA.solve_polyTime.comp (g := fun I : QTMTInst => ((I.field.p,
    I.gens.length * I.x.length, I.x.length + I.gens.length * 0, sysMatC I), sysRhs I))
    ((hp.prod (hn.prod (hm.prod hA))).prod hR)

/-- **The comparison of the direct test is computed in polynomial time.** -/
theorem exitC_polyTime : ComputableInPolyTime exitC encCallSt (encOption encCallSt) := by
  have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hs : ComputableInPolyTime (fun g : CallSt => solC g.1) encCallSt
      (encOption QTMTInst.encFVec) := solC_polyTime.comp h1
  unfold exitC
  refine optionMapWithInput (f := fun (g : CallSt) (u : FVec) =>
    (tInst g.1 (u.take g.1.x.length), g.2)) hs ?_
  let E := encPair encCallSt QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun q : CallSt × FVec => q.1.1) E QTMTInst.enc :=
    h1.comp (fst _ _)
  have hx : ComputableInPolyTime (fun q : CallSt × FVec => q.1.1.x) E QTMTInst.encFVec :=
    qx_polyTime.comp hI
  have hu : ComputableInPolyTime (fun q : CallSt × FVec => q.2) E QTMTInst.encFVec := snd _ _
  have htk : ComputableInPolyTime (fun q : CallSt × FVec => q.2.take q.1.1.x.length) E
      QTMTInst.encFVec := by clear hI; polytime
  have hb : ComputableInPolyTime (fun q : CallSt × FVec => q.1.2) E
      encBook := (snd _ _).comp (fst _ _)
  exact (tInst_polyTime.comp (g := fun q : CallSt × FVec => (q.1.1, q.2.take q.1.1.x.length))
    (hI.prod htk)).prod hb

variable {tred : CallSt → TLoc} {core : CallSt → Option CallSt × TLoc}
  {fibR fibC : FibIn → CallSt}

/-- The ordinary comparison passed to the tensor reductions is computed in polynomial time. -/
theorem ordOf_polyTime (hcore : ComputableInPolyTime core encCallSt encCore) :
    ComputableInPolyTime (ordOf core) encCallSt (encOption encCallSt) := by
  have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hz : ComputableInPolyTime (fun g : CallSt => zeroC g.1) encCallSt encBool :=
    zeroC_polyTime.comp h1
  have hsome : ComputableInPolyTime (fun g : CallSt => some g) encCallSt (encOption encCallSt) :=
    (optionSome encCallSt).comp id'
  have hc1 : ComputableInPolyTime (fun g : CallSt => (core g).1) encCallSt
      (encOption encCallSt) := (fst _ _).comp hcore
  have hel := optionElimWithInput (encC := encOption encCallSt) (value := exitC)
    (fallback := fun g => (core g).1) (body := fun _ g' => some g') exitC_polyTime hc1
    ((optionSome encCallSt).comp (snd _ _))
  unfold ordOf
  exact ComputableInPolyTime.ite hz hsome hel

/-- **Step G7 is computed in polynomial time** when the tensor reductions and the remaining
alternatives are. -/
theorem g7With_polyTime (htred : ComputableInPolyTime tred encCallSt encTLoc)
    (hcore : ComputableInPolyTime core encCallSt encCore) :
    ComputableInPolyTime (g7With tred core) encCallSt encTLoc := by
  unfold g7With
  exact optionElimWithInput (value := ordOf core) (fallback := fun g => (core g).2)
    (body := fun _ g' => tred g') (ordOf_polyTime hcore) ((snd _ _).comp hcore)
    (htred.comp (snd _ _))

/-- **The fibre builder of Step G7 is computed in polynomial time** when those of the tensor
reductions and of the remaining alternatives are. -/
theorem fib7With_polyTime (hfibR : ComputableInPolyTime fibR encFibIn encCallSt)
    (hfibC : ComputableInPolyTime fibC encFibIn encCallSt)
    (hcore : ComputableInPolyTime core encCallSt encCore) :
    ComputableInPolyTime (fib7With fibR fibC core) encFibIn encCallSt := by
  unfold fib7With
  have hv : ComputableInPolyTime (fun x : FibIn => ordOf core x.1) encFibIn
      (encOption encCallSt) := (ordOf_polyTime hcore).comp (fst _ _)
  refine optionElimWithInput (value := fun x : FibIn => ordOf core x.1) (fallback := fibC)
    (body := fun x g' => fibR (g', x.2)) hv hfibC ?_
  exact hfibR.comp (g := fun q : FibIn × CallSt => (q.2, q.1.2))
    ((snd _ _).prod ((snd _ _).comp (fst _ _)))

end GroupIso.W12G7
