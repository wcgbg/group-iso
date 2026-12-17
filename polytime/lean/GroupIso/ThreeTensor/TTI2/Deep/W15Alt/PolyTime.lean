import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime

/-!
# Step G7: the case analysis of `tensor:affine-reduction` is computed in polynomial time

Not a section of the paper: the test (i) of `tensor:affine-direct-exits`, the comparisons
`callI`, `callP` and the algorithm `altOf C algJ alg2` (`TTI2/Deep/W15Alt/Defs.lean`) are computed in
polynomial time for every threshold constant `C ≥ W9Deep.lcC1`, when `algJ` and `alg2` are.
-/

namespace GroupIso.W15Alt

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime encBook)
open GroupIso.Deg2.Alg2 (affSub parQ encQData encQPar parQ_polyTime qtmtOfTuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (vecAddP vecNegP normVecP)
open GroupIso.W9Deep (gData jBasis zeroZ lcC1 qp_polyTime qx_polyTime qgens_polyTime
  gData_polyTime jBasis_polyTime tT tT_polyTime)
open GroupIso.W12G7 (withPts)
open GroupIso.W14G7P (AltOut encAlt)
open GroupIso.W11DeepT (encTCore)

/-! ### The direct test (i) -/

theorem qy_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.y) QTMTInst.enc
    QTMTInst.encFVec := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime)

theorem qN_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.N) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.1) _ _ by polytime)

theorem deltaL_polyTime : ComputableInPolyTime deltaL QTMTInst.enc (encList QTMTInst.encFVec) := by
  have hg := qgens_polyTime
  have hr : ComputableInPolyTime (fun I : QTMTInst => List.range I.gens.length) QTMTInst.enc
      (encList encUnary) := by polytime
  unfold deltaL
  refine mapWithInput (f := fun (I : QTMTInst) s => affSub (parQ I) (gData I s) I.x I.x) hr ?_
  let E2 := encPair QTMTInst.enc encUnary
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) E2 QTMTInst.enc := fst _ _
  have hpar : ComputableInPolyTime (fun q : QTMTInst × ℕ => parQ q.1) E2 encQPar :=
    parQ_polyTime.comp hI
  have hgd : ComputableInPolyTime (fun q : QTMTInst × ℕ => gData q.1 q.2) E2 encQData :=
    gData_polyTime
  have hx : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x) E2 QTMTInst.encFVec :=
    qx_polyTime.comp hI
  unfold affSub
  clear hg hr hI
  polytime

theorem wVec_polyTime : ComputableInPolyTime wVec QTMTInst.enc QTMTInst.encFVec := by
  have hp := qp_polyTime
  have hx := qx_polyTime
  have hy := qy_polyTime
  unfold wVec
  polytime

theorem exitIB_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (exitIB C) QTMTInst.enc encBool := by
  unfold exitIB
  refine allWithInput deltaL_polyTime ?_
  let E2 := encPair QTMTInst.enc QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1) E2 QTMTInst.enc := fst _ _
  have hp : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1.field.p) E2 encUnary :=
    qp_polyTime.comp hI
  have hn : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1.x.length) E2 encUnary := by
    have hx : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1.x) E2 QTMTInst.encFVec :=
      qx_polyTime.comp hI
    clear hp; polytime
  have hJ : ComputableInPolyTime (fun q : QTMTInst × FVec => jBasis C q.1) E2
      (encList QTMTInst.encFVec) := (jBasis_polyTime hC).comp hI
  exact FpLA.memSpan_polyTime.comp (g := fun q : QTMTInst × FVec =>
    (q.1.field.p, q.1.x.length, jBasis C q.1, q.2)) (hp.prod (hn.prod (hJ.prod (snd _ _))))

theorem wInB_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (wInB C) QTMTInst.enc encBool := by
  have hp := qp_polyTime
  have hn : ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary := by
    have hx := qx_polyTime
    clear hp; polytime
  have hJ := jBasis_polyTime hC
  exact FpLA.memSpan_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, I.x.length, jBasis C I, wVec I)) (hp.prod (hn.prod (hJ.prod wVec_polyTime)))

/-! ### Calls with new translations and points -/

theorem withPts_eq_tT (g : CallSt) (c : List FVec) (x y : FVec) :
    withPts g g.1.N c x y =
      (QTMTInst.equivTuple.symm (tT (QTMTInst.equivTuple g.1) g.1.N c x y), g.2) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c', x', y', budget⟩, bk⟩ := g
  simp [withPts, tT, QTMTInst.equivTuple, Function.comp_def]

/-- **A call with new translations and points is computed in polynomial time.** -/
theorem withPts_polyTime : ComputableInPolyTime
    (fun z : CallSt × List FVec × FVec × FVec => withPts z.1 z.1.1.N z.2.1 z.2.2.1 z.2.2.2)
    (encPair encCallSt (encPair (encList QTMTInst.encFVec)
      (encPair QTMTInst.encFVec QTMTInst.encFVec))) encCallSt := by
  let E := encPair encCallSt (encPair (encList QTMTInst.encFVec)
    (encPair QTMTInst.encFVec QTMTInst.encFVec))
  have hI : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.1.1) E
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec =>
      QTMTInst.equivTuple z.1.1) E encQT := tuple_polyTime.comp hI
  have hN : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.1.1.N) E
      (encList QTMTInst.encFVec) := qN_polyTime.comp hI
  have hc : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.2.1) E
      (encList QTMTInst.encFVec) := (fst _ _).comp (snd _ _)
  have hx : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.2.2.1) E
      QTMTInst.encFVec := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hy : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.2.2.2) E
      QTMTInst.encFVec := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableInPolyTime (fun z : CallSt × List FVec × FVec × FVec => z.1.2) E
      encBook := (snd _ _).comp (fst _ _)
  have := (qtmtOfTuple_polyTime.comp (tT_polyTime.comp
    (g := fun z : CallSt × List FVec × FVec × FVec =>
      (QTMTInst.equivTuple z.1.1, z.1.1.N, z.2.1, z.2.2.1, z.2.2.2))
    (ht.prod (hN.prod (hc.prod (hx.prod hy)))))).prod hb
  have e : (fun z : CallSt × List FVec × FVec × FVec => withPts z.1 z.1.1.N z.2.1 z.2.2.1 z.2.2.2) =
      fun z => (QTMTInst.equivTuple.symm (tT (QTMTInst.equivTuple z.1.1) z.1.1.N z.2.1 z.2.2.1
        z.2.2.2), z.1.2) := funext fun z => withPts_eq_tT z.1 _ _ _
  rw [e]
  exact this

theorem callI_polyTime : ComputableInPolyTime callI encCallSt encCallSt := by
  have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  exact withPts_polyTime.comp (g := fun g : CallSt => (g, deltaL g.1, zeroZ g.1, wVec g.1))
    (id'.prod ((deltaL_polyTime.comp h1).prod ((GroupIso.W9Deep.zeroZ_polyTime.comp h1).prod
      (wVec_polyTime.comp h1))))

theorem callP_polyTime : ComputableInPolyTime (fun z : CallSt × FVec × FVec => callP z.1 z.2.1 z.2.2)
    (encPair encCallSt (encPair QTMTInst.encFVec QTMTInst.encFVec)) encCallSt := by
  let E := encPair encCallSt (encPair QTMTInst.encFVec QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.1.1) E QTMTInst.enc :=
    (fst _ _).comp (fst _ _)
  have hp : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.1.1.field.p) E encUnary :=
    qp_polyTime.comp hI
  have hn : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.1.1.x.length) E encUnary := by
    have hx : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.1.1.x) E
        QTMTInst.encFVec := qx_polyTime.comp hI
    clear hp; polytime
  have hc : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.1.1.c) E
      (encList QTMTInst.encFVec) := GroupIso.W9Deep.qc_polyTime.comp hI
  have ha : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.2.1) E QTMTInst.encFVec :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableInPolyTime (fun z : CallSt × FVec × FVec => z.2.2) E QTMTInst.encFVec :=
    (snd _ _).comp (snd _ _)
  have hna : ComputableInPolyTime (fun z : CallSt × FVec × FVec =>
      normVecP z.1.1.field.p z.1.1.x.length z.2.1) E QTMTInst.encFVec :=
    GroupIso.Deg2.Alg2.FpA.normVecP_polyTime' hp hn ha
  have hnb : ComputableInPolyTime (fun z : CallSt × FVec × FVec =>
      normVecP z.1.1.field.p z.1.1.x.length z.2.2) E QTMTInst.encFVec :=
    GroupIso.Deg2.Alg2.FpA.normVecP_polyTime' hp hn hb
  unfold callP
  exact withPts_polyTime.comp (g := fun z : CallSt × FVec × FVec =>
    (z.1, z.1.1.c, normVecP z.1.1.field.p z.1.1.x.length z.2.1,
      normVecP z.1.1.field.p z.1.1.x.length z.2.2))
    ((fst _ _).prod (hc.prod (hna.prod hnb)))

/-! ### Outcomes -/

theorem ansOut_polyTime : ComputableInPolyTime ansOut QTMTInst.encOut encAlt := by
  unfold ansOut
  polytime

theorem paramOut_eq : paramOut = fun o => o.elim emptyOut fun q => (none, (none, [q.1], q.2)) :=
  funext fun o => by rcases o with _ | ⟨u, gs⟩ <;> rfl

theorem paramOut_polyTime : ComputableInPolyTime paramOut QTMTInst.encOut encAlt := by
  rw [paramOut_eq]
  unfold emptyOut
  polytime

/-- **The case analysis of `tensor:affine-reduction` is computed in polynomial time** when the
comparisons inside `J(Z)` and the remaining alternatives are. -/
theorem altOf_polyTime {C : ℕ} (hC : lcC1 ≤ C) {algJ : CallSt → GroupIso.TransOut}
    {alg2 : CallSt → PairOut} (hJ : ComputableInPolyTime algJ encCallSt QTMTInst.encOut)
    (h2 : ComputableInPolyTime alg2 encCallSt encPairOut) :
    ComputableInPolyTime (altOf C algJ alg2) encCallSt encAlt := by
  have h1 : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hE : ComputableInPolyTime (fun g : CallSt => exitIB C g.1) encCallSt encBool :=
    (exitIB_polyTime hC).comp h1
  have hW : ComputableInPolyTime (fun g : CallSt => wInB C g.1) encCallSt encBool :=
    (wInB_polyTime hC).comp h1
  have hA : ComputableInPolyTime (fun g : CallSt => ansOut (algJ (callI g))) encCallSt encAlt :=
    ansOut_polyTime.comp (hJ.comp callI_polyTime)
  have hEm : ComputableInPolyTime (fun _ : CallSt => emptyOut) encCallSt encAlt := const _
  have hab : ComputableInPolyTime (fun g : CallSt => ((alg2 g).2.1, (alg2 g).2.2)) encCallSt
      (encPair QTMTInst.encFVec QTMTInst.encFVec) := (snd _ _).comp h2
  have hP : ComputableInPolyTime
      (fun g : CallSt => paramOut (algJ (callP g (alg2 g).2.1 (alg2 g).2.2))) encCallSt encAlt :=
    paramOut_polyTime.comp (hJ.comp (callP_polyTime.comp
      (g := fun g : CallSt => (g, (alg2 g).2.1, (alg2 g).2.2)) (id'.prod hab)))
  have hv : ComputableInPolyTime (fun g : CallSt => (alg2 g).1) encCallSt (encOption encAlt) :=
    (fst _ _).comp h2
  have hel := optionElimWithInput (encC := encAlt) (value := fun g : CallSt => (alg2 g).1)
    (fallback := fun g => paramOut (algJ (callP g (alg2 g).2.1 (alg2 g).2.2)))
    (body := fun _ o => o) hv hP (snd _ _)
  unfold altOf
  exact ComputableInPolyTime.ite hE (ComputableInPolyTime.ite hW hA hEm) hel

end GroupIso.W15Alt
