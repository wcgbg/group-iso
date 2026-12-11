import GroupIso.ThreeTensor.TTI2.Deep.T.T4
import GroupIso.ThreeTensor.TTI2.Deep.T.CanonPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.SubTrPoly
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1

/-!
# Step T4: polynomial time

Not a section of the paper: Step T4 (`W12T.t4With can fr`, `tensor:tensor-reductions`) is computed in
polynomial time when the algorithm `can` of the canonical subspace and the algorithm `fr` of
`transport:frames` are (`t4With_polyTime`). The contractions at the unit vectors (`cMs`), their
padding (`padM`), the products `mvR` and the spans `eB` are list-level computations over `F_p`;
`xPerp` is a kernel computation (`FpLA.kernel`), and the subspace match is `W12T.subTr`
(`W12T.subTr_polyTime`).
-/

namespace GroupIso.W13Glue

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt compress compress_polyTime)
open GroupIso.Deg2.Alg2.FpA (elt vel unitV dotP elt_polyTime' dotP_polyTime' unitV_polyTime')
open GroupIso.W11DeepT (TCore encTCore cM cM_polyTime encCP)
open GroupIso.W5Deep (sgT sgT_polyTime)
open GroupIso.W12T (cMs padM mvR xB xPerp eB t4With subTr encSub)

/-- The parameters `(p, d₀, d₁, d₂, T)` of the contractions at the unit vectors. -/
abbrev encCMs : ℕ × ℕ × ℕ × ℕ × FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec)))

theorem cMs_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × ℕ × FVec => cMs q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encCMs
    (encList QTMTInst.encFMat) := by
  unfold cMs
  have hr : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ × FVec => List.range q.2.1) encCMs
      (encList encUnary) := by polytime
  refine mapWithInput (f := fun (q : ℕ × ℕ × ℕ × ℕ × FVec) (a : ℕ) =>
    cM q.1 q.2.1 q.2.2.1 q.2.2.2.1 (unitV q.2.1 a) q.2.2.2.2) hr ?_
  have hu : ComputableInPolyTime (fun z : (ℕ × ℕ × ℕ × ℕ × FVec) × ℕ => unitV z.1.2.1 z.2)
      (encPair encCMs encUnary) QTMTInst.encFVec :=
    unitV_polyTime' (by polytime) (by polytime)
  exact cM_polyTime.comp (g := fun z : (ℕ × ℕ × ℕ × ℕ × FVec) × ℕ =>
    (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, unitV z.1.2.1 z.2, z.1.2.2.2.2))
    (by clear hr; polytime)

theorem padM_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × FMat => padM q.1 q.2.1 q.2.2.1 q.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFMat := by
  unfold padM
  have h := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  polytime

theorem mvR_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × FMat × FVec => mvR q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFVec)))) QTMTInst.encFVec := by
  unfold mvR
  have h := GroupIso.Deg2.Alg2.FpA.dotP_polyTime
  polytime

/-- The encoding of `(p, d₁, d₂, Cs, X)`. -/
abbrev encEB : ℕ × ℕ × ℕ × List FMat × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encList QTMTInst.encFVec))))

theorem eB_polyTime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ × List FMat × List FVec => eB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    encEB (encList QTMTInst.encFVec) := by
  unfold eB
  have hC : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × List FMat × List FVec => q.2.2.2.1) encEB
      (encList QTMTInst.encFMat) := by polytime
  refine flatMapWithInput (f := fun (q : ℕ × ℕ × ℕ × List FMat × List FVec) (C : FMat) =>
    q.2.2.2.2.map (mvR q.1 q.2.1 q.2.2.1 C)) hC ?_
  have hX : ComputableInPolyTime (fun z : (ℕ × ℕ × ℕ × List FMat × List FVec) × FMat =>
      z.1.2.2.2.2) (encPair encEB QTMTInst.encFMat) (encList QTMTInst.encFVec) := by polytime
  refine mapWithInput (f := fun (z : (ℕ × ℕ × ℕ × List FMat × List FVec) × FMat) (x : FVec) =>
    mvR z.1.1 z.1.2.1 z.1.2.2.1 z.2 x) hX ?_
  exact mvR_polyTime.comp (g := fun w : ((ℕ × ℕ × ℕ × List FMat × List FVec) × FMat) × FVec =>
    (w.1.1.1, w.1.1.2.1, w.1.1.2.2.1, w.1.2, w.2)) (by clear hC hX; polytime)

theorem coreOf_polyTime : ComputableInPolyTime (fun z : ℕ × TransOut => GroupIso.W12T.coreOf z.1 z.2)
    (encPair encUnary QTMTInst.encOut) encTCore := by
  have hc := compress_polyTime sgT_polyTime
  unfold GroupIso.W12T.coreOf
  refine optionElimWithInput (value := fun z : ℕ × TransOut => z.2)
    (fallback := fun _ => ((some none, [], []) : TCore))
    (body := fun z r => ((none, [r.1], compress sgT z.1 r.2) : TCore)) (snd _ _) (const _) ?_
  have hw : ComputableInPolyTime (fun w : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => w)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair (encList encUnary)
        (encList (encList encUnary))))
      (encPair (encPair encUnary QTMTInst.encOut) (encPair (encList encUnary)
        (encList (encList encUnary)))) := id'
  have h1 : ComputableInPolyTime (fun w : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => w.1.1)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair (encList encUnary)
        (encList (encList encUnary)))) encUnary := (fst _ _).comp (fst _ _)
  have h2 : ComputableInPolyTime (fun w : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => w.2.2)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair (encList encUnary)
        (encList (encList encUnary)))) encPermLs := (snd _ _).comp (snd _ _)
  have h3 : ComputableInPolyTime (fun w : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => w.2.1)
      (encPair (encPair encUnary QTMTInst.encOut) (encPair (encList encUnary)
        (encList (encList encUnary)))) (encList encUnary) := (fst _ _).comp (snd _ _)
  have hk := hc.comp (g := fun w : (ℕ × TransOut) × (List ℕ × List (List ℕ)) => (w.1.1, w.2.2))
    (h1.prod h2)
  exact (const _).prod ((cons' h3 (const [])).prod hk)

section Algs

variable {can : ℕ × ℕ × ℕ × List FMat → List FVec}
  (hcan : ComputableInPolyTime can GroupIso.W12T.encCanIn (encList QTMTInst.encFVec))
  {fr : FramesInst → TransOut} (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut)

include hcan in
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
  have hM := cMs_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d 0, z.1.d 1, z.1.d 2, z.2)) (hp.prod (h0.prod (h1.prod (h2.prod hT))))
  have hn := unary_add' h2 h1
  have hP : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (cMs z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2).map
        (padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2)))
      (encPair QTMTInst.enc QTMTInst.encFVec) (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (z : QTMTInst × FVec) (C : FMat) =>
      padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2) C) hM ?_
    exact padM_polyTime.comp (g := fun w : (QTMTInst × FVec) × FMat =>
      (w.1.1.d 2 + w.1.1.d 1, w.1.1.d 1, w.1.1.d 2, w.2))
      ((hn.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod ((h2.comp (fst _ _)).prod (snd _ _))))
  have hc := hcan.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, z.1.d 2 + z.1.d 1, z.1.budget,
      (cMs z.1.field.p (z.1.d 0) (z.1.d 1) (z.1.d 2) z.2).map
        (padM (z.1.d 2 + z.1.d 1) (z.1.d 1) (z.1.d 2)))) (hp.prod (hn.prod (hb.prod hP)))
  unfold xB
  refine mapWithInput (f := fun (z : QTMTInst × FVec) (v : FVec) => v.take (z.1.d 2)) hc ?_
  have h2' := h2.comp (fst (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec)
  clear hI hp h0 h1 hb hT hM hn hP hc hcan
  polytime

theorem xPerp_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × List FVec => xPerp z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec))) (encList QTMTInst.encFVec) := by
  unfold xPerp
  have h := FpLA.kernel_polyTime
  polytime

include hcan hfr in
/-- **Step T4 is computed in polynomial time** when the algorithm of the canonical subspace and
the algorithm of `transport:frames` are. -/
theorem t4With_polyTime : ComputableInPolyTime (t4With can fr) encCallSt encTCore := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := GroupIso.Deg2.Alg.tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp hI
  have hxB := xB_polyTime hcan
  have bx := hxB.comp (g := fun f : CallSt => (f.1, f.1.x)) (hI.prod hx)
  have byy := hxB.comp (g := fun f : CallSt => (f.1, f.1.y)) (hI.prod hy)
  have px := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 2, xB can f.1 f.1.x))
    (hp.prod (h2.prod bx))
  have py := xPerp_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 2, xB can f.1 f.1.y))
    (hp.prod (h2.prod byy))
  have cx := cMs_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 0, f.1.d 1, f.1.d 2, f.1.x))
    (hp.prod (h0.prod (h1.prod (h2.prod hx))))
  have cy := cMs_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 0, f.1.d 1, f.1.d 2, f.1.y))
    (hp.prod (h0.prod (h1.prod (h2.prod hy))))
  have ex := eB_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 1, f.1.d 2,
    cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x, xB can f.1 f.1.x))
    (hp.prod (h1.prod (h2.prod (cx.prod bx))))
  have ey := eB_polyTime.comp (g := fun f : CallSt => (f.1.field.p, f.1.d 1, f.1.d 2,
    cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y, xB can f.1 f.1.y))
    (hp.prod (h1.prod (h2.prod (cy.prod byy))))
  have s1 := (GroupIso.W12T.subTr_polyTime hfr 1).comp (g := fun f : CallSt => (f.1,
    eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
      (xB can f.1 f.1.x),
    eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
      (xB can f.1 f.1.y))) (hI.prod (ex.prod ey))
  have s2 := (GroupIso.W12T.subTr_polyTime hfr 2).comp (g := fun f : CallSt => (f.1,
    xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x), xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y)))
    (hI.prod (px.prod py))
  have o1 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 1
    (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
      (xB can f.1 f.1.x))
    (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
      (xB can f.1 f.1.y)))) (hm.prod s1)
  have o2 := coreOf_polyTime.comp (g := fun f : CallSt => (f.1.m, subTr fr f.1 2
    (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x))
    (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y)))) (hm.prod s2)
  have hl := (length_list _).comp px
  have hb : ComputableInPolyTime
      (fun f : CallSt => (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x)).length == 0)
      encCallSt encBool := unary_beq hl (const _)
  have e : t4With can fr = fun f : CallSt =>
      if ((xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x)).length == 0) = true then
        GroupIso.W12T.coreOf f.1.m (subTr fr f.1 1
          (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.x)
            (xB can f.1 f.1.x))
          (eB f.1.field.p (f.1.d 1) (f.1.d 2) (cMs f.1.field.p (f.1.d 0) (f.1.d 1) (f.1.d 2) f.1.y)
            (xB can f.1 f.1.y)))
      else GroupIso.W12T.coreOf f.1.m (subTr fr f.1 2
        (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.x))
        (xPerp f.1.field.p (f.1.d 2) (xB can f.1 f.1.y))) := by
    funext f
    unfold t4With
    congr 1
    simp [List.isEmpty_iff, List.length_eq_zero_iff]
  rw [e]
  exact ite' hb o1 o2

end Algs

end GroupIso.W13Glue
