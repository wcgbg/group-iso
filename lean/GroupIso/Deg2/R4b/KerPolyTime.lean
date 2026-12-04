import GroupIso.Deg2.R4b.KerBack
import GroupIso.Deg2.Alg2.Flag

/-!
# Steps L1 and L3 in polynomial time

The kernel generators (`kerGens`), the new call (`tkOf`) and the restoration (`tkBack`) are
computable in polynomial time, given polynomial-time membership, pointwise stabilizer,
`struct:additive-kernel` and succinct generating set algorithms. The joint permutation action
has degree `p^{Σ d_i} + m ≤ budget + m`, polynomial in the input (the budget is in unary).
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4
  GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.GroupIsoSec (AddKerInst)
open GroupIso.GroupIsoSec.AddKer (wordN coefK)

/-! ### Fields of an instance -/

theorem qp_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.field.p) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).1.1)
    QTMTInst.enc encUnary by polytime)

theorem qm_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.m) QTMTInst.enc encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.1)
    QTMTInst.enc encUnary by polytime)

theorem qgens_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.gens) QTMTInst.enc
    encPermLs := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.1)
    QTMTInst.enc encPermLs by polytime)

theorem qdims_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.dims) QTMTInst.enc
    (encList encUnary) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.1)
    QTMTInst.enc (encList encUnary) by polytime)

theorem qP_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.P) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.1)
    QTMTInst.enc (encList QTMTInst.encFVec) by polytime)

theorem qx_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.x) QTMTInst.enc
    QTMTInst.encFVec := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.1)
    QTMTInst.enc QTMTInst.encFVec by polytime)

theorem qy_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.y) QTMTInst.enc
    QTMTInst.encFVec := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.1)
    QTMTInst.enc QTMTInst.encFVec by polytime)

theorem qbud_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.budget) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.2)
    QTMTInst.enc encUnary by polytime)

/-! ### The kernel generators -/

theorem dimSum_polyTime : ComputableInPolyTime dimSum (encList encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun ds : List ℕ => ds.flatMap List.range) (encList encUnary)
      (encList encUnary) :=
    flatMapWithInput (f := fun (_ : List ℕ) (d : ℕ) => List.range d) id'
      (by polytime)
  exact (ComputableInPolyTime.length encUnary (encL := encList encUnary)).comp h1

theorem sumShapeT_polyTime : ComputableInPolyTime sumShapeT encUnary encShapeT := by
  unfold sumShapeT
  polytime

theorem genData_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => genData q.1 q.2)
    (encPair QTMTInst.enc encUnary) encQData := by
  have h1 : ComputableInPolyTime (fun z : List QData × ℕ => z.1.getD z.2 ([], [], []))
      (encPair (encList encQData) encUnary) encQData := by
    polytime
  exact h1.comp (g := fun q : QTMTInst × ℕ => (qGenData q.1, q.2))
    ((qGenData_polyTime.comp (fst _ _)).prod (snd _ _))

theorem bdGen_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => bdGen q.1 q.2)
    (encPair QTMTInst.enc encUnary) encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) (encPair QTMTInst.enc encUnary)
    QTMTInst.enc := fst _ _
  have hg := genData_polyTime
  have hdims := qdims_polyTime.comp hI
  have hlen : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encUnary) encUnary := by
    polytime
  unfold bdGen
  exact tensorMatP_polyTime' (qp_polyTime.comp hI) (dimSum_polyTime.comp hdims) hdims
    ((fst _ _).comp hg) ((fst _ _).comp ((snd _ _).comp hg))
    (sumShapeT_polyTime.comp (hlen.comp hdims))

theorem jointGens_polyTime : ComputableInPolyTime jointGens QTMTInst.enc encPermLs := by
  have hbody : ComputableInPolyTime (fun q : QTMTInst × ℕ =>
      pairPermK q.1.field.p (dimSum q.1.dims) q.1.budget q.1.m (bdGen q.1 q.2, q.1.gens.getD q.2 []))
      (encPair QTMTInst.enc encUnary) (encList encUnary) := by
    have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) (encPair QTMTInst.enc encUnary)
      QTMTInst.enc := fst _ _
    have hpar : ComputableInPolyTime (fun q : QTMTInst × ℕ =>
        (q.1.field.p, dimSum q.1.dims, q.1.budget, q.1.m)) (encPair QTMTInst.enc encUnary)
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
      (qp_polyTime.comp hI).prod ((dimSum_polyTime.comp (qdims_polyTime.comp hI)).prod
        ((qbud_polyTime.comp hI).prod (qm_polyTime.comp hI)))
    have hg : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.gens.getD q.2 [])
        (encPair QTMTInst.enc encUnary) encPermL := by
      have h1 : ComputableInPolyTime (fun z : List (List ℕ) × ℕ => z.1.getD z.2 [])
          (encPair encPermLs encUnary) encPermL := by polytime
      exact h1.comp (g := fun q : QTMTInst × ℕ => (q.1.gens, q.2))
        ((qgens_polyTime.comp hI).prod (snd _ _))
    exact pairPermK_polyTime.comp (g := fun q : QTMTInst × ℕ =>
      ((q.1.field.p, dimSum q.1.dims, q.1.budget, q.1.m), (bdGen q.1 q.2, q.1.gens.getD q.2 [])))
      (hpar.prod (bdGen_polyTime.prod hg))
  have hl : ComputableInPolyTime (fun I : QTMTInst => List.range I.gens.length) QTMTInst.enc
      (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun l : List (List ℕ) => List.range l.length) encPermLs
        (encList encUnary) := by polytime
    exact h1.comp qgens_polyTime
  exact mapWithInput (f := fun (I : QTMTInst) (j : ℕ) =>
    pairPermK I.field.p (dimSum I.dims) I.budget I.m (bdGen I j, I.gens.getD j [])) hl hbody

theorem nVec_polyTime : ComputableInPolyTime nVec QTMTInst.enc encUnary := by
  have h1 : ComputableInPolyTime (fun I : QTMTInst => allVecs I.field.p (dimSum I.dims) I.budget)
      QTMTInst.enc (encList QTMTInst.encFVec) :=
    allVecs_polyTime' qp_polyTime (dimSum_polyTime.comp qdims_polyTime) qbud_polyTime
  exact (ComputableInPolyTime.length QTMTInst.encFVec (encL := encList QTMTInst.encFVec)).comp h1

theorem jointGrp_polyTime : ComputableInPolyTime jointGrp QTMTInst.enc PermGrp.enc := by
  have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h1 : ComputableInPolyTime (fun I : QTMTInst => (nVec I + I.m, jointGens I)) QTMTInst.enc
      (encPair encUnary encPermLs) := by
    have ha : ComputableInPolyTime (fun z : ℕ × ℕ => z.1 + z.2) (encPair encUnary encUnary)
        encUnary := by polytime
    exact (ha.comp (g := fun I : QTMTInst => (nVec I, I.m)) (nVec_polyTime.prod qm_polyTime)).prod
      jointGens_polyTime
  exact h2.comp h1

section Algs

variable {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut)

include hpwsPT in
theorem kerGens_polyTime : ComputableInPolyTime (kerGens pws) QTMTInst.enc encPermLs := by
  have h1 : ComputableInPolyTime (fun I : QTMTInst => pws (jointGrp I, List.range (nVec I)))
      QTMTInst.enc encElemsOut := by
    have hr : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
      polytime
    exact hpwsPT.comp (g := fun I : QTMTInst => (jointGrp I, List.range (nVec I)))
      (jointGrp_polyTime.prod (hr.comp nVec_polyTime))
  have h2 : ComputableInPolyTime (fun I : QTMTInst => (pws (jointGrp I, List.range (nVec I))).1)
      QTMTInst.enc encPermLs := (fst _ _).comp h1
  exact mapWithInput (f := fun (I : QTMTInst) (l : List ℕ) => projL (nVec I) l) h2
    (projL_polyTime.comp (g := fun q : QTMTInst × List ℕ => (nVec q.1, q.2))
      ((nVec_polyTime.comp (fst _ _)).prod (snd _ _)))

include hmembPT hpwsPT in
theorem kerC_polyTime : ComputableInPolyTime (kerC memb pws) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  unfold kerC
  exact mapWithInput (f := fun (I : QTMTInst) (l : List ℕ) => (elemData memb I l).2.2)
    (kerGens_polyTime hpwsPT)
    ((snd _ _).comp ((snd _ _).comp (elemData_polyTime' hmembPT (fst _ _) (snd _ _))))

include hmembPT hpwsPT in
theorem newP_polyTime : ComputableInPolyTime (newP memb pws) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have hb := FpLA.spanBasis_polyTime
  have hlen : ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary :=
    (ComputableInPolyTime.length QTMTInst.encElt (encL := QTMTInst.encFVec)).comp qx_polyTime
  have happ : ComputableInPolyTime (fun I : QTMTInst => I.P ++ kerC memb pws I) QTMTInst.enc
      (encList QTMTInst.encFVec) :=
    (ComputableInPolyTime.listAppend QTMTInst.encFVec).comp
      (g := fun I : QTMTInst => (I.P, kerC memb pws I)) (qP_polyTime.prod
        (kerC_polyTime hmembPT hpwsPT))
  unfold newP
  exact hb.comp (g := fun I : QTMTInst => (I.field.p, I.x.length, I.P ++ kerC memb pws I))
    (qp_polyTime.prod (hlen.prod happ))

include hmembPT hpwsPT in
/-- **Step L1 is computable in polynomial time.** -/
theorem tkOf_polyTime : ComputableInPolyTime (tkOf memb pws) encCallSt encCallSt := by
  unfold tkOf
  exact quotCall_polyTime' ComputableInPolyTime.id'
    ((newP_polyTime hmembPT hpwsPT).comp (fst _ _))

end Algs

/-! ### Quotient coordinates and corrections -/

theorem annP_polyTime : ComputableInPolyTime annP QTMTInst.enc (encList QTMTInst.encFVec) := by
  have hk := FpLA.kernel_polyTime
  have hlenP : ComputableInPolyTime (fun I : QTMTInst => I.P.length) QTMTInst.enc encUnary :=
    (ComputableInPolyTime.length QTMTInst.encFVec (encL := encList QTMTInst.encFVec)).comp
      qP_polyTime
  have hlen : ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary :=
    (ComputableInPolyTime.length QTMTInst.encElt (encL := QTMTInst.encFVec)).comp qx_polyTime
  unfold annP annL
  exact hk.comp (g := fun I : QTMTInst => (I.field.p, I.P.length, I.x.length, I.P))
    (qp_polyTime.prod (hlenP.prod (hlen.prod qP_polyTime)))

theorem projP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => projP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  have := dotP_polyTime
  have := md_polyTime
  unfold projP
  polytime

theorem projQ_polyTime : ComputableInPolyTime
    (fun q : QTMTInst × FVec => projP q.1.field.p q.1.x.length (annP q.1) q.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  have hlen : ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc encUnary :=
    (ComputableInPolyTime.length QTMTInst.encElt (encL := QTMTInst.encFVec)).comp qx_polyTime
  exact projP_polyTime.comp (g := fun q : QTMTInst × FVec =>
    (q.1.field.p, q.1.x.length, annP q.1, q.2))
    ((qp_polyTime.comp hI).prod ((hlen.comp hI).prod ((annP_polyTime.comp hI).prod (snd _ _))))

section Algs2

variable {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut)

include hmembPT hpwsPT in
theorem akInst_polyTime : ComputableInPolyTime (akInst memb pws) QTMTInst.enc AddKerInst.enc := by
  have h3 : ComputableInPolyTime AddKerInst.equivTuple.symm
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) AddKerInst.enc :=
    of_eq fun t => by simp only [AddKerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heta : ComputableInPolyTime (fun I : QTMTInst =>
      (kerC memb pws I).map (projP I.field.p I.x.length (annP I))) QTMTInst.enc
      (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (I : QTMTInst) (v : FVec) => projP I.field.p I.x.length (annP I) v)
      (kerC_polyTime hmembPT hpwsPT) projQ_polyTime
  have hlenA : ComputableInPolyTime (fun I : QTMTInst => (annP I).length) QTMTInst.enc
      encUnary :=
    (ComputableInPolyTime.length QTMTInst.encFVec (encL := encList QTMTInst.encFVec)).comp
      annP_polyTime
  have h4 : ComputableInPolyTime (fun I : QTMTInst => (I.m, kerGens pws I, I.field.p,
      (annP I).length, (kerC memb pws I).map (projP I.field.p I.x.length (annP I))))
      QTMTInst.enc (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) :=
    qm_polyTime.prod ((kerGens_polyTime hpwsPT).prod (qp_polyTime.prod (hlenA.prod heta)))
  exact h3.comp h4

theorem corrK_polyTime : ComputableInPolyTime
    (fun q : (QTMTInst × AddKerInst.Out) × FVec => corrK q.1.2 q.1.1 q.2)
    (encPair (encPair QTMTInst.enc AddKerInst.encOut) QTMTInst.encFVec) encPermL := by
  have hI : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × FVec => q.1.1)
      (encPair (encPair QTMTInst.enc AddKerInst.encOut) QTMTInst.encFVec) QTMTInst.enc :=
    (fst _ _).comp (fst _ _)
  have hao : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × FVec => q.1.2)
      (encPair (encPair QTMTInst.enc AddKerInst.encOut) QTMTInst.encFVec) AddKerInst.encOut :=
    (snd _ _).comp (fst _ _)
  have hlenA : ComputableInPolyTime (fun I : QTMTInst => (annP I).length) QTMTInst.enc
      encUnary :=
    (ComputableInPolyTime.length QTMTInst.encFVec (encL := encList QTMTInst.encFVec)).comp
      annP_polyTime
  have hpr : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × FVec =>
      projP q.1.1.field.p q.1.1.x.length (annP q.1.1) q.2)
      (encPair (encPair QTMTInst.enc AddKerInst.encOut) QTMTInst.encFVec) QTMTInst.encFVec :=
    projQ_polyTime.comp (g := fun q : (QTMTInst × AddKerInst.Out) × FVec => (q.1.1, q.2))
      (hI.prod (snd _ _))
  have hc : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × FVec =>
      coefK q.1.1.field.p (annP q.1.1).length q.1.2.1
        (projP q.1.1.field.p q.1.1.x.length (annP q.1.1) q.2))
      (encPair (encPair QTMTInst.enc AddKerInst.encOut) QTMTInst.encFVec) (encList encUnary) :=
    GroupIso.GroupIsoSec.AddKer.coefK_polyTime' (qp_polyTime.comp hI) (hlenA.comp hI)
      ((fst _ _).comp hao) hpr
  unfold corrK
  exact GroupIso.GroupIsoSec.AddKer.wordN_polyTime' (qm_polyTime.comp hI)
    ((fst _ _).comp ((snd _ _).comp hao)) hc

include hmembPT in
theorem fixL_polyTime : ComputableInPolyTime
    (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) => fixL memb q.1.2 q.1.1 q.2.1 q.2.2)
    (encPair (encPair QTMTInst.enc AddKerInst.encOut) (encPair encPermL QTMTInst.encFVec))
    encPermL := by
  set E := encPair (encPair QTMTInst.enc AddKerInst.encOut) (encPair encPermL QTMTInst.encFVec)
  have hI : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) => q.1.1)
      E QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hl : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) => q.2.1)
      E encPermL := (fst _ _).comp (snd _ _)
  have hz : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) => q.2.2)
      E QTMTInst.encFVec := (snd _ _).comp (snd _ _)
  have haff : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) =>
      affSub (parQ q.1.1) (elemData memb q.1.1 q.2.1) q.1.1.x q.2.2) E QTMTInst.encFVec := by
    have h1 := elemData_polyTime' hmembPT hI hl
    have h3 := parQ_polyTime.comp hI
    have h4 := qx_polyTime.comp hI
    unfold affSub
    clear hmembPT hl
    polytime
  have hk : ComputableInPolyTime (fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) =>
      corrK q.1.2 q.1.1 (affSub (parQ q.1.1) (elemData memb q.1.1 q.2.1) q.1.1.x q.2.2)) E
      encPermL :=
    corrK_polyTime.comp (g := fun q : (QTMTInst × AddKerInst.Out) × (List ℕ × FVec) =>
      (q.1, affSub (parQ q.1.1) (elemData memb q.1.1 q.2.1) q.1.1.x q.2.2)) ((fst _ _).prod haff)
  have hm := qm_polyTime.comp hI
  unfold fixL
  exact permMulL_polyTime' hm (permInvL_polyTime' hm hk) hl

end Algs2

/-! ### Step L3 -/

section Back

variable {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}
  {ak : AddKerInst → AddKerInst.Out} {sg : ℕ × List (List ℕ) → List ℕ}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut)
  (hakPT : ComputableInPolyTime ak AddKerInst.enc AddKerInst.encOut)
  (hsgPT : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary))

include hmembPT hpwsPT hakPT hsgPT in
/-- **Step L3 is computable in polynomial time.** -/
theorem tkBack_polyTime : ComputableInPolyTime (tkBack memb pws ak sg)
    (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut := by
  set E := encPair (encPair encCallSt QTMTInst.encOut) (encPair encPermL encPermLs)
  have hI : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      q.1.1.1) E QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hao : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      ak (akInst memb pws q.1.1.1)) E AddKerInst.encOut :=
    hakPT.comp ((akInst_polyTime hmembPT hpwsPT).comp hI)
  have hIao := hI.prod hao
  have hfix := fixL_polyTime hmembPT
  have hw : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 q.2.1 q.1.1.1.y) E encPermL :=
    hfix.comp (g := fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      ((q.1.1.1, ak (akInst memb pws q.1.1.1)), (q.2.1, q.1.1.1.y)))
      (hIao.prod (((fst _ _).comp (snd _ _)).prod (qy_polyTime.comp hI)))
  have hgs : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2.map fun g => fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 g q.1.1.1.x) E
      encPermLs := by
    refine mapWithInput (f := fun (q : (CallSt × TransOut) × (List ℕ × List (List ℕ)))
      (g : List ℕ) => fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 g q.1.1.1.x)
      ((snd _ _).comp (snd _ _)) ?_
    have hq : ComputableInPolyTime (fun r : ((CallSt × TransOut) × (List ℕ × List (List ℕ))) ×
        List ℕ => r.1) (encPair E encPermL) E := fst _ _
    exact hfix.comp (g := fun r : ((CallSt × TransOut) × (List ℕ × List (List ℕ))) × List ℕ =>
      ((r.1.1.1.1, ak (akInst memb pws r.1.1.1.1)), (r.2, r.1.1.1.1.x)))
      ((hIao.comp hq).prod ((snd _ _).prod (qx_polyTime.comp (hI.comp hq))))
  have hall : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      (q.2.2.map fun g => fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 g q.1.1.1.x) ++
        (ak (akInst memb pws q.1.1.1)).2.2) E encPermLs :=
    (ComputableInPolyTime.listAppend encPermL).comp (hgs.prod
      ((snd _ _).comp ((snd _ _).comp hao)))
  have hc : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      compress sg q.1.1.1.m ((q.2.2.map fun g => fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 g
        q.1.1.1.x) ++ (ak (akInst memb pws q.1.1.1)).2.2)) E encPermLs :=
    (compress_polyTime hsgPT).comp (g := fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      (q.1.1.1.m, (q.2.2.map fun g => fixL memb (ak (akInst memb pws q.1.1.1)) q.1.1.1 g
        q.1.1.1.x) ++ (ak (akInst memb pws q.1.1.1)).2.2)) ((qm_polyTime.comp hI).prod hall)
  unfold tkBack
  exact optionMapWithInput (value := fun x : CallSt × TransOut => x.2)
    (f := fun (x : CallSt × TransOut) (wg : List ℕ × List (List ℕ)) =>
      (fixL memb (ak (akInst memb pws x.1.1)) x.1.1 wg.1 x.1.1.y,
        compress sg x.1.1.m ((wg.2.map fun g => fixL memb (ak (akInst memb pws x.1.1)) x.1.1 g
          x.1.1.x) ++ (ak (akInst memb pws x.1.1)).2.2)))
    (snd _ _) (hw.prod hc)

end Back

end GroupIso.Deg2.R4b
