import GroupIso.ThreeTensor.TTI2.Deep.G4.Step
import GroupIso.ThreeTensor.TTI2.Deep.G1.PolyG1

/-!
# Step G4: polynomial time of the decomposition and the stabilizer test

Not a section of the paper: the computations of `TTI2/Deep/G4/Find.lean` and the stabilizer test
of `TTI2/Deep/G4/Orbit.lean` are polynomial-time, from `thm:group-1` (`MatrixGroup.thm_group_1`),
linear algebra over `F_p` and the cited membership algorithm (`GroupIso.Cited.sims71_membership`).
-/

namespace GroupIso.W5Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.MatrixGroup (MatGrpInst encFlagOut)
open GroupIso.Deg2.Alg (CallSt encCallSt tuple_polyTime permMulL permInvL permMulL_polyTime'
  permInvL_polyTime')
open GroupIso.Deg2.Alg2 (elemData encQData)
open GroupIso.Deg2.Alg2.FpA (matVecP)
open GroupIso.W4Deep (qP_polyTime qd_polyTime qbud_polyTime qReps_polyTime gensK_polyTime
  membA membA_polyTime gensK)

/-! ### Accessors -/

/-- The first matching position of an input-dependent predicate, in unary (as
`W4Cl.findIdxWithInput'`). -/
theorem findIdxWithInput4 {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {pred : α → β → Bool}
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encPair enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).findIdx (pred a)) enc encUnary := by
  have h := (idxOf encBool).comp ((mapWithInput hx hp).prod (const true))
  simpa [List.idxOf, List.findIdx_map, Function.comp_def] using h

theorem pairsN_polyTime4 : ComputableInPolyTime (fun x : ℕ × ℕ => GroupIso.W4Cl.pairsN x.1 x.2)
    (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  unfold GroupIso.W4Cl.pairsN
  polytime

theorem qm_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.m) QTMTInst.enc encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.1) _ _ by
    polytime)

theorem qgens_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.gens) QTMTInst.enc
    encPermLs := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.1) _ _ by
    polytime)

/-! ### The decomposition -/

theorem matK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => matK I k)
    QTMTInst.enc MatGrpInst.enc := by
  have hs : ComputableInPolyTime MatGrpInst.equivTuple.symm MatGrpInst.encTuple MatGrpInst.enc :=
    of_eq fun _ => rfl
  exact hs.comp (g := fun I : QTMTInst => (I.field.p, I.d k, gensK I k, I.budget))
    (qP_polyTime.prod ((qd_polyTime k).prod ((gensK_polyTime k).prod qbud_polyTime)))

theorem blocksK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => blocksK I k)
    QTMTInst.enc (encList (encList QTMTInst.encFVec)) := by
  have h := flagA_polyTime.comp (matK_polyTime k)
  have h2 : ComputableInPolyTime (fun I : QTMTInst => (flagA (matK I k)).2) QTMTInst.enc
      (encList (encList (encList QTMTInst.encFVec))) := (snd _ _).comp h
  exact listGetDWithInput h2 (const 0) []

theorem imprimB_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => imprimB I k)
    QTMTInst.enc encBool := by
  have h := blocksK_polyTime k
  unfold imprimB
  polytime

theorem findK4_ite (I : QTMTInst) : findK4 I =
    if imprimB I 0 then some 0 else if imprimB I 1 then some 1 else if imprimB I 2 then some 2
    else none := rfl

theorem subL_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => subL I k)
    QTMTInst.enc (encList QTMTInst.encFVec) := by
  have h := blocksK_polyTime k
  have ht : ComputableInPolyTime (fun I : QTMTInst =>
      ((blocksK I k).take ((blocksK I k).length / 2)).flatten) QTMTInst.enc
      (encList QTMTInst.encFVec) := by
    have h1 := listTakeWithInput h (by polytime : ComputableInPolyTime
      (fun I : QTMTInst => (blocksK I k).length / 2) QTMTInst.enc encUnary)
    exact (flatten QTMTInst.encFVec).comp h1
  exact FpLA.spanBasis_polyTime.comp (g := fun I : QTMTInst => (I.field.p, I.d k,
    ((blocksK I k).take ((blocksK I k).length / 2)).flatten)) (qP_polyTime.prod
      ((qd_polyTime k).prod ht))

/-! ### The stabilizer test -/

theorem inD4_polyTime (k : ℕ) : ComputableInPolyTime (fun z : QTMTInst × List ℕ => inD4 z.1 k z.2)
    (encPair QTMTInst.enc encPermL) encBool := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List ℕ => z.1)
      (encPair QTMTInst.enc encPermL) QTMTInst.enc := fst _ _
  have hL := (subL_polyTime k).comp hI
  have hed := GroupIso.Deg2.Alg2.elemData_polyTime' membA_polyTime hI (snd _ _)
  have hM : ComputableInPolyTime (fun z : QTMTInst × List ℕ => (elemData membA z.1 z.2).1.getD k [])
      (encPair QTMTInst.enc encPermL) QTMTInst.encFMat :=
    listGetDWithInput ((fst _ _).comp hed) (const k) []
  have hp := qP_polyTime.comp hI
  have hd := (qd_polyTime k).comp hI
  let E := encPair QTMTInst.enc encPermL
  have htest : ComputableInPolyTime (fun q : (QTMTInst × List ℕ) × FVec =>
      FpLA.memSpan q.1.1.field.p (q.1.1.d k) (subL q.1.1 k)
        (matVecP q.1.1.field.p (q.1.1.d k) ((elemData membA q.1.1 q.1.2).1.getD k []) q.2))
      (encPair E QTMTInst.encFVec) encBool := by
    have h1 := fst E QTMTInst.encFVec
    have hmv := GroupIso.Deg2.Alg2.FpA.matVecP_polyTime' (hp.comp h1) (hd.comp h1) (hM.comp h1)
      (snd E QTMTInst.encFVec)
    exact FpLA.memSpan_polyTime.comp (g := fun q : (QTMTInst × List ℕ) × FVec =>
      (q.1.1.field.p, q.1.1.d k, subL q.1.1 k,
        matVecP q.1.1.field.p (q.1.1.d k) ((elemData membA q.1.1 q.1.2).1.getD k []) q.2))
      ((hp.comp h1).prod ((hd.comp h1).prod ((hL.comp h1).prod hmv)))
  unfold inD4
  exact allWithInput hL htest

end GroupIso.W5Deep
