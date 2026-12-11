import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupPoly

/-!
# The mixed general-linear pattern: the projected tuple tests in polynomial time

The projected tuple tests of `TTI2/Deep/W21PGL/GAlg.lean` are computed in polynomial time
(`tupMG_polyTime`), as in `TTI2/Deep/W18Paired/TupPoly.lean`: at most `budget⁶` listed triples of
marks of the shape of the orientation, and for each one the generators of `U_v` and `X_v`, rank and
membership tests over `F_p`, `d_j` linear systems for the projection `P_v`, the closure
`Alg2.envBasis` of the generators, one call of `struct:algebra` (`Cited.ron90_quotient`, through
`W15T23.quotA`) and the annihilator dimensions of its field factors (`W15T23.tstQ`).

Not a section of the paper.
-/

namespace GroupIso.W21PGL

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (unitV unitV_polyTime' dotP colL)
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qbudget_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime')
open GroupIso.ThreeTensor.Alg2 (envBasis_polyTime)
open GroupIso.W16Pair (pairB)
open GroupIso.W17Bal (encIT pairBal_polyTime n0L n0L_polyTime kAll kAll_polyTime kMats
  kMats_polyTime opBL_polyTime' needT needT_polyTime)
open GroupIso.W18Paired (colsM_polyTime' mapNil_polyTime' rankL_polyTime' stabL_polyTime'
  mulVL_polyTime' uGen_polyTime wRows_polyTime uGen wRows mulVL colsM stabL)

/-- The encoding of a mark. -/
noncomputable abbrev encMG : MLG ↪ List Bool := encPair encFVec (encPair encFVec encFVec)

/-- The encoding of a triple of marks. -/
noncomputable abbrev encTriG : TriG ↪ List Bool := encPair encMG (encPair encMG encMG)

/-- The encoding of a call, a listed vector and a triple of marks. -/
noncomputable abbrev encITG : (QTMTInst × FVec) × TriG ↪ List Bool := encPair encIT encTriG

variable {γ : Type} {enc : γ ↪ List Bool}

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

variable (i : ℕ) {I : γ → QTMTInst} {v : γ → MLG}
  (hI : ComputableInPolyTime I enc QTMTInst.enc) (hv : ComputableInPolyTime v enc encMG)
include hI hv

theorem uGenG_polyTime' :
    ComputableInPolyTime (fun z => uGenG C (I z) i (v z)) enc (encList encFVec) := by
  have h1 : ComputableInPolyTime (fun z => uGen C (I z) i (v z).1) enc (encList encFVec) :=
    (uGen_polyTime hC i).comp (g := fun z => (I z, (v z).1)) (hI.prod ((fst _ _).comp hv))
  have hk := (kAll_polyTime hC i).comp hI
  have h2 : ComputableInPolyTime (fun z => (kAll C (I z) i).map fun c =>
      mulVL (I z).field.p ((I z).d (othJ i)) ((I z).d (othJ i)) c (v z).2.1) enc
      (encList encFVec) := by
    refine mapWithInput (f := fun z c => mulVL (I z).field.p ((I z).d (othJ i))
      ((I z).d (othJ i)) c (v z).2.1) hk ?_
    have hI2 : ComputableInPolyTime (fun y : γ × FMat => I y.1) (encPair enc encFMat)
        QTMTInst.enc := hI.comp (fst _ _)
    exact mulVL_polyTime' (qp_polyTime.comp hI2) ((qdk_polyTime _).comp hI2)
      ((qdk_polyTime _).comp hI2) (snd _ _) ((fst _ _).comp ((snd _ _).comp (hv.comp (fst _ _))))
  unfold uGenG
  exact listAppend' h1 h2

omit hv in
theorem rowG_polyTime' {c : γ → FMat} {ψ : γ → FVec} (hc : ComputableInPolyTime c enc encFMat)
    (hψ : ComputableInPolyTime ψ enc encFVec) :
    ComputableInPolyTime (fun z => rowG C (I z) i (c z) (ψ z)) enc encFVec := by
  unfold rowG
  refine mapWithInput (f := fun z t => [dotP (I z).field.p ((I z).d (othJ i)) (ψ z)
      (mulVL (I z).field.p ((I z).d (othJ i)) ((I z).d (othJ i)) (c z)
        (colL ((I z).d (othJ i)) t (n0L C (I z) i)))])
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp ((qdk_polyTime _).comp hI)) ?_
  have hI2 : ComputableInPolyTime (fun y : γ × ℕ => I y.1) (encPair enc encUnary)
      QTMTInst.enc := hI.comp (fst _ _)
  have hp := qp_polyTime.comp hI2
  have hd := (qdk_polyTime (othJ i)).comp hI2
  have hcol : ComputableInPolyTime (fun y : γ × ℕ => colL ((I y.1).d (othJ i)) y.2
      (n0L C (I y.1) i)) (encPair enc encUnary) encFVec :=
    GroupIso.Deg2.Alg2.FpA.colL_polyTime' hd (snd _ _) ((n0L_polyTime hC i).comp hI2)
  have hm := mulVL_polyTime' hp hd hd (hc.comp (fst _ _)) hcol
  have hdot := GroupIso.Deg2.Alg2.FpA.dotP_polyTime' hp hd (hψ.comp (fst _ _)) hm
  have hs : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary) := by polytime
  exact hs.comp hdot

theorem wRowsG_polyTime' :
    ComputableInPolyTime (fun z => wRowsG C (I z) i (v z)) enc encFMat := by
  have h1 : ComputableInPolyTime (fun z => wRows C (I z) i (v z).1) enc encFMat :=
    (wRows_polyTime hC i).comp (g := fun z => (I z, (v z).1)) (hI.prod ((fst _ _).comp hv))
  have hk := (kAll_polyTime hC i).comp hI
  have h2 : ComputableInPolyTime (fun z => (kAll C (I z) i).map fun c =>
      rowG C (I z) i c (v z).2.2) enc encFMat := by
    refine mapWithInput (f := fun z c => rowG C (I z) i c (v z).2.2) hk ?_
    exact rowG_polyTime' hC i (hI.comp (fst _ _)) (snd _ _)
      ((snd _ _).comp ((snd _ _).comp (hv.comp (fst _ _))))
  unfold wRowsG
  exact listAppend' h1 h2

theorem xGenG_polyTime' :
    ComputableInPolyTime (fun z => xGenG C (I z) i (v z)) enc (encList encFVec) := by
  have hw := wRowsG_polyTime' hC i hI hv
  have hk := FpLA.kernel_polyTime.comp (g := fun z =>
    ((I z).field.p, (wRowsG C (I z) i (v z)).length, (I z).d (othL i), wRowsG C (I z) i (v z)))
    ((qp_polyTime.comp hI).prod (((length_list _).comp hw).prod
      (((qdk_polyTime _).comp hI).prod hw)))
  unfold xGenG
  refine mapWithInput (f := fun z q => mulVL (I z).field.p ((I z).d (othJ i)) ((I z).d (othL i))
    (n0L C (I z) i) q) hk ?_
  have hI2 : ComputableInPolyTime (fun y : γ × FVec => I y.1) (encPair enc encFVec)
      QTMTInst.enc := hI.comp (fst _ _)
  exact mulVL_polyTime' (qp_polyTime.comp hI2) ((qdk_polyTime _).comp hI2)
    ((qdk_polyTime _).comp hI2) ((n0L_polyTime hC i).comp hI2) (snd _ _)

theorem xuG_polyTime' :
    ComputableInPolyTime (fun z => xuG C (I z) i (v z)) enc (encList encFVec) := by
  unfold xuG
  exact listAppend' (xGenG_polyTime' hC i hI hv) (uGenG_polyTime' hC i hI hv)

theorem admG_polyTime' :
    ComputableInPolyTime (fun z => admG C (I z) i (v z)) enc encBool := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hX := xGenG_polyTime' hC i hI hv
  have hU := uGenG_polyTime' hC i hI hv
  have hXU := xuG_polyTime' hC i hI hv
  have r1 := rankL_polyTime' hp hd hXU
  have r2 := rankL_polyTime' hp hd hX
  have r3 := rankL_polyTime' hp hd hU
  have s1 := stabL_polyTime' hC i hI hU
  have s2 := stabL_polyTime' hC i hI hX
  have heq : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encPair encUnary encUnary) encBool := by polytime
  have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encPair encBool encBool) encBool := by polytime
  have hadd : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + q.2)
      (encPair encUnary encUnary) encUnary := by polytime
  have e1 := heq.comp (r1.prod hd)
  have e2 := heq.comp ((hadd.comp (r2.prod r3)).prod r1)
  unfold admG
  exact hand.comp ((hand.comp ((hand.comp (e1.prod e2)).prod s1)).prod s2)

theorem pcolG_polyTime' {s : γ → ℕ} (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun z => pcolG C (I z) i (v z) (s z)) enc encFVec := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hX := xGenG_polyTime' hC i hI hv
  have hU := uGenG_polyTime' hC i hI hv
  have hXU := xuG_polyTime' hC i hI hv
  have hN := (length_list _).comp hXU
  have hQ0 := colsM_polyTime' hd (listAppend' hX (mapNil_polyTime' hU))
  have hQ := colsM_polyTime' hd hXU
  have hsol := FpLA.solve_polyTime.comp (g := fun z =>
    (((I z).field.p, (I z).d (othJ i), (xuG C (I z) i (v z)).length,
      colsM ((I z).d (othJ i)) (xuG C (I z) i (v z))), unitV ((I z).d (othJ i)) (s z)))
    ((hp.prod (hd.prod (hN.prod hQ))).prod (unitV_polyTime' hd hs))
  have hget : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by polytime
  unfold pcolG
  exact mulVL_polyTime' hp hd hN hQ0 (hget.comp hsol)

theorem prjG_polyTime' :
    ComputableInPolyTime (fun z => prjG C (I z) i (v z)) enc encFMat := by
  have hd := (qdk_polyTime (othJ i)).comp hI
  unfold prjG
  refine colsM_polyTime' hd (mapWithInput (f := fun z s => pcolG C (I z) i (v z) s)
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp hd) ?_)
  exact pcolG_polyTime' hC i (hI.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _)

theorem dOpG_polyTime' {t : γ → FVec} (ht : ComputableInPolyTime t enc encFVec) :
    ComputableInPolyTime (fun z => dOpG C (I z) i (t z) (v z)) enc encFMat := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hP := prjG_polyTime' hC i hI hv
  have hO := opBL_polyTime' hC i hI ht ((fst _ _).comp hv)
  unfold dOpG
  exact matMulP_polyTime' hp hd (matMulP_polyTime' hp hd hP hO) hP

omit hI hv

theorem gensG_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × TriG => gensG C z.1.1 i z.1.2 z.2) encITG (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.1) encITG
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.2) encITG encFVec :=
    (snd _ _).comp (fst _ _)
  have v1 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.2.1) encITG encMG :=
    (fst _ _).comp (snd _ _)
  have v2 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.2.2.1) encITG encMG :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have v3 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.2.2.2) encITG encMG :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hk := (kMats_polyTime hC i).comp hI
  have p1 := prjG_polyTime' hC i hI v1
  have p2 := prjG_polyTime' hC i hI v2
  have p3 := prjG_polyTime' hC i hI v3
  have d1 := dOpG_polyTime' hC i hI v1 ht
  have d2 := dOpG_polyTime' hC i hI v2 ht
  have d3 := dOpG_polyTime' hC i hI v3 ht
  simp only [Function.comp_def] at hk
  unfold gensG
  clear hI ht v1 v2 v3
  polytime

theorem bG_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × TriG => bG C z.1.1 i z.1.2 z.2) encITG (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.1) encITG
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have he := envBasis_polyTime.comp (g := fun z : (QTMTInst × FVec) × TriG =>
    (z.1.1.field.p, z.1.1.d (othJ i), gensG C z.1.1 i z.1.2 z.2))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod (gensG_polyTime hC i)))
  unfold bG
  exact he

theorem algG_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × TriG => algG C z.1.1 i z.1.2 z.2) encITG AlgInst.enc := by
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))
      AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.1) encITG
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  exact hs.comp (g := fun z : (QTMTInst × FVec) × TriG =>
    (z.1.1.field.p, z.1.1.d (othJ i), bG C z.1.1 i z.1.2 z.2, z.1.1.budget))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod ((bG_polyTime hC i).prod
      (qbudget_polyTime.comp hI))))

theorem passG_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × TriG => passG C z.1.1 i z.1.2 z.2) encITG encBool := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.1) encITG
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hq := GroupIso.W15T23.quotA_polyTime.comp (algG_polyTime hC i)
  simp only [Function.comp_def] at hq
  have ht := GroupIso.W15T23.tstQ_polyTime.comp (g := fun z : (QTMTInst × FVec) × TriG =>
      (needT C z.1.1 i, z.1.1.field.p, z.1.1.d (othJ i), bG C z.1.1 i z.1.2 z.2,
        GroupIso.W15T23.quotA (algG C z.1.1 i z.1.2 z.2)))
    (((needT_polyTime hC i).comp hI).prod ((qp_polyTime.comp hI).prod
      (((qdk_polyTime _).comp hI).prod ((bG_polyTime hC i).prod hq))))
  simp only [Function.comp_def] at ht
  unfold passG
  exact ht

theorem tupOKG_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × TriG => tupOKG C z.1.1 i z.1.2 z.2) encITG encBool := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × TriG => z.1.1) encITG
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have a1 := admG_polyTime' hC i hI ((fst _ _).comp (snd _ _))
  have a2 := admG_polyTime' hC i hI ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have a3 := admG_polyTime' hC i hI ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hp := passG_polyTime hC i
  have hb : ComputableInPolyTime (fun q : ((Bool × Bool) × Bool) × Bool =>
      !(q.1.1.1 && q.1.1.2 && q.1.2) || q.2)
      (encPair (encPair (encPair encBool encBool) encBool) encBool) encBool := by polytime
  unfold tupOKG
  exact hb.comp (((a1.prod a2).prod a3).prod hp)

omit hC in
theorem pairsG_polyTime (o : Bool) : ComputableInPolyTime (fun I : QTMTInst => pairsG I i o)
    QTMTInst.enc (encList encMG) := by
  have hm : ComputableInPolyTime (fun I : QTMTInst => allVecs I.field.p (I.d i) I.budget)
      QTMTInst.enc (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' qp_polyTime (qdk_polyTime i) qbudget_polyTime
  have hm' : ComputableInPolyTime (fun I : QTMTInst => allVecs I.field.p (I.d (othJ i)) I.budget)
      QTMTInst.enc (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' qp_polyTime (qdk_polyTime _) qbudget_polyTime
  unfold pairsG
  refine flatMapWithInput hm ?_
  refine mapWithInput (f := fun (q : QTMTInst × FVec) (b : FVec) =>
    if o then (q.2, [], b) else (q.2, b, [])) (hm'.comp (fst _ _)) ?_
  cases o
  · exact (by polytime : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (y.1.2, y.2, ([] : FVec))) (encPair (encPair QTMTInst.enc encFVec) encFVec) encMG)
  · exact (by polytime : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (y.1.2, ([] : FVec), y.2)) (encPair (encPair QTMTInst.enc encFVec) encFVec) encMG)

omit hC in
theorem triplesG_polyTime (o : Bool) : ComputableInPolyTime (fun I : QTMTInst => triplesG I i o)
    QTMTInst.enc (encList encTriG) := by
  have hm := pairsG_polyTime i o
  unfold triplesG
  refine flatMapWithInput hm ?_
  refine flatMapWithInput (hm.comp (fst _ _)) ?_
  exact mapWithInput (f := fun (q : (QTMTInst × MLG) × MLG)
    (c : MLG) => (q.1.2, q.2, c)) (hm.comp ((fst _ _).comp (fst _ _))) (by polytime)

theorem tupPG_polyTime (o : Bool) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupPG C z.1 i o z.2) encIT encBool := by
  have hl := (triplesG_polyTime i o).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (tupOKG_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  unfold tupPG
  exact anyWithInput (test := fun (z : QTMTInst × FVec) S => !tupOKG C z.1 i z.2 S)
    (list := fun z => triplesG z.1 i o) hl ht

theorem tupPGo_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupPG C z.1 i (oG C z.1 i) z.2) encIT
      encBool := by
  have ho : ComputableInPolyTime (fun z : QTMTInst × FVec => oG C z.1 i) encIT encBool :=
    (pairBal_polyTime hC (othL i)).comp (fst _ _)
  have e : (fun z : QTMTInst × FVec => tupPG C z.1 i (oG C z.1 i) z.2) = fun z =>
      if oG C z.1 i then tupPG C z.1 i true z.2 else tupPG C z.1 i false z.2 := by
    funext z
    cases oG C z.1 i <;> rfl
  rw [e]
  exact ComputableInPolyTime.ite ho (tupPG_polyTime hC i true) (tupPG_polyTime hC i false)

omit i in
/-- **The projected tuple test of the mixed general-linear pattern is computed in polynomial
time.** -/
theorem tupMG_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupMG C z.1 z.2) encIT encBool := by
  have hp : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => pairB C z.1 i) encIT encBool :=
    fun i => (pairBal_polyTime hC i).comp (fst _ _)
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have t0 := tupPGo_polyTime hC 0
  have t1 := tupPGo_polyTime hC 1
  have t2 := tupPGo_polyTime hC 2
  unfold tupMG
  polytime

end GroupIso.W21PGL
