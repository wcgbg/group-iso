import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Poly
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupPoly

/-!
# The patterns with at least two pairs: the projected tuple tests in polynomial time

The projected tuple tests of `TTI2/Deep/W18Paired/TupAlg.lean` are computed in polynomial time
(`tupM_polyTime`): at most `budget⁶` listed triples of marks `(ξ, η)` (each list of marks is
truncated at the unary budget), and for each one the generators of `U_v` and `X_v`, rank and
membership tests over `F_p` (over the at most `budget` listed elements of `𝕂`), `d_j` linear
systems for the projection `P_v`, the closure `Alg2.envBasis` of the generators, one call of
`struct:algebra` (`Cited.ron90_quotient`, through `W15T23.quotA`) and the annihilator dimensions
of its field factors (`W15T23.tstQ`).

Not a section of the paper.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (unitV unitV_polyTime')
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qbudget_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime')
open GroupIso.ThreeTensor.Alg2 (envBasis_polyTime)
open GroupIso.W16Pair (pairB)
open GroupIso.W17Bal (encIT pairBal_polyTime n0L n0L_polyTime kAll kAll_polyTime kMats
  kMats_polyTime opBL_polyTime' needT needT_polyTime)

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of a mark. -/
noncomputable abbrev encMP : FVec × FVec ↪ List Bool := encPair encFVec encFVec

/-- The encoding of a triple of marks. -/
noncomputable abbrev encTri : Tri ↪ List Bool := encPair encMP (encPair encMP encMP)

/-- The encoding of a call, a listed vector and a triple of marks. -/
noncomputable abbrev encITP : (QTMTInst × FVec) × Tri ↪ List Bool := encPair encIT encTri

theorem colsM_polyTime' {n : γ → ℕ} {L : γ → List FVec}
    (hn : ComputableInPolyTime n enc encUnary) (hL : ComputableInPolyTime L enc (encList encFVec)) :
    ComputableInPolyTime (fun z => colsM (n z) (L z)) enc encFMat := by
  unfold colsM
  refine mapWithInput (f := fun z r => (L z).map fun v => v.getD r [])
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp hn) ?_
  exact mapWithInput (f := fun (y : γ × ℕ) (v : FVec) => v.getD y.2 []) (hL.comp (fst _ _))
    (listGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) [])

theorem mapNil_polyTime' {L : γ → List FVec} (hL : ComputableInPolyTime L enc (encList encFVec)) :
    ComputableInPolyTime (fun z => (L z).map fun _ => ([] : FVec)) enc (encList encFVec) :=
  mapWithInput (f := fun _ _ => ([] : FVec)) hL (const _)

theorem rankL_polyTime' {p n : γ → ℕ} {L : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hL : ComputableInPolyTime L enc (encList encFVec)) :
    ComputableInPolyTime (fun z => FpLA.rank (p z) (L z).length (n z) (L z)) enc encUnary :=
  FpLA.rank_polyTime.comp (g := fun z => (p z, (L z).length, n z, L z))
    (hp.prod (((length_list _).comp hL).prod (hn.prod hL)))

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

variable (i : ℕ) {I : γ → QTMTInst} {v : γ → FVec × FVec}
  (hI : ComputableInPolyTime I enc QTMTInst.enc) (hv : ComputableInPolyTime v enc encMP)
include hI hv

theorem uGenV_polyTime' :
    ComputableInPolyTime (fun z => uGenV C (I z) i (v z)) enc (encList encFVec) := by
  have h1 : ComputableInPolyTime (fun z => uGen C (I z) i (v z).1) enc (encList encFVec) :=
    (uGen_polyTime hC i).comp (g := fun z => (I z, (v z).1)) (hI.prod ((fst _ _).comp hv))
  have h2 : ComputableInPolyTime (fun z => uGen C (I z) i (v z).2) enc (encList encFVec) :=
    (uGen_polyTime hC i).comp (g := fun z => (I z, (v z).2)) (hI.prod ((snd _ _).comp hv))
  unfold uGenV
  exact listAppend' h1 h2

theorem wRowsV_polyTime' :
    ComputableInPolyTime (fun z => wRowsV C (I z) i (v z)) enc encFMat := by
  have h1 : ComputableInPolyTime (fun z => wRows C (I z) i (v z).1) enc encFMat :=
    (wRows_polyTime hC i).comp (g := fun z => (I z, (v z).1)) (hI.prod ((fst _ _).comp hv))
  have h2 : ComputableInPolyTime (fun z => wRows C (I z) i (v z).2) enc encFMat :=
    (wRows_polyTime hC i).comp (g := fun z => (I z, (v z).2)) (hI.prod ((snd _ _).comp hv))
  unfold wRowsV
  exact listAppend' h1 h2

theorem xGenV_polyTime' :
    ComputableInPolyTime (fun z => xGenV C (I z) i (v z)) enc (encList encFVec) := by
  have hw := wRowsV_polyTime' hC i hI hv
  have hk := FpLA.kernel_polyTime.comp (g := fun z =>
    ((I z).field.p, (wRowsV C (I z) i (v z)).length, (I z).d (othL i), wRowsV C (I z) i (v z)))
    ((qp_polyTime.comp hI).prod (((length_list _).comp hw).prod
      (((qdk_polyTime _).comp hI).prod hw)))
  unfold xGenV
  refine mapWithInput (f := fun z q => mulVL (I z).field.p ((I z).d (othJ i)) ((I z).d (othL i))
    (n0L C (I z) i) q) hk ?_
  have hI2 : ComputableInPolyTime (fun y : γ × FVec => I y.1) (encPair enc encFVec)
      QTMTInst.enc := hI.comp (fst _ _)
  exact mulVL_polyTime' (qp_polyTime.comp hI2) ((qdk_polyTime _).comp hI2)
    ((qdk_polyTime _).comp hI2) ((n0L_polyTime hC i).comp hI2) (snd _ _)

theorem xuV_polyTime' :
    ComputableInPolyTime (fun z => xuV C (I z) i (v z)) enc (encList encFVec) := by
  unfold xuV
  exact listAppend' (xGenV_polyTime' hC i hI hv) (uGenV_polyTime' hC i hI hv)

omit hv in
theorem stabL_polyTime' {L : γ → List FVec} (hL : ComputableInPolyTime L enc (encList encFVec)) :
    ComputableInPolyTime (fun z => stabL C (I z) i (L z)) enc encBool := by
  have hk := (kAll_polyTime hC i).comp hI
  unfold stabL
  refine allWithInput (test := fun z c => (L z).all fun u =>
    FpLA.memSpan (I z).field.p ((I z).d (othJ i)) (L z)
      (mulVL (I z).field.p ((I z).d (othJ i)) ((I z).d (othJ i)) c u)) hk ?_
  refine allWithInput (test := fun (y : γ × FMat) u =>
    FpLA.memSpan (I y.1).field.p ((I y.1).d (othJ i)) (L y.1)
      (mulVL (I y.1).field.p ((I y.1).d (othJ i)) ((I y.1).d (othJ i)) y.2 u))
    (hL.comp (fst _ _)) ?_
  have hI2 : ComputableInPolyTime (fun y : (γ × FMat) × FVec => I y.1.1)
      (encPair (encPair enc encFMat) encFVec) QTMTInst.enc := hI.comp ((fst _ _).comp (fst _ _))
  exact FpLA.memSpan_polyTime.comp (g := fun y : (γ × FMat) × FVec =>
    ((I y.1.1).field.p, (I y.1.1).d (othJ i), L y.1.1,
      mulVL (I y.1.1).field.p ((I y.1.1).d (othJ i)) ((I y.1.1).d (othJ i)) y.1.2 y.2))
    ((qp_polyTime.comp hI2).prod (((qdk_polyTime _).comp hI2).prod
      ((hL.comp ((fst _ _).comp (fst _ _))).prod
        (mulVL_polyTime' (qp_polyTime.comp hI2) ((qdk_polyTime _).comp hI2)
          ((qdk_polyTime _).comp hI2) ((snd _ _).comp (fst _ _)) (snd _ _)))))

theorem admP_polyTime' :
    ComputableInPolyTime (fun z => admP C (I z) i (v z)) enc encBool := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hX := xGenV_polyTime' hC i hI hv
  have hU := uGenV_polyTime' hC i hI hv
  have hXU := xuV_polyTime' hC i hI hv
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
  unfold admP
  exact hand.comp ((hand.comp ((hand.comp (e1.prod e2)).prod s1)).prod s2)

theorem pcol_polyTime' {s : γ → ℕ} (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun z => pcol C (I z) i (v z) (s z)) enc encFVec := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hX := xGenV_polyTime' hC i hI hv
  have hU := uGenV_polyTime' hC i hI hv
  have hXU := xuV_polyTime' hC i hI hv
  have hN := (length_list _).comp hXU
  have hQ0 := colsM_polyTime' hd (listAppend' hX (mapNil_polyTime' hU))
  have hQ := colsM_polyTime' hd hXU
  have hsol := FpLA.solve_polyTime.comp (g := fun z =>
    (((I z).field.p, (I z).d (othJ i), (xuV C (I z) i (v z)).length,
      colsM ((I z).d (othJ i)) (xuV C (I z) i (v z))), unitV ((I z).d (othJ i)) (s z)))
    ((hp.prod (hd.prod (hN.prod hQ))).prod (unitV_polyTime' hd hs))
  have hget : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by polytime
  unfold pcol
  exact mulVL_polyTime' hp hd hN hQ0 (hget.comp hsol)

theorem prjL_polyTime' :
    ComputableInPolyTime (fun z => prjL C (I z) i (v z)) enc encFMat := by
  have hd := (qdk_polyTime (othJ i)).comp hI
  unfold prjL
  refine colsM_polyTime' hd (mapWithInput (f := fun z s => pcol C (I z) i (v z) s)
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp hd) ?_)
  exact pcol_polyTime' hC i (hI.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _)

theorem dOp_polyTime' {t : γ → FVec} (ht : ComputableInPolyTime t enc encFVec) :
    ComputableInPolyTime (fun z => dOp C (I z) i (t z) (v z)) enc encFMat := by
  have hp := qp_polyTime.comp hI
  have hd := (qdk_polyTime (othJ i)).comp hI
  have hP := prjL_polyTime' hC i hI hv
  have hO := opBL_polyTime' hC i hI ht ((fst _ _).comp hv)
  unfold dOp
  exact matMulP_polyTime' hp hd (matMulP_polyTime' hp hd hP hO) hP

omit hI hv

theorem gensP_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × Tri => gensP C z.1.1 i z.1.2 z.2) encITP (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.1) encITP
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.2) encITP encFVec :=
    (snd _ _).comp (fst _ _)
  have v1 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.2.1) encITP encMP :=
    (fst _ _).comp (snd _ _)
  have v2 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.2.2.1) encITP encMP :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have v3 : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.2.2.2) encITP encMP :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hk := (kMats_polyTime hC i).comp hI
  have p1 := prjL_polyTime' hC i hI v1
  have p2 := prjL_polyTime' hC i hI v2
  have p3 := prjL_polyTime' hC i hI v3
  have d1 := dOp_polyTime' hC i hI v1 ht
  have d2 := dOp_polyTime' hC i hI v2 ht
  have d3 := dOp_polyTime' hC i hI v3 ht
  simp only [Function.comp_def] at hk
  unfold gensP
  clear hI ht v1 v2 v3
  polytime

theorem bP_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × Tri => bP C z.1.1 i z.1.2 z.2) encITP (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.1) encITP
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have he := envBasis_polyTime.comp (g := fun z : (QTMTInst × FVec) × Tri =>
    (z.1.1.field.p, z.1.1.d (othJ i), gensP C z.1.1 i z.1.2 z.2))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod (gensP_polyTime hC i)))
  unfold bP
  exact he

theorem algP_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × Tri => algP C z.1.1 i z.1.2 z.2) encITP AlgInst.enc := by
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))
      AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.1) encITP
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  exact hs.comp (g := fun z : (QTMTInst × FVec) × Tri =>
    (z.1.1.field.p, z.1.1.d (othJ i), bP C z.1.1 i z.1.2 z.2, z.1.1.budget))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod ((bP_polyTime hC i).prod
      (qbudget_polyTime.comp hI))))

theorem passP_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × Tri => passP C z.1.1 i z.1.2 z.2) encITP encBool := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.1) encITP
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hq := GroupIso.W15T23.quotA_polyTime.comp (algP_polyTime hC i)
  simp only [Function.comp_def] at hq
  have ht := GroupIso.W15T23.tstQ_polyTime.comp (g := fun z : (QTMTInst × FVec) × Tri =>
      (needT C z.1.1 i, z.1.1.field.p, z.1.1.d (othJ i), bP C z.1.1 i z.1.2 z.2,
        GroupIso.W15T23.quotA (algP C z.1.1 i z.1.2 z.2)))
    (((needT_polyTime hC i).comp hI).prod ((qp_polyTime.comp hI).prod
      (((qdk_polyTime _).comp hI).prod ((bP_polyTime hC i).prod hq))))
  simp only [Function.comp_def] at ht
  unfold passP
  exact ht

theorem tupOK_polyTime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × Tri => tupOK C z.1.1 i z.1.2 z.2) encITP encBool := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × Tri => z.1.1) encITP
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have a1 := admP_polyTime' hC i hI ((fst _ _).comp (snd _ _))
  have a2 := admP_polyTime' hC i hI ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have a3 := admP_polyTime' hC i hI ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hp := passP_polyTime hC i
  have hb : ComputableInPolyTime (fun q : ((Bool × Bool) × Bool) × Bool =>
      !(q.1.1.1 && q.1.1.2 && q.1.2) || q.2)
      (encPair (encPair (encPair encBool encBool) encBool) encBool) encBool := by polytime
  unfold tupOK
  exact hb.comp (((a1.prod a2).prod a3).prod hp)

omit hC in
theorem pairsI_polyTime : ComputableInPolyTime (fun I : QTMTInst => pairsI I i)
    QTMTInst.enc (encList encMP) := by
  have hm : ComputableInPolyTime (fun I : QTMTInst => allVecs I.field.p (I.d i) I.budget)
      QTMTInst.enc (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' qp_polyTime (qdk_polyTime i) qbudget_polyTime
  unfold pairsI
  refine flatMapWithInput hm ?_
  exact mapWithInput (f := fun (q : QTMTInst × FVec) (b : FVec) => (q.2, b))
    (hm.comp (fst _ _)) (by polytime)

omit hC in
theorem triplesP_polyTime : ComputableInPolyTime (fun I : QTMTInst => triplesP I i)
    QTMTInst.enc (encList encTri) := by
  have hm := pairsI_polyTime i
  unfold triplesP
  refine flatMapWithInput hm ?_
  refine flatMapWithInput (hm.comp (fst _ _)) ?_
  exact mapWithInput (f := fun (q : (QTMTInst × (FVec × FVec)) × (FVec × FVec))
    (c : FVec × FVec) => (q.1.2, q.2, c)) (hm.comp ((fst _ _).comp (fst _ _))) (by polytime)

theorem tupP_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupP C z.1 i z.2) encIT encBool := by
  have hl := (triplesP_polyTime i).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (tupOK_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  unfold tupP
  exact anyWithInput (test := fun (z : QTMTInst × FVec) S => !tupOK C z.1 i z.2 S)
    (list := fun z => triplesP z.1 i) hl ht

omit i in
/-- **The projected tuple test is computed in polynomial time.** -/
theorem tupM_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupM C z.1 z.2) encIT encBool := by
  have hp : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => pairB C z.1 i) encIT encBool :=
    fun i => (pairBal_polyTime hC i).comp (fst _ _)
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have t0 := tupP_polyTime hC 0
  have t1 := tupP_polyTime hC 1
  have t2 := tupP_polyTime hC 2
  unfold tupM
  polytime

end GroupIso.W18Paired
