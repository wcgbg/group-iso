import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G2.PolyTime

/-!
# The controlled degree-2 presentation of the comparisons inside `J(Z)`: polynomial time

`jzPres_polyTime`: for `C ≥ W9Deep.lcC1`, the presentation `jzPres C` is computed in polynomial
time (`tensor:pairing-map-its-parameters`: "The parameter space `𝒮` is a subspace of a direct sum of three
copies of `Z`, so its explicit presentation has bit length `poly(ℓ_cur, d, log p)`. Bases and maps
are obtained by linear algebra in these coordinates."). The pieces are the listed bases of the
`B_i` (`W9Deep.bSp_polyTime`), linear systems (`FpLA.solve_polyTime`), kernels
(`FpLA.kernel_polyTime`) and list arithmetic; the instance is assembled in tuple form (`jzT`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Turing.MultiTapeTM ComputableInPolyTime

theorem colsOf_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsOf x.1 x.2)
    (encPair encUnary (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold colsOf
  have := GroupIso.Deg2.Alg2.FpA.vel_polyTime
  polytime
theorem solN_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat) × FVec => solN x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair FpLA.encMatIn QTMTInst.encFVec) QTMTInst.encFVec := by
  unfold solN
  have hs := FpLA.solve_polyTime
  have hv := FpLA.vecN_polyTime
  have ht := FpLA.toFVec_polyTime
  polytime
open GroupIso.W9Deep (lcC1 bSp othJ othL kronJ jMat jDim jShape jBasis zDim qp_polyTime qdk_polyTime qdims_polyTime kronJ_polyTime bSp_polyTime jBasis_polyTime jDim_polyTime)
variable {C : ℕ} (hC : lcC1 ≤ C)
include hC
theorem bB_polyTime (i : ℕ) : ComputableInPolyTime (fun I => bB C I i) QTMTInst.enc
    (encList QTMTInst.encFVec) := bSp_polyTime hC _ _
theorem eB_polyTime (i : ℕ) : ComputableInPolyTime (fun I => eB C I i) QTMTInst.enc encUnary := by
  have := bB_polyTime hC i; unfold eB; polytime
omit hC in
theorem nB_polyTime (i : ℕ) : ComputableInPolyTime (fun I => nB I i) QTMTInst.enc encUnary := by
  have := qdk_polyTime (othJ i); have := qdk_polyTime (othL i); unfold nB; polytime
omit hC in
theorem jMat_polyTime : ComputableInPolyTime (fun q : QTMTInst × List FMat => jMat q.1 q.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × List FMat => q.1)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.enc := fst _ _
  unfold jMat
  exact GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime' (qp_polyTime.comp hI) (jDim_polyTime.comp hI)
    (qdims_polyTime.comp hI) (snd _ _) (const _) (const _)
theorem bColsR_polyTime (i : ℕ) : ComputableInPolyTime
    (fun q : QTMTInst × List FMat => bColsR C q.1 i q.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encList QTMTInst.encFVec) := by
  let E := encPair QTMTInst.enc (encList QTMTInst.encFMat)
  have hI : ComputableInPolyTime (fun q : QTMTInst × List FMat => q.1) E QTMTInst.enc := fst _ _
  unfold bColsR
  refine mapWithInput (f := fun (q : QTMTInst × List FMat) η => bCoord C q.1 i
    (GroupIso.Deg2.Alg2.FpA.matVecP q.1.field.p (nB q.1 i)
      (kronJ q.1 (othJ i) (othL i) (jMat q.1 q.2)) η)) ((bB_polyTime hC i).comp hI) ?_
  let E2 := encPair E QTMTInst.encFVec
  have hI2 : ComputableInPolyTime (fun z : (QTMTInst × List FMat) × FVec => z.1.1) E2
    QTMTInst.enc := hI.comp (fst _ _)
  have hp := qp_polyTime.comp hI2
  have hn := (nB_polyTime i).comp hI2
  have he := (eB_polyTime hC i).comp hI2
  have hb := (bB_polyTime hC i).comp hI2
  have hcols : ComputableInPolyTime (fun z : (QTMTInst × List FMat) × FVec =>
      colsOf (nB z.1.1 i) (bB C z.1.1 i)) E2 QTMTInst.encFMat :=
    colsOf_polyTime.comp (g := fun z : (QTMTInst × List FMat) × FVec =>
      (nB z.1.1 i, bB C z.1.1 i)) (hn.prod hb)
  have hJ : ComputableInPolyTime (fun z : (QTMTInst × List FMat) × FVec => jMat z.1.1 z.1.2) E2
    QTMTInst.encFMat := jMat_polyTime.comp (fst _ _)
  have hK : ComputableInPolyTime (fun z : (QTMTInst × List FMat) × FVec =>
      kronJ z.1.1 (othJ i) (othL i) (jMat z.1.1 z.1.2)) E2 QTMTInst.encFMat :=
    (kronJ_polyTime _ _).comp (g := fun z : (QTMTInst × List FMat) × FVec =>
      (z.1.1, jMat z.1.1 z.1.2)) (hI2.prod hJ)
  have hmv : ComputableInPolyTime (fun z : (QTMTInst × List FMat) × FVec =>
      GroupIso.Deg2.Alg2.FpA.matVecP z.1.1.field.p (nB z.1.1 i)
        (kronJ z.1.1 (othJ i) (othL i) (jMat z.1.1 z.1.2)) z.2) E2 QTMTInst.encFVec :=
    GroupIso.Deg2.Alg2.FpA.matVecP_polyTime' hp hn hK (snd _ _)
  unfold bCoord
  exact solN_polyTime.comp (g := fun z : (QTMTInst × List FMat) × FVec =>
    ((z.1.1.field.p, nB z.1.1 i, eB C z.1.1 i, colsOf (nB z.1.1 i) (bB C z.1.1 i)),
      GroupIso.Deg2.Alg2.FpA.matVecP z.1.1.field.p (nB z.1.1 i)
        (kronJ z.1.1 (othJ i) (othL i) (jMat z.1.1 z.1.2)) z.2))
    ((hp.prod (hn.prod (he.prod hcols))).prod hmv)
theorem bRep_polyTime (i : ℕ) : ComputableInPolyTime
    (fun q : QTMTInst × List FMat => bRep C q.1 i q.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.encFMat := by
  let E := encPair QTMTInst.enc (encList QTMTInst.encFMat)
  have hI : ComputableInPolyTime (fun q : QTMTInst × List FMat => q.1) E QTMTInst.enc := fst _ _
  have he := (eB_polyTime hC i).comp hI
  have hc := bColsR_polyTime hC i
  have hv := GroupIso.Deg2.Alg2.FpA.vel_polyTime
  unfold bRep
  clear hI
  polytime
theorem catSum_polyTime (i : ℕ) : ComputableInPolyTime (fun I => catSum C I i) QTMTInst.enc
    (encList (encList QTMTInst.encFVec)) := by
  have he := eB_polyTime hC i
  have hu := GroupIso.W10DeepG2.unitRows_polyTime
  unfold catSum
  polytime
theorem catPerm_polyTime (i : ℕ) : ComputableInPolyTime (fun I => catPerm C I i) QTMTInst.enc
    (encList encUnary) := by
  have he := eB_polyTime hC i
  unfold catPerm
  polytime
open GroupIso.Deg2.Alg (tuple_polyTime encQT)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W9Deep (qgens_polyTime qreps_polyTime qc_polyTime qx_polyTime qbudget_polyTime)
theorem jzCat_polyTime : ComputableInPolyTime (jzCat C) QTMTInst.enc
    GroupIso.Deg2.CataloguePres.enc := by
  have h0 := catSum_polyTime hC 0
  have h1 := catSum_polyTime hC 1
  have h2 := catSum_polyTime hC 2
  have p0 := catPerm_polyTime hC 0
  have p1 := catPerm_polyTime hC 1
  have p2 := catPerm_polyTime hC 2
  have hg := qgens_polyTime
  have e : jzCat C = fun I => GroupIso.Deg2.CataloguePres.equivTuple.symm
      (3, [catSum C I 0, catSum C I 1, catSum C I 2],
        I.gens.map (fun _ => [catPerm C I 0, catPerm C I 1, catPerm C I 2]), []) := rfl
  rw [e]
  refine GroupIso.W10DeepG2.catOfTuple_polyTime.comp ?_
  have hmap : ComputableInPolyTime (fun I : QTMTInst =>
      I.gens.map (fun _ => [catPerm C I 0, catPerm C I 1, catPerm C I 2])) QTMTInst.enc
      (encList (encList (encList encUnary))) := by
    refine mapWithInput (f := fun (I : QTMTInst) (_ : List ℕ) =>
      [catPerm C I 0, catPerm C I 1, catPerm C I 2]) hg ?_
    have hI : ComputableInPolyTime (fun q : QTMTInst × List ℕ => q.1)
      (encPair QTMTInst.enc (encList encUnary)) QTMTInst.enc := fst _ _
    have q0 := p0.comp hI
    have q1 := p1.comp hI
    have q2 := p2.comp hI
    clear hI h0 h1 h2 p0 p1 p2 hg
    polytime
  clear hg
  polytime
theorem nJ_polyTime : ComputableInPolyTime (nJ C) QTMTInst.enc encUnary := by
  have := jBasis_polyTime hC; unfold nJ; polytime
omit hC in
theorem zDim_polyTime : ComputableInPolyTime zDim QTMTInst.enc encUnary := by
  have h0 := qdk_polyTime 0; have h1 := qdk_polyTime 1; have h2 := qdk_polyTime 2
  unfold zDim; polytime
theorem jCols_polyTime : ComputableInPolyTime (jCols C) QTMTInst.enc QTMTInst.encFMat := by
  have := jBasis_polyTime hC; have := zDim_polyTime
  unfold jCols
  exact colsOf_polyTime.comp (g := fun I => (zDim I, jBasis C I)) (this.prod (jBasis_polyTime hC))
theorem liftJ_polyTime : ComputableInPolyTime (fun q : QTMTInst × FVec => liftJ C q.1 q.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := fst _ _
  unfold liftJ
  exact solN_polyTime.comp (g := fun q : QTMTInst × FVec =>
    ((q.1.field.p, zDim q.1, nJ C q.1, jCols C q.1), q.2))
    (((qp_polyTime.comp hI).prod ((zDim_polyTime.comp hI).prod (((nJ_polyTime hC).comp hI).prod
      ((jCols_polyTime hC).comp hI)))).prod (snd _ _))
theorem repJ_polyTime : ComputableInPolyTime (fun q : QTMTInst × List FMat => repJ C q.1 q.2)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  have h0 := bRep_polyTime hC 0
  have h1 := bRep_polyTime hC 1
  have h2 := bRep_polyTime hC 2
  unfold repJ
  polytime
/-- The tuple form of `jzInst`. -/
noncomputable def jzT (C : ℕ) (I : QTMTInst) : QTMTInst.Tuple :=
  ((I.field.p, I.field.poly), I.m, I.gens, [I.d 0, I.d 1, I.d 2, eB C I 0, eB C I 1, eB C I 2],
    I.reps.map (repJ C I), sShape.map (List.map fun f => (f.idx, f.dual, f.twist)),
    FpLA.kernel I.field.p (zDim I) (nJ C I) (jCols C I), GroupIso.W10DeepG2.unitRows (nJ C I),
    I.c.map (liftJ C I), liftJ C I I.x, liftJ C I I.y,
    I.budget * I.budget * I.budget * I.budget)
omit hC in
theorem jzInst_eq (C : ℕ) (I : QTMTInst) : jzInst C I = QTMTInst.equivTuple.symm (jzT C I) := by
  rfl
omit hC in
theorem qpp_polyTime : ComputableInPolyTime (fun I : QTMTInst => (I.field.p, I.field.poly))
    QTMTInst.enc (encPair encUnary (encList encUnary)) := by
  have ht := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).1) _ _ by
    polytime)
omit hC in
theorem qm_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.m) QTMTInst.enc encUnary := by
  have ht := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.1) _ _ by
    polytime)
omit hC in
theorem qy_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.y) QTMTInst.enc
    QTMTInst.encFVec := by
  have ht := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime)
theorem jzDims_polyTime : ComputableInPolyTime (fun I : QTMTInst =>
    [I.d 0, I.d 1, I.d 2, eB C I 0, eB C I 1, eB C I 2]) QTMTInst.enc (encList encUnary) := by
  have hd0 := qdk_polyTime 0
  have hd1 := qdk_polyTime 1
  have hd2 := qdk_polyTime 2
  have he0 := eB_polyTime hC 0
  have he1 := eB_polyTime hC 1
  have he2 := eB_polyTime hC 2
  polytime
theorem jzReps_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.reps.map (repJ C I))
    QTMTInst.enc (encList (encList QTMTInst.encFMat)) :=
  mapWithInput (f := fun I r => repJ C I r) qreps_polyTime (repJ_polyTime hC)
theorem jzP_polyTime : ComputableInPolyTime (fun I : QTMTInst =>
    FpLA.kernel I.field.p (zDim I) (nJ C I) (jCols C I)) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h1 := qp_polyTime
  have h2 := zDim_polyTime
  have h3 := nJ_polyTime hC
  have h4 := jCols_polyTime hC
  have hk := FpLA.kernel_polyTime
  polytime
theorem jzN_polyTime : ComputableInPolyTime (fun I : QTMTInst => GroupIso.W10DeepG2.unitRows
    (nJ C I)) QTMTInst.enc (encList QTMTInst.encFVec) :=
  GroupIso.W10DeepG2.unitRows_polyTime.comp (nJ_polyTime hC)
theorem jzC_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.c.map (liftJ C I))
    QTMTInst.enc (encList QTMTInst.encFVec) :=
  mapWithInput (f := fun I v => liftJ C I v) qc_polyTime (liftJ_polyTime hC)
theorem jzX_polyTime : ComputableInPolyTime (fun I : QTMTInst => liftJ C I I.x) QTMTInst.enc
    QTMTInst.encFVec := by
  have h1 := liftJ_polyTime hC
  have h2 := qx_polyTime
  polytime
theorem jzY_polyTime : ComputableInPolyTime (fun I : QTMTInst => liftJ C I I.y) QTMTInst.enc
    QTMTInst.encFVec := by
  have h1 := liftJ_polyTime hC
  have h2 := qy_polyTime
  polytime
omit hC in
theorem budget4_polyTime : ComputableInPolyTime
    (fun I : QTMTInst => I.budget * I.budget * I.budget * I.budget) QTMTInst.enc encUnary := by
  have hb := qbudget_polyTime
  polytime
theorem jzT_polyTime : ComputableInPolyTime (jzT C) QTMTInst.enc encQT :=
  qpp_polyTime.prod (qm_polyTime.prod (qgens_polyTime.prod ((jzDims_polyTime hC).prod
    ((jzReps_polyTime hC).prod ((const _).prod ((jzP_polyTime hC).prod ((jzN_polyTime hC).prod
      ((jzC_polyTime hC).prod ((jzX_polyTime hC).prod ((jzY_polyTime hC).prod
        budget4_polyTime))))))))))
theorem jzInst_polyTime : ComputableInPolyTime (jzInst C) QTMTInst.enc QTMTInst.enc := by
  have e : jzInst C = fun I => QTMTInst.equivTuple.symm (jzT C I) := funext (jzInst_eq C)
  rw [e]
  exact qtmtOfTuple_polyTime.comp (jzT_polyTime hC)
open GroupIso.Deg2.Alg (CallSt encCallSt)
/-- **The presentation is computed in polynomial time** (for `C ≥ W9Deep.lcC1`). -/
theorem jzPres_polyTime : ComputableInPolyTime (jzPres C) encCallSt
    GroupIso.Deg2.EvalQTMTInst.enc := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have e : jzPres C = fun g => GroupIso.Deg2.EvalQTMTInst.equivTuple.symm
      (jzInst C g.1, 3, jzCat C g.1) := rfl
  rw [e]
  exact GroupIso.W10DeepG2.evalOfTuple_polyTime.comp (g := fun g : CallSt =>
    (jzInst C g.1, 3, jzCat C g.1))
    (((jzInst_polyTime hC).comp h1).prod ((const _).prod ((jzCat_polyTime hC).comp h1)))

end GroupIso.W16Jz
