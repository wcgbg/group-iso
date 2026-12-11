import GroupIso.ThreeTensor.TTI2.Deep.G5.Step
import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyStep

/-!
# Step G5: polynomial time of the local data and the stabilizer test

Not a section of the paper: the local data of an argument (`TTI2/Deep/G5/Find.lean`), computed by
the sub-algorithms of `thm:large-component` (`LC.locStep_polyTime`, `LC.locOrd_polyTime` and the
certificates of `LC.block_action`, `app:matrix-layer`, `GroupIso.Cited.sims71_order`,
`app:matrix-homogeneous`, `LC.lift_gens`, `LC.classical_coords`), the balanced subspace and the
stabilizer test of `TTI2/Deep/G5/Orbit.lean` are polynomial-time.
-/

namespace GroupIso.W6Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.MatrixGroup (MatGrpInst encFlagOut LargeCompInst LocalOut CoordOut)
open GroupIso.MatrixGroup.LC (encLocalOut encCoordOut encBlockOut)
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.Deg2.Alg2 (elemData)
open GroupIso.Deg2.Alg2.FpA (matVecP)
open GroupIso.W4Deep (qP_polyTime qd_polyTime membA membA_polyTime)
open GroupIso.W5Deep (matK flagA matK_polyTime flagA_polyTime)

/-! ### The sub-algorithms of `thm:large-component` -/

theorem blkA_polyTime : ComputableInPolyTime blkA (encPair LargeCompInst.enc encUnary)
    encBlockOut := (Classical.choose_spec GroupIso.MatrixGroup.LC.block_action).1

theorem layA_polyTime : ComputableInPolyTime layA MatGrpInst.enc
    GroupIso.MatrixGroup.encLayerOut :=
  (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_layer).1

theorem ordA_polyTime : ComputableInPolyTime ordA GroupIso.PermGrp.enc encNat :=
  (Classical.choose_spec GroupIso.Cited.sims71_order).1

theorem homA_polyTime : ComputableInPolyTime homA GroupIso.MatrixGroup.HomogInst.enc
    GroupIso.MatrixGroup.encHomogOut :=
  (Classical.choose_spec GroupIso.MatrixGroup.app_matrix_homogeneous).1

theorem liftA_polyTime : ComputableInPolyTime liftA
    (encPair (encPair (encPair LargeCompInst.enc encUnary) encBlockOut)
      (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) :=
  (Classical.choose_spec GroupIso.MatrixGroup.LC.lift_gens).1

theorem clsA_polyTime : ComputableInPolyTime clsA
    (encPair (encPair LargeCompInst.enc (encList encLocalOut)) encUnary) encCoordOut :=
  (Classical.choose_spec
    (Classical.choose_spec GroupIso.MatrixGroup.LC.classical_coords c0 c0_ge_coords)).1

/-! ### The local data -/

theorem jK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => jK I k) QTMTInst.enc
    LargeCompInst.enc := by
  have hs : ComputableInPolyTime LargeCompInst.equivTuple.symm
      (encPair MatGrpInst.enc encFlagOut) LargeCompInst.enc :=
    of_eq fun t => by
      simp only [LargeCompInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact hs.comp (g := fun I : QTMTInst => (matK I k, flagA (matK I k)))
    ((matK_polyTime k).prod (flagA_polyTime.comp (matK_polyTime k)))

theorem locK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => locK I k) QTMTInst.enc
    encLocalOut :=
  (GroupIso.MatrixGroup.LC.locStep_polyTime c0 blkA_polyTime layA_polyTime ordA_polyTime
    homA_polyTime liftA_polyTime).comp (g := fun I : QTMTInst => (jK I k, 0))
    ((jK_polyTime k).prod (const 0))

theorem wK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => wK I k) QTMTInst.enc
    (encList (encList QTMTInst.encFVec)) :=
  optionElimWithInput (encB := encPair (encList QTMTInst.encFMat)
      (encList (encList QTMTInst.encFVec))) (value := fun I : QTMTInst => locK I k)
    (body := fun _ p => p.2) (locK_polyTime k) (const _) ((snd _ _).comp (snd _ _))

theorem clsK_eq (I : QTMTInst) (k : ℕ) :
    clsK I k = (clsA ((jK I k, [locK I k]), 0)).elim false fun _ => true := by
  unfold clsK
  cases clsA ((jK I k, [locK I k]), 0) <;> rfl

theorem clsK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => clsK I k) QTMTInst.enc
    encBool := by
  have hl := locK_polyTime k
  have hj := jK_polyTime k
  have hin : ComputableInPolyTime (fun I : QTMTInst => ((jK I k, [locK I k]), 0))
      QTMTInst.enc (encPair (encPair LargeCompInst.enc (encList encLocalOut)) encUnary) := by
    polytime
  have h := optionElimWithInput (encC := encBool)
    (encB := encPair (encList encUnary) (encPair encUnary
      (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))
    (value := fun I : QTMTInst => clsA ((jK I k, [locK I k]), 0))
    (body := fun _ _ => true) (clsA_polyTime.comp hin) (const false) (const true)
  simpa only [clsK_eq] using h

theorem ordK_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => ordK I k) QTMTInst.enc
    encNat :=
  (GroupIso.MatrixGroup.LC.locOrd_polyTime blkA_polyTime layA_polyTime ordA_polyTime).comp
    (g := fun I : QTMTInst => (jK I k, 0)) ((jK_polyTime k).prod (const 0))

theorem subL5_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => subL5 I k) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h := wK_polyTime k
  have ht : ComputableInPolyTime (fun I : QTMTInst =>
      ((wK I k).take ((wK I k).length / 2)).flatten) QTMTInst.enc
      (encList QTMTInst.encFVec) := by
    have h1 := listTakeWithInput h (by polytime : ComputableInPolyTime
      (fun I : QTMTInst => (wK I k).length / 2) QTMTInst.enc encUnary)
    exact (flatten QTMTInst.encFVec).comp h1
  exact FpLA.spanBasis_polyTime.comp (g := fun I : QTMTInst => (I.field.p, I.d k,
    ((wK I k).take ((wK I k).length / 2)).flatten)) (qP_polyTime.prod
      ((qd_polyTime k).prod ht))

/-! ### The stabilizer test -/

/-- The encoding of an instance with a listed subspace. -/
noncomputable abbrev encX5 : QTMTInst × List FVec ↪ List Bool :=
  encPair QTMTInst.enc (encList QTMTInst.encFVec)

theorem inD5_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : (QTMTInst × List FVec) × List ℕ => inD5 z.1.1 k z.1.2 z.2)
    (encPair encX5 encPermL) encBool := by
  let E := encPair encX5 encPermL
  have hI : ComputableInPolyTime (fun z : (QTMTInst × List FVec) × List ℕ => z.1.1) E
      QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun z : (QTMTInst × List FVec) × List ℕ => z.1.2) E
      (encList QTMTInst.encFVec) := (snd _ _).comp (fst _ _)
  have hed := GroupIso.Deg2.Alg2.elemData_polyTime' membA_polyTime hI (snd _ _)
  have hM : ComputableInPolyTime (fun z : (QTMTInst × List FVec) × List ℕ =>
      (elemData membA z.1.1 z.2).1.getD k []) E QTMTInst.encFMat :=
    listGetDWithInput ((fst _ _).comp hed) (const k) []
  have hp := qP_polyTime.comp hI
  have hd := (qd_polyTime k).comp hI
  have htest : ComputableInPolyTime (fun q : ((QTMTInst × List FVec) × List ℕ) × FVec =>
      FpLA.memSpan q.1.1.1.field.p (q.1.1.1.d k) q.1.1.2
        (matVecP q.1.1.1.field.p (q.1.1.1.d k) ((elemData membA q.1.1.1 q.1.2).1.getD k []) q.2))
      (encPair E QTMTInst.encFVec) encBool := by
    have h1 := fst E QTMTInst.encFVec
    have hmv := GroupIso.Deg2.Alg2.FpA.matVecP_polyTime' (hp.comp h1) (hd.comp h1) (hM.comp h1)
      (snd E QTMTInst.encFVec)
    exact FpLA.memSpan_polyTime.comp (g := fun q : ((QTMTInst × List FVec) × List ℕ) × FVec =>
      (q.1.1.1.field.p, q.1.1.1.d k, q.1.1.2,
        matVecP q.1.1.1.field.p (q.1.1.1.d k) ((elemData membA q.1.1.1 q.1.2).1.getD k []) q.2))
      ((hp.comp h1).prod ((hd.comp h1).prod ((hL.comp h1).prod hmv)))
  unfold inD5
  exact allWithInput hL htest

end GroupIso.W6Deep
