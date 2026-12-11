import GroupIso.ThreeTensor.TTI2.Deep.G6.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyFind
import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# Step G6: polynomial time

Not a section of the paper: the construction of Step G6 (`TTI2/Deep/G6/Defs.lean`) is computed in
polynomial time for every threshold constant `C ≥ lcC1`: the algorithm of `thm:large-component`
(`MatrixGroup.thm_large_component`) on the joint action, the kernels and the linear system by
`FpLA.kernel` and `FpLA.solve`, and the translated comparison in tuple form.
-/

namespace GroupIso.W9Deep

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.MatrixGroup (MatGrpInst LargeCompInst LargeCompOut encFlagOut encLargeCompOut)
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime)
open GroupIso.Deg2.Alg2 (affSub qGenData parQ QData encQData encQPar qGenData_polyTime
  parQ_polyTime qtmtOfTuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (tensorMatP md elt vel vecAddP vecNegP unitV shapeT encShapeT)
open GroupIso.W5Deep (flagA flagA_polyTime)

/-! ### Field accesses -/

theorem qp_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.field.p) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).1.1) _ _ by
    polytime)

theorem qdims_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.dims) QTMTInst.enc
    (encList encUnary) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.1) _ _ by
    polytime)

theorem qreps_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.reps) QTMTInst.enc
    (encList (encList QTMTInst.encFMat)) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.1) _ _
    by polytime)

theorem qgens_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.gens) QTMTInst.enc
    (encList encPermL) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.1) _ _ by
    polytime)

theorem qc_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.c) QTMTInst.enc
    (encList QTMTInst.encFVec) := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.1) _ _ by polytime)

theorem qx_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.x) QTMTInst.enc
    QTMTInst.encFVec := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.1) _ _ by polytime)

theorem qbudget_polyTime : ComputableInPolyTime (fun J : QTMTInst => J.budget) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.2) _ _ by polytime)

theorem qdk_polyTime (k : ℕ) : ComputableInPolyTime (fun J : QTMTInst => J.d k) QTMTInst.enc
    encUnary := by
  have h := qdims_polyTime
  unfold QTMTInst.d
  polytime

/-! ### The selected classical product -/

theorem jDim_polyTime : ComputableInPolyTime jDim QTMTInst.enc encUnary := by
  have h0 := qdk_polyTime 0
  have h1 := qdk_polyTime 1
  have h2 := qdk_polyTime 2
  unfold jDim; polytime

theorem jGens_polyTime : ComputableInPolyTime jGens QTMTInst.enc (encList QTMTInst.encFMat) := by
  unfold jGens jMat
  refine mapWithInput (f := fun (I : QTMTInst) r => tensorMatP I.field.p (jDim I) I.dims r []
    jShape) qreps_polyTime ?_
  have hI : ComputableInPolyTime (fun q : QTMTInst × List FMat => q.1)
    (encPair QTMTInst.enc (encList QTMTInst.encFMat)) QTMTInst.enc := fst _ _
  exact GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime' (qp_polyTime.comp hI) (jDim_polyTime.comp hI)
    (qdims_polyTime.comp hI) (snd _ _) (const _) (const _)

theorem jInst_polyTime : ComputableInPolyTime jInst QTMTInst.enc MatGrpInst.enc := by
  have hs : ComputableInPolyTime MatGrpInst.equivTuple.symm MatGrpInst.encTuple MatGrpInst.enc :=
    of_eq fun _ => rfl
  have hj := jDim_polyTime
  exact hs.comp (g := fun I : QTMTInst => (I.field.p, jDim I, jGens I, I.budget))
    (qp_polyTime.prod (hj.prod (jGens_polyTime.prod qbudget_polyTime)))

theorem jLC_polyTime : ComputableInPolyTime jLC QTMTInst.enc LargeCompInst.enc := by
  have hs : ComputableInPolyTime LargeCompInst.equivTuple.symm
      (encPair MatGrpInst.enc encFlagOut) LargeCompInst.enc :=
    of_eq fun t => by
      simp only [LargeCompInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact hs.comp (g := fun I : QTMTInst => (jInst I, flagA (jInst I)))
    (jInst_polyTime.prod (flagA_polyTime.comp jInst_polyTime))

theorem lcAlg_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (lcAlg C) LargeCompInst.enc encLargeCompOut := by
  unfold lcAlg
  split_ifs
  exact (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec GroupIso.MatrixGroup.thm_large_component lcC0 le_rfl) C
      (le_trans lcC1Thm_le hC))).1

theorem dG_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (dG C) QTMTInst.enc (encList QTMTInst.encFMat) := by
  have h := (lcAlg_polyTime hC).comp jLC_polyTime
  exact (fst _ _).comp ((snd _ _).comp ((snd _ _).comp h))

/-! ### The invariant pairings -/

/-- The encoding of an instance with a listed matrix. -/
noncomputable abbrev encIM : QTMTInst × FMat ↪ List Bool := encPair QTMTInst.enc QTMTInst.encFMat

theorem offJ_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => offJ I k) QTMTInst.enc
    encUnary := by
  have h0 := qdk_polyTime 0
  have h1 := qdk_polyTime 1
  rcases k with _ | _ | _ | k <;> simp only [offJ, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil] <;> polytime

theorem blkG_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => blkG x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold blkG
  polytime

theorem blkJ_polyTime (k : ℕ) : ComputableInPolyTime (fun q : QTMTInst × FMat => blkJ q.1 k q.2)
    encIM QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1) encIM QTMTInst.enc := fst _ _
  exact blkG_polyTime.comp (g := fun q : QTMTInst × FMat => (q.1.d k, offJ q.1 k, q.2))
    (((qdk_polyTime k).comp hI).prod (((offJ_polyTime k).comp hI).prod (snd _ _)))

theorem blks_polyTime : ComputableInPolyTime (fun q : QTMTInst × FMat => blks q.1 q.2)
    encIM (encList QTMTInst.encFMat) := by
  have h0 := blkJ_polyTime 0
  have h1 := blkJ_polyTime 1
  have h2 := blkJ_polyTime 2
  unfold blks
  polytime

theorem kronJ_polyTime (j l : ℕ) : ComputableInPolyTime
    (fun q : QTMTInst × FMat => kronJ q.1 j l q.2) encIM QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1) encIM QTMTInst.enc := fst _ _
  have hj : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d j) encIM encUnary :=
    (qdk_polyTime j).comp hI
  have hl : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d l) encIM encUnary :=
    (qdk_polyTime l).comp hI
  have hn : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d j * q.1.d l) encIM
    encUnary := by polytime
  unfold kronJ
  exact GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime' (qp_polyTime.comp hI) hn
    (qdims_polyTime.comp hI) blks_polyTime (const _) (const _)

theorem subId_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => subId x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold subId
  polytime

theorem bRows_polyTime {C : ℕ} (hC : lcC1 ≤ C) (j l : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => bRows C I j l) QTMTInst.enc QTMTInst.encFMat := by
  unfold bRows
  refine flatMapWithInput (list := dG C)
    (f := fun I M => subId I.field.p (I.d j * I.d l) (kronJ I j l M)) (dG_polyTime hC) ?_
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1) encIM QTMTInst.enc := fst _ _
  have hj : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d j) encIM encUnary :=
    (qdk_polyTime j).comp hI
  have hl : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d l) encIM encUnary :=
    (qdk_polyTime l).comp hI
  have hn : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1.d j * q.1.d l) encIM
    encUnary := by polytime
  exact subId_polyTime.comp (g := fun q : QTMTInst × FMat =>
    (q.1.field.p, q.1.d j * q.1.d l, kronJ q.1 j l q.2))
    ((qp_polyTime.comp hI).prod (hn.prod (kronJ_polyTime j l)))

theorem bSp_polyTime {C : ℕ} (hC : lcC1 ≤ C) (j l : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => bSp C I j l) QTMTInst.enc
      (encList QTMTInst.encFVec) := by
  have hb := bRows_polyTime hC j l
  have hj := qdk_polyTime j
  have hl := qdk_polyTime l
  have hp := qp_polyTime
  have hlen : ComputableInPolyTime (fun I : QTMTInst => (bRows C I j l).length) QTMTInst.enc
    encUnary := by polytime
  have hn : ComputableInPolyTime (fun I : QTMTInst => I.d j * I.d l) QTMTInst.enc encUnary := by
    polytime
  unfold bSp
  exact FpLA.kernel_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, (bRows C I j l).length, I.d j * I.d l, bRows C I j l))
    (hp.prod (hlen.prod (hn.prod hb)))

theorem insG_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FVec => insG i x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec))))
    QTMTInst.encFVec := by
  rcases i with _ | _ | i <;> simp only [insG] <;> polytime

theorem jPart_polyTime {C : ℕ} (hC : lcC1 ≤ C) (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => jPart C I i) QTMTInst.enc
      (encList QTMTInst.encFVec) := by
  unfold jPart
  refine flatMapWithInput (list := fun I => bSp C I (othJ i) (othL i))
    (f := fun I η => (List.range (I.d i)).map fun a => insV I i a η) (bSp_polyTime hC _ _) ?_
  let E := encPair QTMTInst.enc QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1) E QTMTInst.enc := fst _ _
  have hd : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1.d i) E encUnary :=
    (qdk_polyTime i).comp hI
  refine mapWithInput (f := fun (q : QTMTInst × FVec) a => insV q.1 i a q.2)
    (by polytime) ?_
  let E2 := encPair E encUnary
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ => q.1.1) E2 QTMTInst.enc :=
    hI.comp (fst _ _)
  have hz : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ => zDim q.1.1) E2 encUnary := by
    have h0 := (qdk_polyTime 0).comp hI2
    have h1 := (qdk_polyTime 1).comp hI2
    have h2 := (qdk_polyTime 2).comp hI2
    unfold zDim
    exact (show ComputableInPolyTime
      (fun q : (QTMTInst × FVec) × ℕ => q.1.1.d 0 * q.1.1.d 1 * q.1.1.d 2) E2 encUnary by
        clear hI2; polytime)
  unfold insV
  exact (insG_polyTime i).comp (g := fun q : (QTMTInst × FVec) × ℕ =>
    (zDim q.1.1, q.1.1.d 1, q.1.1.d 2, q.2, q.1.2))
    (hz.prod (((qdk_polyTime 1).comp hI2).prod (((qdk_polyTime 2).comp hI2).prod
      ((snd _ _).prod ((snd _ _).comp (fst _ _))))))

theorem jBasis_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (jBasis C) QTMTInst.enc (encList QTMTInst.encFVec) := by
  have h0 := jPart_polyTime hC 0
  have h1 := jPart_polyTime hC 1
  have h2 := jPart_polyTime hC 2
  unfold jBasis
  polytime

/-! ### The change of origin -/

theorem qshape_polyTime : ComputableInPolyTime (fun J : QTMTInst => shapeT J.shape) QTMTInst.enc
    encShapeT := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.1) _ _
    by polytime)

/-- The encoding of an instance with an index. -/
noncomputable abbrev encIN : QTMTInst × ℕ ↪ List Bool := encPair QTMTInst.enc encUnary

theorem gData_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => gData q.1 q.2) encIN
    encQData := by
  unfold gData
  exact listGetDWithInput (qGenData_polyTime.comp (fst _ _)) (snd _ _) _

theorem lZ_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => lZ q.1 q.2) encIN
    QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) encIN QTMTInst.enc := fst _ _
  have hx : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x.length) encIN encUnary := by
    have h := qx_polyTime.comp hI
    exact (show ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x.length) encIN encUnary by
      clear hI; polytime)
  unfold lZ
  exact GroupIso.Deg2.Alg2.FpA.tensorMatP_polyTime' (qp_polyTime.comp hI) hx
    (qdims_polyTime.comp hI) ((fst _ _).comp gData_polyTime)
    ((fst _ _).comp ((snd _ _).comp gData_polyTime)) (qshape_polyTime.comp hI)

theorem sysEnt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × (FMat × List FVec) × ℕ × ℕ × ℕ =>
      sysEnt x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair (encPair QTMTInst.encFMat (encList QTMTInst.encFVec))
        (encPair encUnary (encPair encUnary encUnary)))) QTMTInst.encElt := by
  unfold sysEnt
  polytime

theorem sysRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List FVec) × ℕ × ℕ =>
      sysRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encPair QTMTInst.encFMat (encList QTMTInst.encFVec))
        (encPair encUnary encUnary))) QTMTInst.encFVec := by
  let E := encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encPair QTMTInst.encFMat (encList QTMTInst.encFVec)) (encPair encUnary encUnary))
  unfold sysRow
  refine mapWithInput (f := fun (x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List FVec) × ℕ × ℕ) c =>
    sysEnt x.1.1 x.1.2.1 x.1.2.2.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 c) (by polytime) ?_
  exact sysEnt_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × ℕ) × (FMat × List FVec) × ℕ × ℕ) × ℕ =>
    ((q.1.1.1, q.1.1.2.1, q.1.1.2.2.1), (q.1.2.1.1, q.1.2.1.2), q.1.2.2.1, q.1.2.2.2, q.2))
    (by polytime)

theorem sysMat_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (sysMat C) QTMTInst.enc QTMTInst.encFMat := by
  unfold sysMat
  refine flatMapWithInput (list := fun I : QTMTInst => List.range I.gens.length)
    (f := sysBlk C) (by have h := qgens_polyTime; polytime) ?_
  unfold sysBlk
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) encIN QTMTInst.enc := fst _ _
  have hx1 : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x) encIN QTMTInst.encFVec :=
    qx_polyTime.comp hI
  have hr : ComputableInPolyTime (fun q : QTMTInst × ℕ => List.range q.1.x.length) encIN
      (encList encUnary) := by clear hI; polytime
  refine mapWithInput (f := fun (q : QTMTInst × ℕ) z => sysRow q.1.field.p q.1.x.length
    (jBasis C q.1).length q.1.gens.length (lZ q.1 q.2) (jBasis C q.1) q.2 z) hr ?_
  let E2 := encPair encIN encUnary
  have hI2 : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1) E2 QTMTInst.enc :=
    hI.comp (fst _ _)
  have hJ : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => jBasis C q.1.1) E2
    (encList QTMTInst.encFVec) := (jBasis_polyTime hC).comp hI2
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
    clear hI hI2 hJ hg hp hL hs hz hx1 hr; polytime
  have hJl : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => (jBasis C q.1.1).length) E2
    encUnary := by clear hI hI2 hx hg hp hL hs hz hxl hx1 hr; polytime
  have hgl : ComputableInPolyTime (fun q : (QTMTInst × ℕ) × ℕ => q.1.1.gens.length) E2
    encUnary := by clear hI hI2 hx hJ hp hL hs hz hxl hJl hx1 hr; polytime
  exact sysRow_polyTime.comp (g := fun q : (QTMTInst × ℕ) × ℕ =>
    ((q.1.1.field.p, q.1.1.x.length, (jBasis C q.1.1).length, q.1.1.gens.length),
      (lZ q.1.1 q.1.2, jBasis C q.1.1), q.1.2, q.2))
    ((hp.prod (hxl.prod (hJl.prod hgl))).prod ((hL.prod hJ).prod (hs.prod hz)))

theorem rhsG_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => rhsG x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFVec := by
  unfold rhsG
  polytime

theorem sysRhs_polyTime : ComputableInPolyTime sysRhs QTMTInst.enc QTMTInst.encFVec := by
  unfold sysRhs
  refine flatMapWithInput (list := fun I : QTMTInst => List.range I.gens.length)
    (f := fun I s => rhsG I.field.p I.x.length (I.c.getD s []))
    (by have h := qgens_polyTime; polytime) ?_
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) encIN QTMTInst.enc := fst _ _
  have hx1 : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x) encIN QTMTInst.encFVec :=
    qx_polyTime.comp hI
  have hxl : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1.x.length) encIN encUnary := by
    clear hI; polytime
  exact rhsG_polyTime.comp (g := fun q : QTMTInst × ℕ => (q.1.field.p, q.1.x.length,
    q.1.c.getD q.2 [])) ((qp_polyTime.comp hI).prod (hxl.prod
      (listGetDWithInput (qc_polyTime.comp hI) (snd _ _) [])))

theorem allZero_polyTime : ComputableInPolyTime (fun x : List FVec × ℕ => allZero x.1 x.2)
    (encPair (encList QTMTInst.encFVec) encUnary) encBool := by
  unfold allZero
  polytime

theorem zeroC_polyTime : ComputableInPolyTime zeroC QTMTInst.enc encBool :=
  allZero_polyTime.comp (g := fun I : QTMTInst => (I.c, I.field.p)) (qc_polyTime.prod qp_polyTime)

theorem zeroZ_polyTime : ComputableInPolyTime zeroZ QTMTInst.enc QTMTInst.encFVec := by
  have hx := qx_polyTime
  unfold zeroZ
  polytime

theorem bVec_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (bVec C) QTMTInst.enc QTMTInst.encFVec := by
  have hp := qp_polyTime
  have hx := qx_polyTime
  have hg := qgens_polyTime
  have hJ := jBasis_polyTime hC
  have hA := sysMat_polyTime hC
  have hR := sysRhs_polyTime
  have hn : ComputableInPolyTime (fun I : QTMTInst => I.gens.length * I.x.length) QTMTInst.enc
    encUnary := by clear hJ hA hR; polytime
  have hm : ComputableInPolyTime (fun I : QTMTInst => I.x.length +
      I.gens.length * (jBasis C I).length) QTMTInst.enc encUnary := by clear hA hR; polytime
  have hsol : ComputableInPolyTime (fun I : QTMTInst => FpLA.solve I.field.p
      (I.gens.length * I.x.length) (I.x.length + I.gens.length * (jBasis C I).length)
      (sysMat C I) (sysRhs I)) QTMTInst.enc (encOption QTMTInst.encFVec) :=
    FpLA.solve_polyTime.comp (g := fun I : QTMTInst => ((I.field.p, I.gens.length * I.x.length,
      I.x.length + I.gens.length * (jBasis C I).length, sysMat C I), sysRhs I))
      ((hp.prod (hn.prod (hm.prod hA))).prod hR)
  have hbody : ComputableInPolyTime (fun q : QTMTInst × FVec => q.2.take q.1.x.length)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec := by
    have hx1 : ComputableInPolyTime (fun q : QTMTInst × FVec => q.1.x)
      (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.encFVec := hx.comp (fst _ _)
    clear hp hx hg hJ hA hR hn hm hsol
    polytime
  have hopt := optionElimWithInput (encC := QTMTInst.encFVec) (value := fun I : QTMTInst =>
    FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I))
    (fallback := zeroZ) (body := fun I u => u.take I.x.length) hsol zeroZ_polyTime hbody
  unfold bVec
  exact ComputableInPolyTime.ite zeroC_polyTime zeroZ_polyTime hopt

/-- The translated comparison on tuples. -/
def tT (t : QTMTInst.Tuple) (N c : List FVec) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, N, c, x, y,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem tInst_eq_tT (I : QTMTInst) (b : FVec) :
    tInst I b = QTMTInst.equivTuple.symm (tT (QTMTInst.equivTuple I)
      ((List.range I.x.length).map (unitV I.x.length))
      ((List.range I.gens.length).map fun s =>
        affSub (parQ I) (gData I s) (vecNegP I.field.p I.x.length b)
          (vecNegP I.field.p I.x.length b))
      (vecAddP I.field.p I.x.length I.x b) (vecAddP I.field.p I.x.length I.y b)) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [tInst, tT, QTMTInst.equivTuple, Function.comp_def]

theorem tT_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × List FVec × List FVec × FVec × FVec =>
      tT z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encQT (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
      (encPair QTMTInst.encFVec QTMTInst.encFVec)))) encQT := by
  unfold tT
  polytime

theorem tInst_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec => tInst z.1 z.2)
    (encPair QTMTInst.enc QTMTInst.encFVec) QTMTInst.enc := by
  let E := encPair QTMTInst.enc QTMTInst.encFVec
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1) E QTMTInst.enc := fst _ _
  have hb : ComputableInPolyTime (fun z : QTMTInst × FVec => z.2) E QTMTInst.encFVec := snd _ _
  have hp : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1.field.p) E encUnary :=
    qp_polyTime.comp hI
  have hx : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1.x) E QTMTInst.encFVec :=
    qx_polyTime.comp hI
  have hy : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1.y) E QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun z : QTMTInst × FVec => (QTMTInst.equivTuple z.1).2.2.2.2.2.2.2.2.2.2.1) E
        QTMTInst.encFVec by clear hI hb hp hx; polytime)
  have hg : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1.gens) E (encList encPermL) :=
    qgens_polyTime.comp hI
  have hxl : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1.x.length) E encUnary := by
    clear hI hb hp hy hg; polytime
  have hN : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (List.range z.1.x.length).map (unitV z.1.x.length)) E (encList QTMTInst.encFVec) := by
    have hr : ComputableInPolyTime (fun z : QTMTInst × FVec => List.range z.1.x.length) E
        (encList encUnary) := by clear hI hb hp hy hg; polytime
    refine mapWithInput (f := fun (z : QTMTInst × FVec) k => unitV z.1.x.length k) hr ?_
    exact GroupIso.Deg2.Alg2.FpA.unitV_polyTime' (hxl.comp (fst _ _)) (snd _ _)
  have hnb : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      vecNegP z.1.field.p z.1.x.length z.2) E QTMTInst.encFVec := by
    clear hI hx hy hg; polytime
  have hc : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      (List.range z.1.gens.length).map fun s =>
        affSub (parQ z.1) (gData z.1 s) (vecNegP z.1.field.p z.1.x.length z.2)
          (vecNegP z.1.field.p z.1.x.length z.2)) E (encList QTMTInst.encFVec) := by
    have hr : ComputableInPolyTime (fun z : QTMTInst × FVec => List.range z.1.gens.length) E
        (encList encUnary) := by clear hI hb hp hx hy hxl hN hnb; polytime
    refine mapWithInput (f := fun (z : QTMTInst × FVec) s =>
      affSub (parQ z.1) (gData z.1 s) (vecNegP z.1.field.p z.1.x.length z.2)
        (vecNegP z.1.field.p z.1.x.length z.2)) hr ?_
    let E2 := encPair E encUnary
    have hpar : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ => parQ q.1.1) E2 encQPar :=
      parQ_polyTime.comp (hI.comp (fst _ _))
    have hgd : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ => gData q.1.1 q.2) E2
        encQData := gData_polyTime.comp (g := fun q : (QTMTInst × FVec) × ℕ => (q.1.1, q.2))
      ((hI.comp (fst _ _)).prod (snd _ _))
    have hv : ComputableInPolyTime (fun q : (QTMTInst × FVec) × ℕ =>
        vecNegP q.1.1.field.p q.1.1.x.length q.1.2) E2 QTMTInst.encFVec := hnb.comp (fst _ _)
    unfold affSub
    clear hI hb hp hx hy hg hxl hN hnb hr
    polytime
  have hvx : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      vecAddP z.1.field.p z.1.x.length z.1.x z.2) E QTMTInst.encFVec := by
    clear hI hy hg hN hnb hc; polytime
  have hvy : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      vecAddP z.1.field.p z.1.x.length z.1.y z.2) E QTMTInst.encFVec := by
    clear hI hg hN hnb hc hvx; polytime
  have ht : ComputableInPolyTime (fun z : QTMTInst × FVec => QTMTInst.equivTuple z.1) E encQT :=
    tuple_polyTime.comp hI
  have := qtmtOfTuple_polyTime.comp (tT_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (QTMTInst.equivTuple z.1, (List.range z.1.x.length).map (unitV z.1.x.length),
      (List.range z.1.gens.length).map (fun s =>
        affSub (parQ z.1) (gData z.1 s) (vecNegP z.1.field.p z.1.x.length z.2)
          (vecNegP z.1.field.p z.1.x.length z.2)),
      vecAddP z.1.field.p z.1.x.length z.1.x z.2, vecAddP z.1.field.p z.1.x.length z.1.y z.2))
    (ht.prod (hN.prod (hc.prod (hvx.prod hvy)))))
  have e : (fun z : QTMTInst × FVec => tInst z.1 z.2) = fun z : QTMTInst × FVec =>
      QTMTInst.equivTuple.symm (tT (QTMTInst.equivTuple z.1)
        ((List.range z.1.x.length).map (unitV z.1.x.length))
        ((List.range z.1.gens.length).map fun s =>
          affSub (parQ z.1) (gData z.1 s) (vecNegP z.1.field.p z.1.x.length z.2)
            (vecNegP z.1.field.p z.1.x.length z.2))
        (vecAddP z.1.field.p z.1.x.length z.1.x z.2)
        (vecAddP z.1.field.p z.1.x.length z.1.y z.2)) :=
    funext fun z => tInst_eq_tT z.1 z.2
  rw [e]
  exact this

/-- **Step G6 is computed in polynomial time** (for `C ≥ lcC1`). -/
theorem tCall_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (tCall C) encCallSt encCallSt := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  exact (tInst_polyTime.comp (g := fun f : CallSt => (f.1, bVec C f.1))
    (h1.prod ((bVec_polyTime hC).comp h1))).prod (snd _ _)

end GroupIso.W9Deep
