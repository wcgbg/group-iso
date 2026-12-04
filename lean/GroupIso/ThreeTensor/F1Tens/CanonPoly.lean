import GroupIso.ThreeTensor.F1Tens.CanonAlg
import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# The canonical common zero block over `F_q` is computed in polynomial time

`canonAlg iqs` (`CanonAlg.lean`) is polynomial-time when the cited maximum-deficiency algorithm
`iqs` is (`canonAlg_polyTime`): one call of `iqs` on an instance built by list operations
(the amplified matrices have size `N = (n + 1) n + (n + 2) m`) and a basis computation over
`F_q`, followed by list operations and matrix-vector products over `F_q`. With the unary budget
`≥ q`, this is the bound `q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)` of `tensor:g7-canonical-boundary`.
-/

namespace GroupIso.ThreeTensor.F1Tens

open Turing.MultiTapeTM ComputableInPolyTime GroupIso
open GroupIso.MTC.Alg (entry mulVecR)

/-- The encoding of instance tuples. -/
abbrev encBT : (ℕ × List ℕ) × ℕ × ℕ × List FMat × ℕ ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))

theorem tuple_polyTime : ComputableInPolyTime BoundaryInst.equivTuple BoundaryInst.enc encBT :=
  of_eq fun _ => rfl

abbrev enc6 : ℕ × ℕ × ℕ × ℕ × ℕ × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary encFMat))))

theorem ampM_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × ℕ × FMat => ampM z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    enc6 encFMat := by
  unfold ampM
  polytime

theorem ampAll_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × List FMat => ampAll z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))))
    (encList encFMat) := by
  unfold ampAll
  have h := ampM_polyTime
  polytime

theorem flatQ_polyTime : ComputableInPolyTime (fun z : ℕ × FMat => flatQ z.1 z.2)
    (encPair encUnary encFMat) encFVec := by
  unfold flatQ
  polytime

theorem unflatQ_polyTime : ComputableInPolyTime (fun z : ℕ × FVec => unflatQ z.1 z.2)
    (encPair encUnary encFVec) encFMat := by
  unfold unflatQ
  polytime

theorem basisQ_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FMat => basisQ ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
    (encList encFMat) := by
  unfold basisQ
  have h1 := flatQ_polyTime
  have h2 := unflatQ_polyTime
  have hp : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FMat => z.1.1)
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
      encUnary := (fst _ _).comp (fst _ _)
  have hpoly : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FMat => z.1.2)
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
      (encList encUnary) := (snd _ _).comp (fst _ _)
  have hN : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FMat => z.2.1)
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
      encUnary := (fst _ _).comp (snd _ _)
  have hL : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FMat => z.2.2)
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
      (encList encFMat) := (snd _ _).comp (snd _ _)
  have hflat : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × ℕ × List FMat => z.2.2.map (flatQ z.2.1))
      (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList encFMat)))
      (encList encFVec) := by
    polytime
  have hsb := FqLA.spanBasis_polyTime' hp hpoly (unary_mul' hN hN) hflat
  polytime

theorem gensU_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × List FVec => gensU z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  unfold gensU
  polytime

theorem imgsU_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × List FMat × List FVec =>
      imgsU ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encList encFVec)))))
    (encList encFVec) := by
  unfold imgsU
  polytime

/-- The cited instance, from the tuple. -/
theorem ampInst_polyTime : ComputableInPolyTime ampInst BoundaryInst.enc MatSpaceInst.enc := by
  have e : ampInst = fun I : BoundaryInst => MatSpaceInst.equivTuple.symm
      ((I.field.p, I.field.poly), sizeN I.n I.m,
        basisQ ⟨I.field.p, I.field.poly⟩ (sizeN I.n I.m)
          (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats), I.budget) := rfl
  rw [e]
  have hs : ComputableInPolyTime MatSpaceInst.equivTuple.symm
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary))) MatSpaceInst.enc :=
    of_eq fun t => by simp only [MatSpaceInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have ht := tuple_polyTime
  have hp : ComputableInPolyTime (fun I : BoundaryInst => I.field.p) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((fst _ _).comp ht)
  have hpoly : ComputableInPolyTime (fun I : BoundaryInst => I.field.poly) BoundaryInst.enc
      (encList encUnary) := (snd _ _).comp ((fst _ _).comp ht)
  have hn : ComputableInPolyTime (fun I : BoundaryInst => I.n) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hm : ComputableInPolyTime (fun I : BoundaryInst => I.m) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht))
  have hM : ComputableInPolyTime (fun I : BoundaryInst => I.mats) BoundaryInst.enc
      (encList encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht)))
  have hb : ComputableInPolyTime (fun I : BoundaryInst => I.budget) BoundaryInst.enc encUnary :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht)))
  have hN : ComputableInPolyTime (fun I : BoundaryInst => sizeN I.n I.m) BoundaryInst.enc
      encUnary := by
    unfold sizeN
    polytime
  have hA := ampAll_polyTime.comp (g := fun I : BoundaryInst =>
    (sizeN I.n I.m, I.n, I.m, I.n + 1, I.mats))
    (hN.prod (hn.prod (hm.prod ((unary_add' hn (const 1)).prod hM))))
  have hB := basisQ_polyTime.comp (g := fun I : BoundaryInst =>
    ((I.field.p, I.field.poly), sizeN I.n I.m, ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats))
    ((hp.prod hpoly).prod (hN.prod hA))
  exact hs.comp (g := fun I : BoundaryInst => ((I.field.p, I.field.poly), sizeN I.n I.m,
      basisQ ⟨I.field.p, I.field.poly⟩ (sizeN I.n I.m)
        (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats), I.budget))
    ((hp.prod hpoly).prod (hN.prod (hB.prod hb)))

/-- **`canonAlg iqs` is polynomial-time** when `iqs` is. -/
theorem canonAlg_polyTime {iqs : MatSpaceInst → List FVec}
    (hiqs : ComputableInPolyTime iqs MatSpaceInst.enc MatSpaceInst.encOut) :
    ComputableInPolyTime (canonAlg iqs) BoundaryInst.enc BoundaryInst.encOut := by
  have ht := tuple_polyTime
  have hp : ComputableInPolyTime (fun I : BoundaryInst => I.field.p) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((fst _ _).comp ht)
  have hpoly : ComputableInPolyTime (fun I : BoundaryInst => I.field.poly) BoundaryInst.enc
      (encList encUnary) := (snd _ _).comp ((fst _ _).comp ht)
  have hn : ComputableInPolyTime (fun I : BoundaryInst => I.n) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ht)
  have hm : ComputableInPolyTime (fun I : BoundaryInst => I.m) BoundaryInst.enc encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ht))
  have hM : ComputableInPolyTime (fun I : BoundaryInst => I.mats) BoundaryInst.enc
      (encList encFMat) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ht)))
  have hT := hiqs.comp ampInst_polyTime
  have hG := gensU_polyTime.comp (g := fun I : BoundaryInst =>
    (I.n, I.n + 1, iqs (ampInst I))) (hn.prod ((unary_add' hn (const 1)).prod hT))
  have hI := imgsU_polyTime.comp (g := fun I : BoundaryInst =>
    ((I.field.p, I.field.poly), I.m, I.n, I.mats, gensU I.n (I.n + 1) (iqs (ampInst I))))
    ((hp.prod hpoly).prod (hm.prod (hn.prod (hM.prod hG))))
  exact hG.prod hI

end GroupIso.ThreeTensor.F1Tens
