import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Poly
import GroupIso.ThreeTensor.TTI2.Deep.T.T2Poly

/-!
# The balanced one-pair pattern: the tuple tests in polynomial time

The tuple tests of `TTI2/Deep/W17Bal/TupAlg.lean` are computed in polynomial time
(`tupA_polyTime`): at most `budget³` listed triples of marks (each list of marks is truncated at
the unary budget), and for each one operator computation `T(ξ) N₀^{-1}` per mark, the closure
`Alg2.envBasis` of the generators in `d_j × d_j` matrices, one call of `struct:algebra`
(`Cited.ron90_quotient`, through `W15T23.quotA`) and the annihilator dimensions of its field
factors (`W15T23.tstQ`).

Not a section of the paper.
-/

namespace GroupIso.W17Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W9Deep (othJ othL lcC1 qp_polyTime qdk_polyTime qbudget_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime' matInvP_polyTime')
open GroupIso.ThreeTensor.Alg2 (envBasis_polyTime)
open GroupIso.W15T23 (encTr3)
open GroupIso.W16Pair (pairB)

/-- The encoding of a call, a listed vector and a triple of listed vectors. -/
noncomputable abbrev encITS : (QTMTInst × FVec) × (FVec × FVec × FVec) ↪ List Bool :=
  encPair encIT encTr3

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem opBL_polyTime' {γ : Type} {enc : γ ↪ List Bool} (i : ℕ) {I : γ → QTMTInst}
    {t ξ : γ → FVec} (hI : ComputableInPolyTime I enc QTMTInst.enc)
    (ht : ComputableInPolyTime t enc encFVec) (hξ : ComputableInPolyTime ξ enc encFVec) :
    ComputableInPolyTime (fun x => opBL C (I x) i (t x) (ξ x)) enc encFMat := by
  have hN := (n0L_polyTime hC i).comp hI
  have hR : ComputableInPolyTime (fun x => resI C (I x) i (ξ x) (t x) []) enc encFMat :=
    (resL_polyTime i).comp (g := fun x => ((((I x).field.p, (I x).d 1, (I x).d 2, (I x).d i,
      (I x).d (othJ i), (I x).d (othL i)), ξ x, t x, ([] : FMat), n0L C (I x) i) : RIn))
      (((parI_polyTime i).comp hI).prod (hξ.prod (ht.prod ((const _).prod hN))))
  unfold opBL
  exact matMulP_polyTime' (qp_polyTime.comp hI) ((qdk_polyTime _).comp hI) hR
    (matInvP_polyTime' (qp_polyTime.comp hI) ((qdk_polyTime _).comp hI) hN)

theorem kMats_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => kMats C I i) QTMTInst.enc (encList encFMat) := by
  unfold kMats
  exact mapWithInput (f := fun (I : QTMTInst) v =>
      GroupIso.MatrixGroup.Alg.vecToMatR (I.d (othJ i)) (I.d (othJ i)) v) (kBas_polyTime hC i)
    (GroupIso.MatrixGroup.Alg.vecToMatR_polyTime' ((qdk_polyTime _).comp (fst _ _))
      ((qdk_polyTime _).comp (fst _ _)) (snd _ _))

theorem gensT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => gensT C z.1.1 i z.1.2 z.2)
    encITS (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.1.1)
      encITS QTMTInst.enc := (fst _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.1.2)
      encITS encFVec := (snd _ _).comp (fst _ _)
  have hk := (kMats_polyTime hC i).comp hI
  have h1 := opBL_polyTime' hC i hI ht (by polytime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.2.1) encITS encFVec)
  have h2 := opBL_polyTime' hC i hI ht (by polytime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.2.2.1) encITS encFVec)
  have h3 := opBL_polyTime' hC i hI ht (by polytime : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.2.2.2) encITS encFVec)
  simp only [Function.comp_def] at hk
  unfold gensT
  clear hI ht
  polytime

theorem bT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => bT C z.1.1 i z.1.2 z.2)
    encITS (encList encFMat) := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.1.1)
      encITS QTMTInst.enc := (fst _ _).comp (fst _ _)
  have he := envBasis_polyTime.comp (g := fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) =>
    (z.1.1.field.p, z.1.1.d (othJ i), gensT C z.1.1 i z.1.2 z.2))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod (gensT_polyTime hC i)))
  unfold bT
  exact he

theorem algT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => algT C z.1.1 i z.1.2 z.2)
    encITS AlgInst.enc := by
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))
      AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.1.1)
      encITS QTMTInst.enc := (fst _ _).comp (fst _ _)
  exact hs.comp (g := fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) =>
    (z.1.1.field.p, z.1.1.d (othJ i), bT C z.1.1 i z.1.2 z.2, z.1.1.budget))
    ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod ((bT_polyTime hC i).prod
      (qbudget_polyTime.comp hI))))

theorem needT_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => needT C I i) QTMTInst.enc encUnary := by
  have hf : ComputableInPolyTime (fun I : QTMTInst => fK C I i) QTMTInst.enc encUnary :=
    (length_list _).comp (kBas_polyTime hC i)
  have h1 := qdk_polyTime (othJ i)
  unfold needT
  polytime

theorem passT_polyTime (i : ℕ) : ComputableInPolyTime
    (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => passT C z.1.1 i z.1.2 z.2)
    encITS encBool := by
  have hI : ComputableInPolyTime (fun z : (QTMTInst × FVec) × (FVec × FVec × FVec) => z.1.1)
      encITS QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hq := GroupIso.W15T23.quotA_polyTime.comp (algT_polyTime hC i)
  simp only [Function.comp_def] at hq
  have ht := GroupIso.W15T23.tstQ_polyTime.comp (g := fun z : (QTMTInst × FVec) ×
      (FVec × FVec × FVec) => (needT C z.1.1 i, z.1.1.field.p, z.1.1.d (othJ i),
        bT C z.1.1 i z.1.2 z.2, GroupIso.W15T23.quotA (algT C z.1.1 i z.1.2 z.2)))
    (((needT_polyTime hC i).comp hI).prod ((qp_polyTime.comp hI).prod
      (((qdk_polyTime _).comp hI).prod ((bT_polyTime hC i).prod hq))))
  simp only [Function.comp_def] at ht
  unfold passT
  exact ht

omit hC in
theorem triplesI_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => triplesI I i)
    QTMTInst.enc (encList (encPair encFVec (encPair encFVec encFVec))) := by
  have hm : ComputableInPolyTime (fun I : QTMTInst => allVecs I.field.p (I.d i) I.budget)
      QTMTInst.enc (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' qp_polyTime (qdk_polyTime i) qbudget_polyTime
  unfold triplesI
  refine flatMapWithInput hm ?_
  refine flatMapWithInput (hm.comp (fst _ _)) ?_
  exact mapWithInput (f := fun (q : (QTMTInst × FVec) × FVec) (c : FVec) => (q.1.2, q.2, c))
    (hm.comp ((fst _ _).comp (fst _ _))) (by polytime)

theorem tupB_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupB C z.1 i z.2) encIT encBool := by
  have hl := (triplesI_polyTime i).comp (fst QTMTInst.enc encFVec)
  have ht := (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
    (passT_polyTime hC i)
  simp only [Function.comp_def] at hl ht
  unfold tupB
  exact anyWithInput (test := fun (z : QTMTInst × FVec) S => !passT C z.1 i z.2 S)
    (list := fun z => triplesI z.1 i) hl ht

/-- **The tuple test for the unpaired argument is computed in polynomial time.** -/
theorem tupA_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => tupA C z.1 z.2) encIT encBool := by
  have hp : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => pairB C z.1 i) encIT encBool :=
    fun i => (pairBal_polyTime hC i).comp (fst _ _)
  unfold tupA
  exact ComputableInPolyTime.ite (hp 0) (tupB_polyTime hC 0)
    (ComputableInPolyTime.ite (hp 1) (tupB_polyTime hC 1) (tupB_polyTime hC 2))

end GroupIso.W17Bal
