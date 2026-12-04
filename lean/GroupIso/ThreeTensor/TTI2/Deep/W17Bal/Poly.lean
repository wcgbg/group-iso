import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Glue
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.MatrixGroup.Alg.HomogPolyTime
import GroupIso.MatrixGroup.LC.FacCentPolyTime
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.PolyTime

/-!
# The balanced one-pair pattern: polynomial time

The list algorithm of the explicitly tested domain (`TTI2/Deep/W17Bal/Alg.lean`) and the dispatch
`W17Bal.balWith` are computed in polynomial time (`balWith_polyTime`): `p^{d_i}` marks and at most
`budget` listed scalars of `𝕂` (each list is truncated at the unary budget), each tested by one
rank computation over `F_p` on `d_j × d_l` matrices; `π(t)` has `dim Z` entries, each a dot
product with the listed scalar of a unit mark.

Not a section of the paper.
-/

namespace GroupIso.W17Bal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.Deg2.Alg2.FpA
open GroupIso.W9Deep (othJ othL dG blkJ lcC1 bSp zDim qp_polyTime qdk_polyTime qx_polyTime
  qbudget_polyTime dG_polyTime blkJ_polyTime bSp_polyTime)
open GroupIso.W16Pair (ExtOut encExtOut pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs combo)

/-! ### Arithmetic -/

theorem idxN_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => idxN i x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) encUnary := by
  unfold idxN
  by_cases h0 : i = 0
  · simp only [h0, ite_true]; polytime
  · by_cases h1 : i = 1
    · simp only [h1, ite_true, show (1:ℕ) ≠ 0 by norm_num, ite_false]; polytime
    · simp only [h0, h1, ite_false]; polytime

theorem colI_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × FVec => colI i x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) encFVec)
    encFVec := by
  have hi := idxN_polyTime i
  unfold colI
  polytime
abbrev encP6 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))

abbrev RIn : Type := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × FVec × FVec × FMat × FMat
abbrev encRIn : RIn ↪ List Bool :=
  encPair encP6 (encPair encFVec (encPair encFVec (encPair encFMat encFMat)))

theorem resEnt_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : (RIn × ℕ) × ℕ => resEnt y.1.1.1.1 i y.1.1.1.2.1 y.1.1.1.2.2.1 y.1.1.1.2.2.2.1
      y.1.1.1.2.2.2.2.1 y.1.2 y.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2)
    (encPair (encPair encRIn encUnary) encUnary) encUnary := by
  have hc : ComputableInPolyTime (fun y : (RIn × ℕ) × ℕ => colI i y.1.1.1.2.1 y.1.1.1.2.2.1
      y.1.1.1.2.2.2.1 y.1.2 y.2 y.1.1.2.2.1) (encPair (encPair encRIn encUnary) encUnary) encFVec :=
    (colI_polyTime i).comp (g := fun y : (RIn × ℕ) × ℕ => ((y.1.1.1.2.1, y.1.1.1.2.2.1,
      y.1.1.1.2.2.2.1, y.1.2, y.2), y.1.1.2.2.1)) (by polytime)
  have hp : ComputableInPolyTime (fun y : (RIn × ℕ) × ℕ => y.1.1.1.1)
      (encPair (encPair encRIn encUnary) encUnary) encUnary := by polytime
  have h1 : ComputableInPolyTime (fun y : (RIn × ℕ) × ℕ => dotP y.1.1.1.1 y.1.1.1.2.2.2.1 y.1.1.2.1
      (colI i y.1.1.1.2.1 y.1.1.1.2.2.1 y.1.1.1.2.2.2.1 y.1.2 y.2 y.1.1.2.2.1))
      (encPair (encPair encRIn encUnary) encUnary) encUnary :=
    dotP_polyTime' hp (by polytime) (by polytime) hc
  have h2 : ComputableInPolyTime (fun y : (RIn × ℕ) × ℕ => dotP y.1.1.1.1 y.1.1.1.2.2.2.2.1
      (y.1.1.2.2.2.1.getD y.1.2 []) (colL y.1.1.1.2.2.2.2.1 y.2 y.1.1.2.2.2.2))
      (encPair (encPair encRIn encUnary) encUnary) encUnary :=
    dotP_polyTime' hp (by polytime) (by polytime) (colL_polyTime' (by polytime) (by polytime)
      (by polytime))
  have h3 : ComputableInPolyTime (fun y : (RIn × ℕ) × ℕ => y.1.1.1.1 - dotP y.1.1.1.1
      y.1.1.1.2.2.2.2.1 (y.1.1.2.2.2.1.getD y.1.2 []) (colL y.1.1.1.2.2.2.2.1 y.2 y.1.1.2.2.2.2))
      (encPair (encPair encRIn encUnary) encUnary) encUnary := unary_sub' hp h2
  have h4 := md_polyTime' hp (unary_add' h1 h3)
  unfold resEnt
  exact h4

theorem resL_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : RIn =>
      resL x.1.1 i x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encRIn encFMat := by
  have he := resEnt_polyTime i
  unfold resL
  refine mapWithInput (f := fun (x : RIn) r => (List.range x.1.2.2.2.2.2).map fun s =>
    [resEnt x.1.1 i x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 r s x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2])
    (by polytime) ?_
  refine mapWithInput (f := fun (y : RIn × ℕ) s =>
    [resEnt y.1.1.1 i y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2.1 y.2 s y.1.2.1 y.1.2.2.1
      y.1.2.2.2.1 y.1.2.2.2.2]) (by polytime) ?_
  exact (by polytime : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary)).comp he

theorem kDN_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => kDN i x.1 x.2.1 x.2.2) (encPair encUnary (encPair encUnary encUnary))
    encUnary := by
  unfold kDN
  by_cases h0 : i = 0
  · simp only [h0, ite_true]; polytime
  · by_cases h1 : i = 1
    · simp only [h1, ite_true, show (1:ℕ) ≠ 0 by norm_num, ite_false]; polytime
    · simp only [h0, h1, ite_false]; polytime

theorem rDN_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => rDN i x.1 x.2.1 x.2.2) (encPair encUnary (encPair encUnary encUnary))
    encUnary := by
  unfold rDN
  by_cases h0 : i = 0
  · simp only [h0, ite_true]; polytime
  · simp only [h0, ite_false]; polytime

theorem sDN_polyTime (i : ℕ) : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ => sDN i x.1 x.2.1 x.2.2) (encPair encUnary (encPair encUnary encUnary))
    encUnary := by
  unfold sDN
  by_cases h2 : i = 2
  · simp only [h2, ite_true]; polytime
  · simp only [h2, ite_false]; polytime

/-! ### The listed data of a call -/

/-- The encoding of a call and a listed vector. -/
noncomputable abbrev encIT : QTMTInst × FVec ↪ List Bool := encPair QTMTInst.enc QTMTInst.encFVec

theorem parI_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst =>
    (I.field.p, I.d 1, I.d 2, I.d i, I.d (othJ i), I.d (othL i))) QTMTInst.enc encP6 :=
  qp_polyTime.prod ((qdk_polyTime 1).prod ((qdk_polyTime 2).prod ((qdk_polyTime i).prod
    ((qdk_polyTime _).prod (qdk_polyTime _)))))

theorem matV_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FVec => matV x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFVec)) encFMat := by
  unfold matV; polytime

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem n0L_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => n0L C I i) QTMTInst.enc encFMat := by
  have hb := bSp_polyTime hC (othJ i) (othL i)
  have he : ComputableInPolyTime (fun I : QTMTInst => eta0 C I i) QTMTInst.enc encFVec :=
    (headD (encA := encFVec) (encL := encList encFVec) []).comp hb
  exact matV_polyTime.comp (g := fun I : QTMTInst => (I.d (othJ i), I.d (othL i), eta0 C I i))
    ((qdk_polyTime _).prod ((qdk_polyTime _).prod he))

theorem kPairs_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => kPairs C I i)
    QTMTInst.enc (encList (encPair encFMat encFMat)) :=
  mapWithInput (f := fun (I : QTMTInst) M => (blkJ I (othJ i) M, blkJ I (othJ i) M))
    (dG_polyTime hC) ((blkJ_polyTime _).prod (blkJ_polyTime _))

theorem kBas_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => kBas C I i)
    QTMTInst.enc (encList encFVec) :=
  GroupIso.MatrixGroup.Alg.interBasis_polyTime' qp_polyTime (qdk_polyTime _) (qdk_polyTime _)
    (kPairs_polyTime hC i)

theorem kAll_polyTime (i : ℕ) : ComputableInPolyTime (fun I : QTMTInst => kAll C I i)
    QTMTInst.enc (encList encFMat) := by
  have hk := kBas_polyTime hC i
  have hl := GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' qp_polyTime
    ((length_list _).comp hk) qbudget_polyTime
  have hf : ComputableInPolyTime (fun q : QTMTInst × FVec =>
      GroupIso.MatrixGroup.Alg.vecToMatR (q.1.d (othJ i)) (q.1.d (othJ i))
        (combo q.1.field.p (q.1.d (othJ i) * q.1.d (othJ i)) q.2 (kBas C q.1 i)))
      (encPair QTMTInst.enc encFVec) encFMat :=
    GroupIso.MatrixGroup.Alg.vecToMatR_polyTime' ((qdk_polyTime _).comp (fst _ _))
      ((qdk_polyTime _).comp (fst _ _))
      (GroupIso.GroupIsoSec.ModAlg.combo_polyTime' (qp_polyTime.comp (fst _ _))
        (GroupIso.MatrixGroup.LCLinks.mulU_polyTime' ((qdk_polyTime _).comp (fst _ _))
          ((qdk_polyTime _).comp (fst _ _))) (snd _ _) (hk.comp (fst _ _)))
  unfold kAll
  exact mapWithInput (f := fun (I : QTMTInst) u => GroupIso.MatrixGroup.Alg.vecToMatR
      (I.d (othJ i)) (I.d (othJ i)) (combo I.field.p (I.d (othJ i) * I.d (othJ i)) u (kBas C I i)))
    hl hf

/-- The encoding of the inputs `((I, t), ξ), c)` of the test of a scalar. -/
noncomputable abbrev encG : ((QTMTInst × FVec) × FVec) × FMat ↪ List Bool :=
  encPair (encPair encIT encFVec) encFMat

theorem goodB_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : ((QTMTInst × FVec) × FVec) × FMat => goodB C y.1.1.1 i y.1.1.2 y.1.2 y.2)
    encG encBool := by
  have hI : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.1.1)
      encG QTMTInst.enc := by polytime
  have hR : ComputableInPolyTime
      (fun y : ((QTMTInst × FVec) × FVec) × FMat => resI C y.1.1.1 i y.1.2 y.1.1.2 y.2)
      encG encFMat :=
    (resL_polyTime i).comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (((y.1.1.1.field.p, y.1.1.1.d 1, y.1.1.1.d 2, y.1.1.1.d i, y.1.1.1.d (othJ i),
        y.1.1.1.d (othL i)), y.1.2, y.1.1.2, y.2, n0L C y.1.1.1 i) : RIn))
      (((parI_polyTime i).comp hI).prod ((by polytime : ComputableInPolyTime
        (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.2) encG encFVec).prod
        ((by polytime : ComputableInPolyTime
          (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.1.2) encG encFVec).prod
          ((by polytime : ComputableInPolyTime
            (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.2) encG encFMat).prod
            ((n0L_polyTime hC i).comp hI)))))
  have hrk : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      FpLA.rank y.1.1.1.field.p (y.1.1.1.d (othJ i)) (y.1.1.1.d (othL i))
        (resI C y.1.1.1 i y.1.2 y.1.1.2 y.2)) encG encUnary :=
    FpLA.rank_polyTime.comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (y.1.1.1.field.p, y.1.1.1.d (othJ i), y.1.1.1.d (othL i),
        resI C y.1.1.1 i y.1.2 y.1.1.2 y.2))
      ((qp_polyTime.comp hI).prod (((qdk_polyTime _).comp hI).prod
        (((qdk_polyTime _).comp hI).prod hR)))
  have hd : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      y.1.1.1.d (othJ i)) encG encUnary := (qdk_polyTime _).comp hI
  have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (3 * q.1 < q.2))
      (encPair encUnary encUnary) encBool := by polytime
  exact hlt.comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
    (FpLA.rank y.1.1.1.field.p (y.1.1.1.d (othJ i)) (y.1.1.1.d (othL i))
      (resI C y.1.1.1 i y.1.2 y.1.1.2 y.2), y.1.1.1.d (othJ i))) (hrk.prod hd)

theorem inOm_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => inOm C z.1 i z.2) encIT encBool := by
  have hk := kAll_polyTime hC i
  have hg := goodB_polyTime hC i
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      allVecs z.1.field.p (z.1.d i) z.1.budget) encIT (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp (fst _ _))
      ((qdk_polyTime i).comp (fst _ _)) (qbudget_polyTime.comp (fst _ _))
  have ht : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).any fun c => goodB C y.1.1 i y.1.2 y.2 c)
      (encPair encIT encFVec) encBool :=
    anyWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodB C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  unfold inOm
  exact allWithInput (test := fun (z : QTMTInst × FVec) ξ =>
      (kAll C z.1 i).any fun c => goodB C z.1 i z.2 ξ c) hl ht

theorem cL_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : (QTMTInst × FVec) × FVec => cL C y.1.1 i y.1.2 y.2) (encPair encIT encFVec)
    encFMat := by
  have hk := kAll_polyTime hC i
  have hg := goodB_polyTime hC i
  have hf : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).find? (goodB C y.1.1 i y.1.2 y.2)) (encPair encIT encFVec)
      (encOption encFMat) :=
    findWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodB C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  have hd : ComputableInPolyTime (fun o : Option FMat => o.getD []) (encOption encFMat)
      encFMat := by polytime
  unfold cL
  exact hd.comp hf

theorem piL_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => piL C z.1 i z.2) encIT encFVec := by
  have hc := cL_polyTime hC i
  have hI : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => y.1.1)
      (encPair encIT encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hd : ∀ k, ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => y.1.1.d k)
      (encPair encIT encUnary) encUnary := fun k => (qdk_polyTime k).comp hI
  have hz : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => y.2)
      (encPair encIT encUnary) encUnary := snd _ _
  have hk : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      kDN i (y.1.1.d 1) (y.1.1.d 2) y.2) (encPair encIT encUnary) encUnary :=
    (kDN_polyTime i).comp (g := fun y : (QTMTInst × FVec) × ℕ => (y.1.1.d 1, y.1.1.d 2, y.2))
      ((hd 1).prod ((hd 2).prod hz))
  have hr : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      rDN i (y.1.1.d 1) (y.1.1.d 2) y.2) (encPair encIT encUnary) encUnary :=
    (rDN_polyTime i).comp (g := fun y : (QTMTInst × FVec) × ℕ => (y.1.1.d 1, y.1.1.d 2, y.2))
      ((hd 1).prod ((hd 2).prod hz))
  have hs : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      sDN i (y.1.1.d 1) (y.1.1.d 2) y.2) (encPair encIT encUnary) encUnary :=
    (sDN_polyTime i).comp (g := fun y : (QTMTInst × FVec) × ℕ => (y.1.1.d 1, y.1.1.d 2, y.2))
      ((hd 1).prod ((hd 2).prod hz))
  have hu : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2)) (encPair encIT encUnary) encFVec :=
    unitV_polyTime' (hd i) hk
  have hcL : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      cL C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2)))
      (encPair encIT encUnary) encFMat :=
    hc.comp (g := fun y : (QTMTInst × FVec) × ℕ =>
      ((y.1.1, y.1.2), unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2)))
      ((fst _ _).prod hu)
  have hrow : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      (cL C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2))).getD
        (rDN i (y.1.1.d 1) (y.1.1.d 2) y.2) []) (encPair encIT encUnary) encFVec :=
    listGetDWithInput hcL hr []
  have he : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      dotP y.1.1.field.p (y.1.1.d (othJ i))
        ((cL C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2))).getD
          (rDN i (y.1.1.d 1) (y.1.1.d 2) y.2) [])
        (colL (y.1.1.d (othJ i)) (sDN i (y.1.1.d 1) (y.1.1.d 2) y.2) (n0L C y.1.1 i)))
      (encPair encIT encUnary) encUnary :=
    dotP_polyTime' (qp_polyTime.comp hI) (hd _) hrow
      (colL_polyTime' (hd _) hs ((n0L_polyTime hC i).comp hI))
  have hD : ComputableInPolyTime (fun z : QTMTInst × FVec => zDim z.1) encIT encUnary := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc encFVec)
    have h1 := (qdk_polyTime 1).comp (fst QTMTInst.enc encFVec)
    have h2 := (qdk_polyTime 2).comp (fst QTMTInst.enc encFVec)
    exact GroupIso.MatrixGroup.LCLinks.mulU_polyTime'
      (GroupIso.MatrixGroup.LCLinks.mulU_polyTime' h0 h1) h2
  unfold piL
  exact mapWithInput (f := fun (z : QTMTInst × FVec) w =>
      [dotP z.1.field.p (z.1.d (othJ i))
        ((cL C z.1 i z.2 (unitV (z.1.d i) (kDN i (z.1.d 1) (z.1.d 2) w))).getD
          (rDN i (z.1.d 1) (z.1.d 2) w) [])
        (colL (z.1.d (othJ i)) (sDN i (z.1.d 1) (z.1.d 2) w) (n0L C z.1 i))])
    ((by polytime : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary
      (encList encUnary)).comp hD)
    ((by polytime : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary)).comp he)

/-! ### The dispatch -/

omit hC in
theorem extI_polyTime' (hin : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => inOm C z.1 i z.2)
      encIT encBool)
    (hpi : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => piL C z.1 i z.2) encIT encFVec)
    (i : ℕ) : ComputableInPolyTime (extI C i) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hx : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hI.prod (qx_polyTime.comp hI)
  have hy : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.y)) encCallSt encIT :=
    hI.prod (GroupIso.W15Alt.qy_polyTime.comp hI)
  have h0 : ComputableInPolyTime (fun _ : CallSt => (none : Option GroupIso.W14G7P.AltOut))
      encCallSt (encOption GroupIso.W14G7P.encAlt) := const _
  exact h0.prod (((hin i).comp hy).prod (((hpi i).comp hx).prod ((hpi i).comp hy)))

theorem pairBal_polyTime (i : ℕ) :
    ComputableInPolyTime (fun I : QTMTInst => pairB C I i) QTMTInst.enc encBool := by
  have hb := bSp_polyTime hC (othJ i) (othL i)
  unfold pairB
  polytime

/-- **The balanced one-pair pattern is computed in polynomial time** when `algO` is. -/
theorem balWith_polyTime {algO : CallSt → ExtOut}
    (hO : ComputableInPolyTime algO encCallSt encExtOut) :
    ComputableInPolyTime (balWith C algO) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (pairBal_polyTime hC i).comp hI
  have hin := inOm_polyTime hC
  have hpi := piL_polyTime hC
  have hA : ∀ (t : CallSt → FVec), ComputableInPolyTime t encCallSt encFVec →
      ComputableInPolyTime (fun g : CallSt => inOmA C g.1 (t g)) encCallSt encBool := by
    intro t ht
    have h : ∀ i, ComputableInPolyTime (fun g : CallSt => inOm C g.1 i (t g)) encCallSt encBool :=
      fun i => (hin i).comp (g := fun g : CallSt => (g.1, t g)) (hI.prod ht)
    unfold inOmA
    exact ComputableInPolyTime.ite (hp 0) (h 0) (ComputableInPolyTime.ite (hp 1) (h 1) (h 2))
  have hE : ComputableInPolyTime (extA C) encCallSt encExtOut := by
    have h := extI_polyTime' hin hpi
    unfold extA
    exact ComputableInPolyTime.ite (hp 0) (h 0) (ComputableInPolyTime.ite (hp 1) (h 1) (h 2))
  have hx := hA (fun g => g.1.x) (qx_polyTime.comp hI)
  have hy := hA (fun g => g.1.y) (GroupIso.W15Alt.qy_polyTime.comp hI)
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  unfold balWith
  exact ComputableInPolyTime.ite hx hE (ComputableInPolyTime.ite hy h0 hO)

end GroupIso.W17Bal
