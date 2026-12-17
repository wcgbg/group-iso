import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Alg
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Poly

/-!
# The patterns with at least two pairs: polynomial time

The list algorithm of the explicitly tested domain of the patterns with at least two pairs
(`TTI2/Deep/W18Paired/Alg.lean`) is computed in polynomial time: as in the balanced one-pair
pattern (`TTI2/Deep/W17Bal/Poly.lean`) there are at most `budget` marks and listed scalars of
`𝕂`; for each pair, the defect is two rank computations over `F_p` on lists of at most
`|B_l| d_l² + d_l` vectors of length `d_j` and `|B_j| d_j²` vectors of length `d_l`, computed from
the listed insertions `W9Deep.jPart` by contractions.

Not a section of the paper.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.Deg2.Alg2.FpA
open GroupIso.W9Deep (othJ othL lcC1 zDim jPart qp_polyTime qdk_polyTime qx_polyTime
  qbudget_polyTime jPart_polyTime)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.W17Bal (RIn encRIn resL resL_polyTime parI_polyTime resI n0L n0L_polyTime kAll
  kAll_polyTime encIT encG kDN rDN sDN kDN_polyTime rDN_polyTime sDN_polyTime)

variable {γ : Type} {enc : γ ↪ List Bool}

theorem conI_polyTime' (i : ℕ) {I : γ → QTMTInst} {ξ t : γ → FVec}
    (hI : ComputableInPolyTime I enc QTMTInst.enc) (hξ : ComputableInPolyTime ξ enc encFVec)
    (ht : ComputableInPolyTime t enc encFVec) :
    ComputableInPolyTime (fun z => conI (I z) i (ξ z) (t z)) enc encFMat :=
  (resL_polyTime i).comp (g := fun z => ((((I z).field.p, (I z).d 1, (I z).d 2, (I z).d i,
    (I z).d (othJ i), (I z).d (othL i)), ξ z, t z, [], []) : RIn))
    (((parI_polyTime i).comp hI).prod (hξ.prod (ht.prod ((const _).prod (const _)))))

theorem mulVL_polyTime' {p n m : γ → ℕ} {X : γ → FMat} {q : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hX : ComputableInPolyTime X enc encFMat)
    (hq : ComputableInPolyTime q enc encFVec) :
    ComputableInPolyTime (fun z => mulVL (p z) (n z) (m z) (X z) (q z)) enc encFVec := by
  unfold mulVL
  refine mapWithInput (f := fun z r => [dotP (p z) (m z) ((X z).getD r []) (q z)])
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp hn) ?_
  have hd : ComputableInPolyTime (fun y : γ × ℕ => dotP (p y.1) (m y.1) ((X y.1).getD y.2 [])
      (q y.1)) (encPair enc encUnary) encUnary :=
    dotP_polyTime' (hp.comp (fst _ _)) (hm.comp (fst _ _))
      (listGetDWithInput (hX.comp (fst _ _)) (snd _ _) []) (hq.comp (fst _ _))
  exact (by polytime : ComputableInPolyTime (fun k : ℕ => [k]) encUnary (encList encUnary)).comp hd

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem uGen_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => uGen C z.1 i z.2) encIT (encList encFVec) := by
  unfold uGen
  refine flatMapWithInput (list := fun z : QTMTInst × FVec => jPart C z.1 (othL i))
    (f := fun (z : QTMTInst × FVec) (t : FVec) => (List.range (z.1.d (othL i))).map fun s =>
      colL (z.1.d (othJ i)) s (conI z.1 i z.2 t))
    ((jPart_polyTime hC (othL i)).comp (fst _ _)) ?_
  have hI : ComputableInPolyTime (fun q : (QTMTInst × FVec) × FVec => q.1.1)
      (encPair encIT encFVec) QTMTInst.enc := (fst _ _).comp (fst _ _)
  refine mapWithInput (f := fun (q : (QTMTInst × FVec) × FVec) s =>
      colL (q.1.1.d (othJ i)) s (conI q.1.1 i q.1.2 q.2))
    ((by polytime : ComputableInPolyTime (fun k : ℕ => List.range k) encUnary
      (encList encUnary)).comp ((qdk_polyTime _).comp hI)) ?_
  have hI2 : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × ℕ => y.1.1.1)
      (encPair (encPair encIT encFVec) encUnary) QTMTInst.enc := hI.comp (fst _ _)
  exact colL_polyTime' ((qdk_polyTime _).comp hI2) (snd _ _)
    (conI_polyTime' i hI2 ((snd _ _).comp ((fst _ _).comp (fst _ _)))
      ((snd _ _).comp (fst _ _)))

theorem wRows_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => wRows C z.1 i z.2) encIT encFMat := by
  unfold wRows
  refine flatMapWithInput (list := fun z : QTMTInst × FVec => jPart C z.1 (othJ i))
    (f := fun (z : QTMTInst × FVec) (t : FVec) => conI z.1 i z.2 t)
    ((jPart_polyTime hC (othJ i)).comp (fst _ _)) ?_
  exact conI_polyTime' i ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)

theorem wKer_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => wKer C z.1 i z.2) encIT (encList encFVec) := by
  have hw := wRows_polyTime hC i
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec => z.1) encIT QTMTInst.enc := fst _ _
  unfold wKer
  exact FpLA.kernel_polyTime.comp (g := fun z : QTMTInst × FVec =>
    (z.1.field.p, (wRows C z.1 i z.2).length, z.1.d (othL i), wRows C z.1 i z.2))
    ((qp_polyTime.comp hI).prod (((length_list _).comp hw).prod
      (((qdk_polyTime _).comp hI).prod hw)))

theorem resI_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : ((QTMTInst × FVec) × FVec) × FMat => resI C y.1.1.1 i y.1.2 y.1.1.2 y.2)
    encG encFMat := by
  have hI : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.1.1)
      encG QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  exact (resL_polyTime i).comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (((y.1.1.1.field.p, y.1.1.1.d 1, y.1.1.1.d 2, y.1.1.1.d i, y.1.1.1.d (othJ i),
        y.1.1.1.d (othL i)), y.1.2, y.1.1.2, y.2, n0L C y.1.1.1 i) : RIn))
      (((parI_polyTime i).comp hI).prod (((snd _ _).comp (fst _ _)).prod
        (((snd _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).prod
          ((n0L_polyTime hC i).comp hI)))))

theorem xuL_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : ((QTMTInst × FVec) × FVec) × FMat => xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2)
    encG (encList encFVec) := by
  have hI : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.1.1)
      encG QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hIξ : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => (y.1.1.1, y.1.2))
      encG encIT := hI.prod ((snd _ _).comp (fst _ _))
  have hR := resI_polyTime hC i
  have hK := (wKer_polyTime hC i).comp hIξ
  have hU := (uGen_polyTime hC i).comp hIξ
  have hM : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (wKer C y.1.1.1 i y.1.2).map (mulVL y.1.1.1.field.p (y.1.1.1.d (othJ i)) (y.1.1.1.d (othL i))
        (resI C y.1.1.1 i y.1.2 y.1.1.2 y.2))) encG (encList encFVec) := by
    refine mapWithInput (f := fun (y : ((QTMTInst × FVec) × FVec) × FMat) q =>
      mulVL y.1.1.1.field.p (y.1.1.1.d (othJ i)) (y.1.1.1.d (othL i))
        (resI C y.1.1.1 i y.1.2 y.1.1.2 y.2) q) hK ?_
    have hI2 : ComputableInPolyTime
        (fun y : (((QTMTInst × FVec) × FVec) × FMat) × FVec => y.1.1.1.1)
        (encPair encG encFVec) QTMTInst.enc := hI.comp (fst _ _)
    exact mulVL_polyTime' (qp_polyTime.comp hI2) ((qdk_polyTime _).comp hI2)
      ((qdk_polyTime _).comp hI2) (hR.comp (fst _ _)) (snd _ _)
  unfold xuL
  exact (listAppend _).comp (hM.prod hU)

theorem goodP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : ((QTMTInst × FVec) × FVec) × FMat => goodP C y.1.1.1 i y.1.1.2 y.1.2 y.2)
    encG encBool := by
  have hI : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => y.1.1.1)
      encG QTMTInst.enc := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hIξ : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat => (y.1.1.1, y.1.2))
      encG encIT := hI.prod ((snd _ _).comp (fst _ _))
  have hX := xuL_polyTime hC i
  have hW := (wRows_polyTime hC i).comp hIξ
  have h1 : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      FpLA.rank y.1.1.1.field.p (xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2).length (y.1.1.1.d (othJ i))
        (xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2)) encG encUnary :=
    FpLA.rank_polyTime.comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (y.1.1.1.field.p, (xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2).length, y.1.1.1.d (othJ i),
        xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2))
      ((qp_polyTime.comp hI).prod (((length_list _).comp hX).prod
        (((qdk_polyTime _).comp hI).prod hX)))
  have h2 : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      FpLA.rank y.1.1.1.field.p (wRows C y.1.1.1 i y.1.2).length (y.1.1.1.d (othL i))
        (wRows C y.1.1.1 i y.1.2)) encG encUnary :=
    FpLA.rank_polyTime.comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      (y.1.1.1.field.p, (wRows C y.1.1.1 i y.1.2).length, y.1.1.1.d (othL i),
        wRows C y.1.1.1 i y.1.2))
      ((qp_polyTime.comp hI).prod (((length_list _).comp hW).prod
        (((qdk_polyTime _).comp hI).prod hW)))
  have hd : ComputableInPolyTime (fun y : ((QTMTInst × FVec) × FVec) × FMat =>
      y.1.1.1.d (othJ i)) encG encUnary := (qdk_polyTime _).comp hI
  have hlt : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => decide (3 * (q.1 + q.2.1) < q.2.2))
      (encPair encUnary (encPair encUnary encUnary)) encBool := by polytime
  unfold goodP defL
  exact hlt.comp (g := fun y : ((QTMTInst × FVec) × FVec) × FMat =>
    (FpLA.rank y.1.1.1.field.p (xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2).length (y.1.1.1.d (othJ i))
        (xuL C y.1.1.1 i y.1.1.2 y.1.2 y.2),
      FpLA.rank y.1.1.1.field.p (wRows C y.1.1.1 i y.1.2).length (y.1.1.1.d (othL i))
        (wRows C y.1.1.1 i y.1.2), y.1.1.1.d (othJ i))) (h1.prod (h2.prod hd))

theorem inOmP_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => inOmP C z.1 i z.2) encIT encBool := by
  have hk := kAll_polyTime hC i
  have hg := goodP_polyTime hC i
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec =>
      allVecs z.1.field.p (z.1.d i) z.1.budget) encIT (encList encFVec) :=
    GroupIso.MatrixGroup.LCLinks.allVecs_polyTime' (qp_polyTime.comp (fst _ _))
      ((qdk_polyTime i).comp (fst _ _)) (qbudget_polyTime.comp (fst _ _))
  have ht : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).any fun c => goodP C y.1.1 i y.1.2 y.2 c)
      (encPair encIT encFVec) encBool :=
    anyWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodP C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  unfold inOmP
  exact allWithInput (test := fun (z : QTMTInst × FVec) ξ =>
      (kAll C z.1 i).any fun c => goodP C z.1 i z.2 ξ c) hl ht

theorem cLP_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : (QTMTInst × FVec) × FVec => cLP C y.1.1 i y.1.2 y.2) (encPair encIT encFVec)
    encFMat := by
  have hk := kAll_polyTime hC i
  have hg := goodP_polyTime hC i
  have hf : ComputableInPolyTime (fun y : (QTMTInst × FVec) × FVec =>
      (kAll C y.1.1 i).find? (goodP C y.1.1 i y.1.2 y.2)) (encPair encIT encFVec)
      (encOption encFMat) :=
    findWithInput (test := fun (y : (QTMTInst × FVec) × FVec) c => goodP C y.1.1 i y.1.2 y.2 c)
      (list := fun y => kAll C y.1.1 i) (hk.comp ((fst _ _).comp (fst _ _))) hg
  have hd : ComputableInPolyTime (fun o : Option FMat => o.getD []) (encOption encFMat)
      encFMat := by polytime
  unfold cLP
  exact hd.comp hf

theorem piLP_polyTime (i : ℕ) :
    ComputableInPolyTime (fun z : QTMTInst × FVec => piLP C z.1 i z.2) encIT encFVec := by
  have hc := cLP_polyTime hC i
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
      cLP C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2)))
      (encPair encIT encUnary) encFMat :=
    hc.comp (g := fun y : (QTMTInst × FVec) × ℕ =>
      ((y.1.1, y.1.2), unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2)))
      ((fst _ _).prod hu)
  have hrow : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      (cLP C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2))).getD
        (rDN i (y.1.1.d 1) (y.1.1.d 2) y.2) []) (encPair encIT encUnary) encFVec :=
    listGetDWithInput hcL hr []
  have he : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      dotP y.1.1.field.p (y.1.1.d (othJ i))
        ((cLP C y.1.1 i y.1.2 (unitV (y.1.1.d i) (kDN i (y.1.1.d 1) (y.1.1.d 2) y.2))).getD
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
  unfold piLP
  exact mapWithInput (f := fun (z : QTMTInst × FVec) w =>
      [dotP z.1.field.p (z.1.d (othJ i))
        ((cLP C z.1 i z.2 (unitV (z.1.d i) (kDN i (z.1.d 1) (z.1.d 2) w))).getD
          (rDN i (z.1.d 1) (z.1.d 2) w) [])
        (colL (z.1.d (othJ i)) (sDN i (z.1.d 1) (z.1.d 2) w) (n0L C z.1 i))])
    ((by polytime : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary
      (encList encUnary)).comp hD)
    ((by polytime : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary)).comp he)

end GroupIso.W18Paired
