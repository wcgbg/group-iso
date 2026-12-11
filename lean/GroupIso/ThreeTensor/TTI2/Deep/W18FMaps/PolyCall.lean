import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.PolyArith
import GroupIso.ThreeTensor.TTI2.Deep.T.T2Poly

/-!
# Polynomial time of the call-level pieces of `W18FMaps.fsAlg`

Certificates for the basis `bF` of `𝔽`, the operators `opX`, the algebras `bX`, the calls `qX`,
`qF` of `struct:algebra`, the selected factors `selJ`, `jX`, `gX`, `jF`, the coordinates `coordL`
and the projections `piE`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W15T23 (trL fBL nL quotA needL entL degL annDim trL_polyTime fBL_polyTime nL_polyTime
  quotA_polyTime needL_polyTime entL_polyTime degL_polyTime annDim_polyTime)
open GroupIso.W9Deep (lcC1 qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP_polyTime' matInvP_polyTime')
open GroupIso.ThreeTensor.Alg2 (flatM unflatM flatM_polyTime unflatM_polyTime envBasis
  envBasis_polyTime)

/-- The encoding of `(I, X, S)`. -/
noncomputable abbrev encIXS : QTMTInst × FVec × (FVec × FVec) ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec QTMTInst.encFVec))

/-- `AlgInst` from its fields. -/
theorem algInst_polyTime : ComputableInPolyTime AlgInst.equivTuple.symm
    (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary)))
    AlgInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem algInst_polyTime' {α : Type} {encIn : α ↪ List Bool} {p m b : α → ℕ}
    {Bs : α → List FMat} (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hB : ComputableInPolyTime Bs encIn (encList QTMTInst.encFMat))
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => (⟨p x, m x, Bs x, b x⟩ : AlgInst)) encIn AlgInst.enc :=
  algInst_polyTime.comp (g := fun x => (p x, m x, Bs x, b x)) (hp.prod (hm.prod (hB.prod hb)))

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem bF_polyTime : ComputableInPolyTime (W17FMaps.bF C) QTMTInst.enc
    (encList QTMTInst.encFMat) := by
  have hF := fBL_polyTime hC
  have hp := qp_polyTime
  have h1 := qdk_polyTime 1
  have hm : ComputableInPolyTime (fun I : QTMTInst => (fBL C I).map (flatM I.field.p (I.d 1)))
      QTMTInst.enc (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (I : QTMTInst) A => flatM I.field.p (I.d 1) A) (list := fBL C) hF
      (flatM_polyTime.comp (g := fun q : QTMTInst × FMat => (q.1.field.p, q.1.d 1, q.2))
        ((hp.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod (snd _ _))))
  have hs := FpLA.spanBasis_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, I.d 1 * I.d 1, (fBL C I).map (flatM I.field.p (I.d 1))))
    (hp.prod ((unary_mul' h1 h1).prod hm))
  simp only [Function.comp_def] at hs
  unfold W17FMaps.bF W17FMaps.sbL
  exact mapWithInput (f := fun (I : QTMTInst) v => unflatM I.field.p (I.d 1) v) hs
    (unflatM_polyTime.comp (g := fun q : QTMTInst × FVec => (q.1.field.p, q.1.d 1, q.2))
      ((hp.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod (snd _ _))))

theorem opX_polyTime : ComputableInPolyTime (fun q : QTMTInst × FVec × FVec => opX C q.1 q.2.1 q.2.2)
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.encFMat := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FVec × FVec => q.1)
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec QTMTInst.encFVec)) QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h0 := (qdk_polyTime 0).comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have h2 := (qdk_polyTime 2).comp hI
  have hN := (nL_polyTime hC).comp hI
  simp only [Function.comp_def] at hp h0 h1 h2 hN
  have hTN := trL_polyTime.comp (g := fun q : QTMTInst × FVec × FVec => (q.1.d 1, nL C q.1))
    (h1.prod hN)
  have hc := GroupIso.W11DeepT.cM_polyTime.comp (g := fun q : QTMTInst × FVec × FVec =>
    (q.1.field.p, q.1.d 0, q.1.d 1, q.1.d 2, q.2.2, q.2.1))
    (hp.prod (h0.prod (h1.prod (h2.prod ((snd _ _).snd'.prod (snd _ _).fst')))))
  simp only [Function.comp_def] at hTN hc
  have hTC := trL_polyTime.comp (g := fun q : QTMTInst × FVec × FVec =>
    (q.1.d 1, GroupIso.W11DeepT.cM q.1.field.p (q.1.d 0) (q.1.d 1) (q.1.d 2) q.2.2 q.2.1))
    (h1.prod hc)
  simp only [Function.comp_def] at hTC
  unfold opX
  exact matMulP_polyTime' hp h1 (matInvP_polyTime' hp h1 hTN) hTC

theorem bX_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) =>
    bX C z.1 z.2.1 z.2.2) encIXS (encList QTMTInst.encFMat) := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) => z.1) encIXS
      QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hF := (fBL_polyTime hC).comp hI
  have hO := opX_polyTime hC
  have o1 := hO.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) => (z.1, z.2.1, z.2.2.1))
    (by polytime)
  have o2 := hO.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) => (z.1, z.2.1, z.2.2.2))
    (by polytime)
  have o3 := hO.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) => (z.1, z.2.1, ([] : FVec)))
    (by polytime)
  simp only [Function.comp_def] at hp h1 hF o1 o2 o3
  have hg : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) =>
      fBL C z.1 ++ [opX C z.1 z.2.1 z.2.2.1, opX C z.1 z.2.1 z.2.2.2, opX C z.1 z.2.1 []])
      encIXS (encList QTMTInst.encFMat) := by
    clear hO hp h1
    polytime
  have he := envBasis_polyTime.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) =>
    (z.1.field.p, z.1.d 1,
      fBL C z.1 ++ [opX C z.1 z.2.1 z.2.2.1, opX C z.1 z.2.1 z.2.2.2, opX C z.1 z.2.1 []]))
    (hp.prod (h1.prod hg))
  simp only [Function.comp_def] at he
  unfold bX
  exact he

theorem qX_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) =>
    qX C z.1 z.2.1 z.2.2) encIXS AlgInst.encQuotOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) => z.1) encIXS
      QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hb := qbudget_polyTime.comp hI
  simp only [Function.comp_def] at hp h1 hb
  unfold qX
  exact quotA_polyTime.comp (algInst_polyTime' hp h1 (bX_polyTime hC) hb)

theorem qF_polyTime : ComputableInPolyTime (qF C) QTMTInst.enc AlgInst.encQuotOut := by
  unfold qF
  exact quotA_polyTime.comp (algInst_polyTime' qp_polyTime (qdk_polyTime 1) (bF_polyTime hC)
    qbudget_polyTime)

end Poly

/-- The encoding of the inputs `(need, p, n, Bs, out)` of `selJ`. -/
noncomputable abbrev encSel : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    AlgInst.encQuotOut)))

theorem selJ_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut => selJ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encSel encUnary := by
  have g1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) × ℕ =>
      (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2)) (encPair encSel encUnary)
      GroupIso.W15T23.encAD := by
    polytime
  have ha := annDim_polyTime.comp g1
  simp only [Function.comp_def] at ha
  have ht : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) × ℕ =>
      (q.1.2.2.2.2.1.getD q.2 0 == 1) &&
        decide (q.1.1 ≤ annDim q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2))
      (encPair encSel encUnary) encBool := by
    clear g1
    polytime
  have hf := filterWithInput (test := fun (x : ℕ × ℕ × ℕ × List FMat × AlgInst.QuotOut) j =>
      (x.2.2.2.2.1.getD j 0 == 1) && decide (x.1 ≤ annDim x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 j))
    (list := fun x => List.range x.2.2.2.2.1.length) (by polytime) ht
  unfold selJ
  exact listHeadDWithInput hf (by clear ha ht g1 hf; polytime)

section Poly2

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem jX_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) =>
    jX C z.1 z.2.1 z.2.2) encIXS encUnary := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) => z.1) encIXS
      QTMTInst.enc := fst _ _
  have hn := (needL_polyTime hC).comp hI
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  simp only [Function.comp_def] at hn hp h1
  unfold jX
  exact selJ_polyTime.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) =>
    (needL C z.1, z.1.field.p, z.1.d 1, bX C z.1 z.2.1 z.2.2, qX C z.1 z.2.1 z.2.2))
    (hn.prod (hp.prod (h1.prod ((bX_polyTime hC).prod (qX_polyTime hC)))))

theorem gX_polyTime : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) =>
    gX C z.1 z.2.1 z.2.2) encIXS (encList encUnary) := by
  have hq := qX_polyTime hC
  have hj := jX_polyTime hC
  unfold gX
  clear hC
  polytime

theorem jF_polyTime : ComputableInPolyTime (jF C) QTMTInst.enc encUnary := by
  have hq := qF_polyTime hC
  unfold jF
  clear hC
  polytime

end Poly2

end GroupIso.W18FMaps
