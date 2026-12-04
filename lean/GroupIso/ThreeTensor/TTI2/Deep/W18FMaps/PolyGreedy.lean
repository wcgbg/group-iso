import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.PolyFold

/-!
# Polynomial time of the embeddings and of the greedy choice in `W18FMaps.fsAlg`

Certificates for the coordinates `coordL`, the projections `piE`, the listed polynomials
`polysL`, the field data `kData`, the images `epsE`, the values `valE`, the tests `extOK` and
`pairOK`, the candidates `candY`, `candX`, and the greedy fold `greedy` (one value in normal form
per unit vector, so of bounded additive growth).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W15T23 (entL degL entL_polyTime degL_polyTime)
open GroupIso.W9Deep (lcC1 qp_polyTime qdk_polyTime qx_polyTime qbudget_polyTime)
open GroupIso.ThreeTensor.Alg2 (flatM flatM_polyTime)
open GroupIso.GroupIsoSec.CohomAlg2 (unitV unitV_polyTime')

theorem qy_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.y) QTMTInst.enc
    QTMTInst.encFVec := by
  have ht := GroupIso.Deg2.Alg.tuple_polyTime
  exact (show ComputableInPolyTime
    (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime)

/-! ### Coordinates and projections -/

/-- The encoding of `(p, n, Bs, M)`. -/
noncomputable abbrev encCo : ℕ × ℕ × List FMat × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) QTMTInst.encFMat))

theorem coordL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × FMat => coordL x.1 x.2.1 x.2.2.1 x.2.2.2) encCo
    QTMTInst.encFVec := by
  have hf := flatM_polyTime
  have hrows : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat =>
      (List.range (x.2.1 * x.2.1)).map fun r => x.2.2.1.map fun B =>
        [GroupIso.GroupIsoSec.ModAlg.velt (flatM x.1 x.2.1 B) r]) encCo QTMTInst.encFMat := by
    refine mapWithInput (f := fun (x : ℕ × ℕ × List FMat × FMat) r => x.2.2.1.map fun B =>
        [GroupIso.GroupIsoSec.ModAlg.velt (flatM x.1 x.2.1 B) r]) (by polytime) ?_
    refine mapWithInput (f := fun (q : (ℕ × ℕ × List FMat × FMat) × ℕ) B =>
        [GroupIso.GroupIsoSec.ModAlg.velt (flatM q.1.1 q.1.2.1 B) q.2]) (by polytime) ?_
    polytime
  have g1 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat =>
      ((x.1, x.2.1 * x.2.1, x.2.2.1.length, (List.range (x.2.1 * x.2.1)).map fun r =>
        x.2.2.1.map fun B => [GroupIso.GroupIsoSec.ModAlg.velt (flatM x.1 x.2.1 B) r]),
        flatM x.1 x.2.1 x.2.2.2)) encCo (encPair FpLA.encMatIn encFVec) := by
    polytime
  have hs := FpLA.solve_polyTime.comp g1
  simp only [Function.comp_def] at hs
  unfold coordL
  exact optionGetDWithInput hs (const [])

/-- The encoding of `(p, n, Bs, q, j, M)`. -/
noncomputable abbrev encPi : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat)
    (encPair AlgInst.encQuotOut (encPair encUnary QTMTInst.encFMat))))

theorem piE_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ × FMat =>
      piE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encPi encFElt := by
  have g1 : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ × FMat =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.2.2)) encPi encCo := by polytime
  have hc := coordL_polyTime.comp g1
  simp only [Function.comp_def] at hc
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ × FMat =>
      (List.range x.2.2.1.length).map fun i => entL x.2.2.2.1 i x.2.2.2.2.1) encPi
      (encList encFElt) := by
    refine mapWithInput (f := fun (x : ℕ × ℕ × List FMat × AlgInst.QuotOut × ℕ × FMat) i =>
      entL x.2.2.2.1 i x.2.2.2.2.1) (by polytime) ?_
    clear hc g1
    polytime
  unfold piE
  clear g1
  polytime

/-! ### The field `𝕂` -/

section Poly

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem gXs_polyTime : ComputableInPolyTime (fun q : QTMTInst × FVec × ℕ =>
    gX C q.1 q.2.1 (eV (q.1.d 0) q.2.2, [])) (encPair QTMTInst.enc
      (encPair QTMTInst.encFVec encUnary)) (encList encUnary) := by
  have g1 : ComputableInPolyTime (fun q : QTMTInst × FVec × ℕ =>
      (q.1, q.2.1, (eV (q.1.d 0) q.2.2, ([] : FVec))))
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec encUnary)) encIXS := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec encUnary))
    simp only [Function.comp_def] at h0
    unfold eV
    polytime
  exact (gX_polyTime hC).comp g1

theorem gXp_polyTime : ComputableInPolyTime (fun q : QTMTInst × FVec × ℕ =>
    gX C q.1 q.2.1 (eV (q.1.d 0) (q.2.2 / q.1.d 0), eV (q.1.d 0) (q.2.2 % q.1.d 0)))
    (encPair QTMTInst.enc (encPair QTMTInst.encFVec encUnary)) (encList encUnary) := by
  have g1 : ComputableInPolyTime (fun q : QTMTInst × FVec × ℕ =>
      (q.1, q.2.1, (eV (q.1.d 0) (q.2.2 / q.1.d 0), eV (q.1.d 0) (q.2.2 % q.1.d 0))))
      (encPair QTMTInst.enc (encPair QTMTInst.encFVec encUnary)) encIXS := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec encUnary))
    simp only [Function.comp_def] at h0
    unfold eV
    polytime
  exact (gX_polyTime hC).comp g1

theorem polysL_polyTime : ComputableInPolyTime (polysL C) QTMTInst.enc
    (encList (encList encUnary)) := by
  have hs := gXs_polyTime hC
  have hp := gXp_polyTime hC
  have hx := qx_polyTime
  have hy := qy_polyTime
  have h0 := qdk_polyTime 0
  have hm : ∀ (X : QTMTInst → FVec), ComputableInPolyTime X QTMTInst.enc QTMTInst.encFVec →
      ComputableInPolyTime (fun I : QTMTInst =>
        (List.range (I.d 0)).map fun i => gX C I (X I) (eV (I.d 0) i, [])) QTMTInst.enc
        (encList (encList encUnary)) := by
    intro X hX
    refine mapWithInput (f := fun (I : QTMTInst) i => gX C I (X I) (eV (I.d 0) i, []))
      (by polytime) ?_
    exact hs.comp (g := fun q : QTMTInst × ℕ => (q.1, X q.1, q.2))
      (by clear hs hp; polytime)
  have hm2 : ∀ (X : QTMTInst → FVec), ComputableInPolyTime X QTMTInst.enc QTMTInst.encFVec →
      ComputableInPolyTime (fun I : QTMTInst =>
        (List.range (I.d 0 * I.d 0)).map fun t =>
          gX C I (X I) (eV (I.d 0) (t / I.d 0), eV (I.d 0) (t % I.d 0))) QTMTInst.enc
        (encList (encList encUnary)) := by
    intro X hX
    refine mapWithInput (f := fun (I : QTMTInst) t =>
      gX C I (X I) (eV (I.d 0) (t / I.d 0), eV (I.d 0) (t % I.d 0))) (by polytime) ?_
    exact hp.comp (g := fun q : QTMTInst × ℕ => (q.1, X q.1, q.2))
      (by clear hs hp hm; polytime)
  have a1 := hm _ hx
  have a2 := hm _ hy
  have a3 := hm2 _ hx
  have a4 := hm2 _ hy
  have hq := qF_polyTime hC
  have hj := jF_polyTime hC
  unfold polysL
  clear hm hm2 hs hp
  polytime

theorem kData_polyTime : ComputableInPolyTime (kData C) QTMTInst.enc encKSt := by
  unfold kData
  exact kField_polyTime qp_polyTime (by unfold capL; polytime) qbudget_polyTime
    (polysL_polyTime hC)

theorem kPoly_polyTime : ComputableInPolyTime (fun I => (kData C I).1) QTMTInst.enc
    (encList encUnary) := (fst _ _).comp (kData_polyTime hC)

theorem rootL_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => rootL C q.1 q.2)
    (encPair QTMTInst.enc encUnary) encFElt := by
  have h := ((snd (encList encUnary) (encList encFElt)).comp (kData_polyTime hC)).comp
    (fst QTMTInst.enc encUnary)
  simp only [Function.comp_def] at h
  unfold rootL
  exact listGetDWithInput h (snd _ _) []

theorem epsE_polyTime : ComputableInPolyTime (fun q : QTMTInst × ℕ => epsE C q.1 q.2)
    (encPair QTMTInst.enc encUnary) encFElt := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × ℕ => q.1) (encPair QTMTInst.enc encUnary)
      QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have hk := (kPoly_polyTime hC).comp hI
  have hq := (qF_polyTime hC).comp hI
  have hj := (jF_polyTime hC).comp hI
  have hr := (rootL_polyTime hC).comp (g := fun q : QTMTInst × ℕ => (q.1, 0)) (by polytime)
  simp only [Function.comp_def] at hp hk hq hj hr
  unfold epsE kPres
  exact evalE_polyTime' hp hk (entL_polyTime' hq (snd _ _) hj) hr

/-! ### Values and tests -/

/-- The encoding of `(I, X, S, y, M)`. -/
noncomputable abbrev encV : QTMTInst × FVec × (FVec × FVec) × FElt × FMat ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair (encPair QTMTInst.encFVec
    QTMTInst.encFVec) (encPair encFElt QTMTInst.encFMat)))

theorem valE_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × (FVec × FVec) × FElt × FMat =>
      valE C z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) encV encFElt := by
  have hIXS : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) × FElt × FMat =>
      (z.1, z.2.1, z.2.2.1)) encV encIXS := by polytime
  have hI : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) × FElt × FMat => z.1)
      encV QTMTInst.enc := fst _ _
  have hp := qp_polyTime.comp hI
  have h1 := (qdk_polyTime 1).comp hI
  have hk := (kPoly_polyTime hC).comp hI
  have hb := (bX_polyTime hC).comp hIXS
  have hq := (qX_polyTime hC).comp hIXS
  have hj := (jX_polyTime hC).comp hIXS
  simp only [Function.comp_def] at hp h1 hk hb hq hj
  have hpi := piE_polyTime.comp (g := fun z : QTMTInst × FVec × (FVec × FVec) × FElt × FMat =>
    (z.1.field.p, z.1.d 1, bX C z.1 z.2.1 z.2.2.1, qX C z.1 z.2.1 z.2.2.1, jX C z.1 z.2.1 z.2.2.1,
      z.2.2.2.2)) (hp.prod (h1.prod (hb.prod (hq.prod (hj.prod (by polytime))))))
  simp only [Function.comp_def] at hpi
  unfold valE kPres
  exact evalE_polyTime' hp hk hpi (by clear hpi hp h1 hk hb hq hj hIXS hI; polytime)

/-- The encoding of `(I, X, S, y)`. -/
noncomputable abbrev encE : QTMTInst × FVec × (FVec × FVec) × FElt ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair (encPair QTMTInst.encFVec
    QTMTInst.encFVec) encFElt))

theorem extOK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × (FVec × FVec) × FElt => extOK C z.1 z.2.1 z.2.2.1 z.2.2.2)
    encE encBool := by
  have hbF := bF_polyTime hC
  have hv := valE_polyTime hC
  have he := epsE_polyTime hC
  have ht : ComputableInPolyTime (fun r : (QTMTInst × FVec × (FVec × FVec) × FElt) × ℕ =>
      valE C r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 ((W17FMaps.bF C r.1.1).getD r.2 []) ==
        epsE C r.1.1 r.2) (encPair encE encUnary) encBool := by
    have g1 : ComputableInPolyTime (fun r : (QTMTInst × FVec × (FVec × FVec) × FElt) × ℕ =>
        (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, (W17FMaps.bF C r.1.1).getD r.2 []))
        (encPair encE encUnary) encV := by clear hv he; polytime
    have g2 : ComputableInPolyTime (fun r : (QTMTInst × FVec × (FVec × FVec) × FElt) × ℕ =>
        (r.1.1, r.2)) (encPair encE encUnary) (encPair QTMTInst.enc encUnary) := by
      clear hv he hbF g1; polytime
    have a1 := hv.comp g1
    have a2 := he.comp g2
    clear g1 g2
    simp only [Function.comp_def] at a1 a2
    clear hv he hbF
    polytime
  unfold extOK
  exact allWith (test := fun (r : (QTMTInst × FVec × (FVec × FVec) × FElt) × ℕ) =>
      valE C r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 ((W17FMaps.bF C r.1.1).getD r.2 []) ==
        epsE C r.1.1 r.2) ht id' (by clear ht hv he; polytime)

/-- The encoding of `(I, X, S, t)`. -/
noncomputable abbrev encY : QTMTInst × FVec × (FVec × FVec) × ℕ ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair (encPair QTMTInst.encFVec
    QTMTInst.encFVec) encUnary))

theorem candY_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × (FVec × FVec) × ℕ => candY C z.1 z.2.1 z.2.2.1 z.2.2.2)
    encY (encList encFElt) := by
  have g1 : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) × ℕ =>
      (z.1, z.2.1, z.2.2.1)) encY encIXS := by polytime
  have hg := (gX_polyTime hC).comp g1
  clear g1
  simp only [Function.comp_def] at hg
  have hl : ComputableInPolyTime (fun z : QTMTInst × FVec × (FVec × FVec) × ℕ =>
      List.range (FieldPres.deg ⟨z.1.field.p, gX C z.1 z.2.1 z.2.2.1⟩)) encY (encList encUnary) := by
    unfold FieldPres.deg
    polytime
  unfold candY
  refine mapWithInput (f := fun (z : QTMTInst × FVec × (FVec × FVec) × ℕ) k =>
    frobIt (kPres C z.1) k (rootL C z.1 z.2.2.2)) hl ?_
  have hI : ComputableInPolyTime (fun r : (QTMTInst × FVec × (FVec × FVec) × ℕ) × ℕ => r.1.1)
      (encPair encY encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have hp := qp_polyTime.comp hI
  have hk := (kPoly_polyTime hC).comp hI
  have g2 : ComputableInPolyTime (fun r : (QTMTInst × FVec × (FVec × FVec) × ℕ) × ℕ =>
      (r.1.1, r.1.2.2.2)) (encPair encY encUnary) (encPair QTMTInst.enc encUnary) := by
    clear hl hg hp hk; polytime
  have hr := (rootL_polyTime hC).comp g2
  simp only [Function.comp_def] at hp hk hr
  unfold kPres
  exact frobIt_polyTime' hp hk (snd _ _) hr

/-- The encoding of `(I, X, i, t)`. -/
noncomputable abbrev encX : QTMTInst × FVec × ℕ × ℕ ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair encUnary encUnary))

theorem candX_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × ℕ × ℕ => candX C z.1 z.2.1 z.2.2.1 z.2.2.2) encX
    (encList encFElt) := by
  have hY := candY_polyTime hC
  have hE := extOK_polyTime hC
  have hV := valE_polyTime hC
  have hO := opX_polyTime hC
  have g1 : ComputableInPolyTime (fun z : QTMTInst × FVec × ℕ × ℕ =>
      (z.1, z.2.1, (eV (z.1.d 0) z.2.2.1, ([] : FVec)), z.2.2.2)) encX encY := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec
      (encPair encUnary encUnary)))
    simp only [Function.comp_def] at h0
    unfold eV
    clear hY hE hV hO
    polytime
  have hl := hY.comp g1
  simp only [Function.comp_def] at hl
  have g2 : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ) × FElt =>
      (r.1.1, r.1.2.1, (eV (r.1.1.d 0) r.1.2.2.1, ([] : FVec)), r.2))
      (encPair encX encFElt) encE := by
    have h0 := ((qdk_polyTime 0).comp (fst _ _)).comp (fst encX encFElt)
    simp only [Function.comp_def] at h0
    unfold eV
    clear hY hE hV hO g1 hl
    polytime
  have ht := hE.comp g2
  simp only [Function.comp_def] at ht
  have hf := filterWithInput (test := fun (z : QTMTInst × FVec × ℕ × ℕ) y =>
    extOK C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1, []) y) hl ht
  have g3 : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ) × FElt =>
      (r.1.1, r.1.2.1, (eV (r.1.1.d 0) r.1.2.2.1, ([] : FVec)), r.2,
        opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1)))
      (encPair encX encFElt) encV := by
    have h0 := ((qdk_polyTime 0).comp (fst _ _)).comp (fst encX encFElt)
    have hO' := hO.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ) × FElt =>
      (r.1.1, r.1.2.1, eV (r.1.1.d 0) r.1.2.2.1)) (show ComputableInPolyTime _
        (encPair encX encFElt) (encPair QTMTInst.enc (encPair QTMTInst.encFVec
          QTMTInst.encFVec)) by
        have h0' := ((qdk_polyTime 0).comp (fst _ _)).comp (fst encX encFElt)
        simp only [Function.comp_def] at h0'
        unfold eV
        clear hY hE hV hO g1 hl g2 ht hf
        polytime)
    simp only [Function.comp_def] at h0 hO'
    unfold eV at hO' ⊢
    clear hY hE hV hO g1 hl g2 ht hf
    polytime
  unfold candX
  exact mapWithInput (f := fun (z : QTMTInst × FVec × ℕ × ℕ) y =>
    valE C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1, []) y (opX C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1)))
    hf (hV.comp g3)

/-- The encoding of `(I, X, k, i, t, xk, x)`. -/
noncomputable abbrev encPO : QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encFElt encFElt)))))

theorem pairOK_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt =>
      pairOK C z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) encPO
      encBool := by
  have hY := candY_polyTime hC
  have hE := extOK_polyTime hC
  have hV := valE_polyTime hC
  have hO := opX_polyTime hC
  have g1 : ComputableInPolyTime (fun z : QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt =>
      (z.1, z.2.1, (eV (z.1.d 0) z.2.2.1, eV (z.1.d 0) z.2.2.2.1), z.2.2.2.2.1)) encPO encY := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFElt encFElt))))))
    simp only [Function.comp_def] at h0
    unfold eV
    clear hY hE hV hO
    polytime
  have hl := hY.comp g1
  simp only [Function.comp_def] at hl
  -- the test on `(z, y)`
  have hI : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      r.1.1) (encPair encPO encFElt) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have h0 := (qdk_polyTime 0).comp hI
  simp only [Function.comp_def] at h0
  have hS : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1)) (encPair encPO encFElt)
      (encPair QTMTInst.encFVec QTMTInst.encFVec) := by
    unfold eV
    clear hY hE hV hO g1 hl
    polytime
  have hX : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      r.1.2.1) (encPair encPO encFElt) QTMTInst.encFVec := by
    clear hY hE hV hO g1 hl hS h0
    polytime
  have hy : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      r.2) (encPair encPO encFElt) encFElt := snd _ _
  have hOk := hO.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, r.1.2.1, eV (r.1.1.d 0) r.1.2.2.1)) (hI.prod (hX.prod ((fst _ _).comp hS)))
  have hOi := hO.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, r.1.2.1, eV (r.1.1.d 0) r.1.2.2.2.1)) (hI.prod (hX.prod ((snd _ _).comp hS)))
  have hEt := hE.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, r.1.2.1, (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1), r.2))
    (hI.prod (hX.prod (hS.prod hy)))
  have hVk := hV.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, r.1.2.1, (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1), r.2,
      opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1))) (hI.prod (hX.prod (hS.prod (hy.prod hOk))))
  have hVi := hV.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, r.1.2.1, (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1), r.2,
      opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.2.1))) (hI.prod (hX.prod (hS.prod (hy.prod hOi))))
  simp only [Function.comp_def] at hEt hVk hVi
  have ht : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      extOK C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2 &&
        (valE C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2
          (opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1)) == r.1.2.2.2.2.2.1) &&
        (valE C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2
          (opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.2.1)) == r.1.2.2.2.2.2.2))
      (encPair encPO encFElt) encBool := by
    have h3 : ComputableInPolyTime (fun t : Bool × FElt × FElt × FElt × FElt =>
        t.1 && (t.2.1 == t.2.2.2.1) && (t.2.2.1 == t.2.2.2.2))
        (encPair encBool (encPair encFElt (encPair encFElt (encPair encFElt encFElt))))
        encBool := by
      clear hY hE hV hO g1 hl hOk hOi hS hX hy hI h0 hEt hVk hVi
      polytime
    have hxk : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) ×
        FElt => r.1.2.2.2.2.2.1) (encPair encPO encFElt) encFElt := by
      clear hY hE hV hO g1 hl hOk hOi hS hX hy hI h0 hEt hVk hVi h3
      polytime
    have hx : ComputableInPolyTime (fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) ×
        FElt => r.1.2.2.2.2.2.2) (encPair encPO encFElt) encFElt := by
      clear hY hE hV hO g1 hl hOk hOi hS hX hy hI h0 hEt hVk hVi h3 hxk
      polytime
    have := h3.comp (g := fun r : (QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      (extOK C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2,
        valE C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2
          (opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1)),
        valE C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.1, eV (r.1.1.d 0) r.1.2.2.2.1) r.2
          (opX C r.1.1 r.1.2.1 (eV (r.1.1.d 0) r.1.2.2.2.1)),
        r.1.2.2.2.2.2.1, r.1.2.2.2.2.2.2)) (hEt.prod (hVk.prod (hVi.prod (hxk.prod hx))))
    simp only [Function.comp_def] at this
    exact this
  unfold pairOK
  exact anyWithInput (test := fun (z : QTMTInst × FVec × ℕ × ℕ × ℕ × FElt × FElt) y =>
    extOK C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1, eV (z.1.d 0) z.2.2.2.1) y &&
        (valE C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1, eV (z.1.d 0) z.2.2.2.1) y
          (opX C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1)) == z.2.2.2.2.2.1) &&
        (valE C z.1 z.2.1 (eV (z.1.d 0) z.2.2.1, eV (z.1.d 0) z.2.2.2.1) y
          (opX C z.1 z.2.1 (eV (z.1.d 0) z.2.2.2.1)) == z.2.2.2.2.2.2)) hl ht

/-! ### The greedy fold -/

/-- The encoding of the parameters `(I, X, o₁, o₂)` of `greedy`. -/
noncomputable abbrev encG : QTMTInst × FVec × ℕ × ℕ ↪ List Bool :=
  encPair QTMTInst.enc (encPair QTMTInst.encFVec (encPair encUnary encUnary))

theorem greedyStep_polyTime : ComputableInPolyTime
    (fun a : ((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ =>
      greedyStep C a.1.1.1 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2 a.1.2 a.2)
    (encPair (encPair encG (encList encFElt)) encUnary) (encList encFElt) := by
  have hX := candX_polyTime hC
  have hP := pairOK_polyTime hC
  have g1 : ComputableInPolyTime (fun a : ((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ =>
      (a.1.1.1, a.1.1.2.1, a.2, a.1.1.2.2.1 + a.2))
      (encPair (encPair encG (encList encFElt)) encUnary) encX := by
    clear hX hP
    polytime
  have hl := hX.comp g1
  simp only [Function.comp_def] at hl
  have g2 : ComputableInPolyTime
      (fun r : ((((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ) × FElt) × ℕ =>
        (r.1.1.1.1.1, r.1.1.1.1.2.1, r.2, r.1.1.2,
          r.1.1.1.1.2.2.2 + r.2 * r.1.1.1.1.1.d 0 + r.1.1.2, r.1.1.1.2.getD r.2 [], r.1.2))
      (encPair (encPair (encPair (encPair encG (encList encFElt)) encUnary) encFElt) encUnary)
      encPO := by
    have h0 := (qdk_polyTime 0).comp (g := fun r : ((((QTMTInst × FVec × ℕ × ℕ) × List FElt) ×
      ℕ) × FElt) × ℕ => r.1.1.1.1.1) (show ComputableInPolyTime _ (encPair (encPair (encPair
        (encPair encG (encList encFElt)) encUnary) encFElt) encUnary) QTMTInst.enc by
          clear hX hP g1 hl; polytime)
    simp only [Function.comp_def] at h0
    clear hX hP g1 hl
    polytime
  have ht := hP.comp g2
  simp only [Function.comp_def] at ht
  have hall : ComputableInPolyTime
      (fun r : (((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ) × FElt =>
        (List.range r.1.2).all fun k => pairOK C r.1.1.1.1 r.1.1.1.2.1 k r.1.2
          (r.1.1.1.2.2.2 + k * r.1.1.1.1.d 0 + r.1.2) (r.1.1.2.getD k []) r.2)
      (encPair (encPair (encPair encG (encList encFElt)) encUnary) encFElt) encBool :=
    allWith (test := fun (r : ((((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ) × FElt) × ℕ) =>
      pairOK C r.1.1.1.1.1 r.1.1.1.1.2.1 r.2 r.1.1.2
        (r.1.1.1.1.2.2.2 + r.2 * r.1.1.1.1.1.d 0 + r.1.1.2) (r.1.1.1.2.getD r.2 []) r.1.2)
      ht id' (by clear hX hP g1 hl g2 ht; polytime)
  have hf := filterWithInput (test := fun (a : ((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ) x =>
    (List.range a.2).all fun k => pairOK C a.1.1.1 a.1.1.2.1 k a.2
      (a.1.1.2.2.2 + k * a.1.1.1.d 0 + a.2) (a.1.2.getD k []) x) hl hall
  have hh := listHeadDWithInput hf (const [])
  unfold greedyStep
  have hxs : ComputableInPolyTime (fun a : ((QTMTInst × FVec × ℕ × ℕ) × List FElt) × ℕ => a.1.2)
      (encPair (encPair encG (encList encFElt)) encUnary) (encList encFElt) := by
    clear hX hP g1 hl g2 ht hall hf hh
    polytime
  have := (listAppend encFElt).comp (hxs.prod ((cons encFElt).comp (hh.prod (const []))))
  simp only [Function.comp_def] at this
  exact this

omit hC in
theorem length_encFElt_valE (I : QTMTInst) (X : FVec) (S : FVec × FVec) (y : FElt) (M : FMat) :
    (encFElt (valE C I X S y M)).length ≤ ((kData C I).1.length - 1) * (2 * I.field.p + 1) :=
  length_encFElt_evalE (kPres C I) _ _

omit hC in
theorem length_encFElt_greedy_new (I : QTMTInst) (X : FVec) (i t : ℕ) (P : FElt → Bool) :
    (encFElt (((candX C I X i t).filter P).headD [])).length ≤
      ((kData C I).1.length - 1) * (2 * I.field.p + 1) := by
  cases h : (candX C I X i t).filter P with
  | nil => simp
  | cons y l =>
    have hy : y ∈ candX C I X i t := (List.mem_filter.1 (h ▸ List.mem_cons_self ..)).1
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
    exact length_encFElt_valE (C := C) I X _ y' _

theorem greedy_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × FVec × ℕ × ℕ => greedy C z.1 z.2.1 z.2.2.1 z.2.2.2) encG
    (encList encFElt) := by
  have hgrowth : ComputableInPolyTime (fun z : QTMTInst × FVec × ℕ × ℕ =>
      2 * (((kData C z.1).1.length - 1) * (2 * z.1.field.p + 1)) + 1) encG encUnary := by
    have hk := (kPoly_polyTime hC).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec
      (encPair encUnary encUnary)))
    have hp := qp_polyTime.comp (fst QTMTInst.enc (encPair QTMTInst.encFVec
      (encPair encUnary encUnary)))
    simp only [Function.comp_def] at hk hp
    polytime
  unfold greedy
  refine foldlWith_of_bounded_growth (par := fun z : QTMTInst × FVec × ℕ × ℕ => z)
    (list := fun z => List.range (z.1.d 0)) (init := fun _ => [])
    (step := fun z xs i => greedyStep C z.1 z.2.1 z.2.2.1 z.2.2.2 xs i) id'
    (show ComputableInPolyTime (fun z : QTMTInst × FVec × ℕ × ℕ => List.range (z.1.d 0)) encG
      (encList encUnary) by
      have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc (encPair QTMTInst.encFVec
        (encPair encUnary encUnary)))
      simp only [Function.comp_def] at h0
      clear hgrowth; polytime)
    (show ComputableInPolyTime (fun _ : QTMTInst × FVec × ℕ × ℕ => ([] : List FElt)) encG
      (encList encFElt) by clear hgrowth; polytime) (greedyStep_polyTime hC)
    hgrowth.polyBounded ?_
  intro z xs i _
  simp only [greedyStep, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have := length_encFElt_greedy_new (C := C) z.1 z.2.1 i (z.2.2.1 + i) fun x =>
    (List.range i).all fun k => pairOK C z.1 z.2.1 k i (z.2.2.2 + k * z.1.d 0 + i) (xs.getD k []) x
  simp only [length_encList] at this
  omega

end Poly

end GroupIso.W18FMaps
