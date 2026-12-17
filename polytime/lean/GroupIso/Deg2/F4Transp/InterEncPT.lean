import GroupIso.Deg2.F4Transp.InterEncAlg
import GroupIso.W4DMisc.InterPT

/-!
# `transport:intersection` for images of originally encoded groups: polynomial time

Certificates for `GroupIso/Deg2/F4Transp/InterEncAlg.lean`: the displayed instance, the instance
`qInstE` of `def:QTMT-deg2`, the reading back `coreConv`, the kernel instances and the assembled
algorithm `algE` are polynomial-time, given a polynomial-time algorithm for `def:QTMT-deg2`.
-/

namespace GroupIso.F4Transp

open GroupIso.Deg2 GroupIso.W4DMisc GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM ComputableInPolyTime

local notation "E" => IntersectEncInst.enc

theorem eT_polyTime : ComputableInPolyTime IntersectEncInst.equivTuple E IntersectEncInst.encT :=
  of_eq fun _ => rfl

theorem eT_symm_polyTime :
    ComputableInPolyTime IntersectEncInst.equivTuple.symm IntersectEncInst.encT E :=
  of_eq fun t => by simp only [IntersectEncInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem e_m1 : ComputableInPolyTime (fun I : IntersectEncInst => I.m1) E encUnary := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.1) E encUnary by polytime)

theorem e_gens1 : ComputableInPolyTime (fun I : IntersectEncInst => I.gens1) E
    (encList (encList encUnary)) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.1) E (encList (encList encUnary)) by polytime)

theorem e_comp1 : ComputableInPolyTime (fun I : IntersectEncInst => I.comp1) E
    (encList QTMTInst.encFMat) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.2.1) E (encList QTMTInst.encFMat) by polytime)

theorem e_m2 : ComputableInPolyTime (fun I : IntersectEncInst => I.m2) E encUnary := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.2.2.1) E encUnary by polytime)

theorem e_gens2 : ComputableInPolyTime (fun I : IntersectEncInst => I.gens2) E
    (encList (encList encUnary)) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.2.2.2.1) E (encList (encList encUnary)) by polytime)

theorem e_comp2 : ComputableInPolyTime (fun I : IntersectEncInst => I.comp2) E
    (encList QTMTInst.encFMat) := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.1) E (encList QTMTInst.encFMat) by polytime)

theorem e_budget : ComputableInPolyTime (fun I : IntersectEncInst => I.budget) E encUnary := by
  have h := eT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectEncInst =>
    (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.2) E encUnary by polytime)

/-- The displayed instance as a tuple. -/
theorem dispI_eq (I : IntersectEncInst) : dispI I = IntersectInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, I.comp1, I.comp2, I.u, I.v, I.budget) := rfl

theorem dispI_polyTime : ComputableInPolyTime dispI E IntersectInst.enc := by
  have ho : ComputableInPolyTime IntersectInst.equivTuple.symm encIT IntersectInst.enc :=
    of_eq fun t => by simp only [IntersectInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h := eT_polyTime
  have hT : ComputableInPolyTime (fun I : IntersectEncInst =>
      ((IntersectEncInst.equivTuple I).1, (IntersectEncInst.equivTuple I).2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.1, (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.2)) E encIT := by
    polytime
  rw [show dispI = fun I => IntersectInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, I.comp1, I.comp2, I.u, I.v, I.budget) from
    funext dispI_eq]
  exact ho.comp hT

theorem d_p : ComputableInPolyTime (fun I : IntersectEncInst => (dispI I).field.p) E encUnary :=
  i_p.comp dispI_polyTime

theorem d_a : ComputableInPolyTime (fun I : IntersectEncInst => iA (dispI I)) E encUnary :=
  i_a.comp dispI_polyTime

theorem nV_polyTime : ComputableInPolyTime nV E encUnary := by
  have hp := d_p
  have ha := d_a
  have hb := e_budget
  have := allVecs_polyTime' hp (unary_add' ha ha) hb
  unfold nV
  polytime

section Gens

variable {γ : Type} {enc : γ ↪ List Bool} {J : γ → IntersectEncInst}
  (hJ : ComputableInPolyTime J enc E)
include hJ

theorem parE_polyTime : ComputableInPolyTime (fun x =>
    ((J x).field.p, iA (dispI (J x)) + iA (dispI (J x)), (J x).budget, (J x).m1 + (J x).m2)) enc
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
  (d_p.comp hJ).prod ((unary_add' (d_a.comp hJ) (d_a.comp hJ)).prod
    ((e_budget.comp hJ).prod (unary_add' (e_m1.comp hJ) (e_m2.comp hJ))))

theorem idE_polyTime : ComputableInPolyTime (fun x =>
    idMatP (J x).field.p (iA (dispI (J x)))) enc QTMTInst.encFMat :=
  idMatP_polyTime' (d_p.comp hJ) (d_a.comp hJ)

omit hJ in
theorem shiftL_polyTime {k off : γ → ℕ} (hk : ComputableInPolyTime k enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) :
    ComputableInPolyTime (fun x => (List.range (k x)).map (· + off x)) enc (encList encUnary) :=
  mapWithInput (f := fun x i => i + off x) (range.comp' hk)
    (unary_add' (snd _ _) (hoff.comp (fst _ _)))

end Gens

theorem gen1E_polyTime : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => gen1E z.1 z.2)
    (encPair E encUnary) (encList encUnary) := by
  have h1 := fst E encUnary
  have hc : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => z.1.comp1.getD z.2 [])
      (encPair E encUnary) QTMTInst.encFMat := listGetDWithInput (e_comp1.comp h1) (snd _ _) []
  have hg : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => z.1.gens1.getD z.2 [])
      (encPair E encUnary) (encList encUnary) := listGetDWithInput (e_gens1.comp h1) (snd _ _) []
  have hbd : ComputableInPolyTime (fun z : IntersectEncInst × ℕ =>
      bdL (iA (dispI z.1)) (eMat (dispI z.1) (z.1.comp1.getD z.2 []))
        (idMatP z.1.field.p (iA (dispI z.1)))) (encPair E encUnary) QTMTInst.encFMat :=
    bdL_polyTime.comp (g := fun z : IntersectEncInst × ℕ => (iA (dispI z.1),
      eMat (dispI z.1) (z.1.comp1.getD z.2 []), idMatP z.1.field.p (iA (dispI z.1))))
      ((d_a.comp h1).prod ((eMat_polyTime (dispI_polyTime.comp h1) hc).prod (idE_polyTime h1)))
  have hl : ComputableInPolyTime (fun z : IntersectEncInst × ℕ =>
      z.1.gens1.getD z.2 [] ++ (List.range z.1.m2).map (· + z.1.m1)) (encPair E encUnary)
      (encList encUnary) :=
    listAppend' hg (shiftL_polyTime (e_m2.comp h1) (e_m1.comp h1))
  unfold gen1E
  exact pairPermK_polyTime.comp (g := fun z : IntersectEncInst × ℕ =>
    ((z.1.field.p, iA (dispI z.1) + iA (dispI z.1), z.1.budget, z.1.m1 + z.1.m2),
      (bdL (iA (dispI z.1)) (eMat (dispI z.1) (z.1.comp1.getD z.2 []))
        (idMatP z.1.field.p (iA (dispI z.1))),
        z.1.gens1.getD z.2 [] ++ (List.range z.1.m2).map (· + z.1.m1))))
    ((parE_polyTime h1).prod (hbd.prod hl))

theorem gen2E_polyTime : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => gen2E z.1 z.2)
    (encPair E encUnary) (encList encUnary) := by
  have h1 := fst E encUnary
  have hc : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => z.1.comp2.getD z.2 [])
      (encPair E encUnary) QTMTInst.encFMat := listGetDWithInput (e_comp2.comp h1) (snd _ _) []
  have hg : ComputableInPolyTime (fun z : IntersectEncInst × ℕ => z.1.gens2.getD z.2 [])
      (encPair E encUnary) (encList encUnary) := listGetDWithInput (e_gens2.comp h1) (snd _ _) []
  have hbd : ComputableInPolyTime (fun z : IntersectEncInst × ℕ =>
      bdL (iA (dispI z.1)) (idMatP z.1.field.p (iA (dispI z.1)))
        (eMat (dispI z.1) (z.1.comp2.getD z.2 []))) (encPair E encUnary) QTMTInst.encFMat :=
    bdL_polyTime.comp (g := fun z : IntersectEncInst × ℕ => (iA (dispI z.1),
      idMatP z.1.field.p (iA (dispI z.1)), eMat (dispI z.1) (z.1.comp2.getD z.2 [])))
      ((d_a.comp h1).prod ((idE_polyTime h1).prod (eMat_polyTime (dispI_polyTime.comp h1) hc)))
  have hl : ComputableInPolyTime (fun z : IntersectEncInst × ℕ =>
      List.range z.1.m1 ++ (z.1.gens2.getD z.2 []).map (· + z.1.m1)) (encPair E encUnary)
      (encList encUnary) :=
    listAppend' (range.comp' (e_m1.comp h1))
      (mapWithInput (f := fun (z : IntersectEncInst × ℕ) i => i + z.1.m1) hg
        (unary_add' (snd _ _) (e_m1.comp (h1.comp (fst _ _)))))
  unfold gen2E
  exact pairPermK_polyTime.comp (g := fun z : IntersectEncInst × ℕ =>
    ((z.1.field.p, iA (dispI z.1) + iA (dispI z.1), z.1.budget, z.1.m1 + z.1.m2),
      (bdL (iA (dispI z.1)) (idMatP z.1.field.p (iA (dispI z.1)))
        (eMat (dispI z.1) (z.1.comp2.getD z.2 [])),
        List.range z.1.m1 ++ (z.1.gens2.getD z.2 []).map (· + z.1.m1))))
    ((parE_polyTime h1).prod (hbd.prod hl))

theorem gensE_polyTime : ComputableInPolyTime gensE E (encList (encList encUnary)) := by
  have hl1 : ComputableInPolyTime (fun I : IntersectEncInst => I.gens1.length) E encUnary := by
    have := e_gens1; polytime
  have hl2 : ComputableInPolyTime (fun I : IntersectEncInst => I.gens2.length) E encUnary := by
    have := e_gens2; polytime
  unfold gensE
  exact listAppend' (mapWithInput (f := fun I j => gen1E I j) (range.comp' hl1) gen1E_polyTime)
    (mapWithInput (f := fun I j => gen2E I j) (range.comp' hl2) gen2E_polyTime)

theorem qT_polyTime : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQTI :=
  of_eq fun _ => rfl

/-- `qInstE` as a modification of the tuple of `qInst`. -/
theorem qInstE_eq (I : IntersectEncInst) : qInstE I = QTMTInst.equivTuple.symm
    ((QTMTInst.equivTuple (qInst (dispI I))).1, nV I + (I.m1 + I.m2), gensE I,
      (QTMTInst.equivTuple (qInst (dispI I))).2.2.2) := rfl

theorem qInstE_polyTime : ComputableInPolyTime qInstE E QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm encQTI QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hq : ComputableInPolyTime (fun I : IntersectEncInst =>
      QTMTInst.equivTuple (qInst (dispI I))) E encQTI :=
    qT_polyTime.comp (qInst_polyTime.comp dispI_polyTime)
  have hm : ComputableInPolyTime (fun I : IntersectEncInst => nV I + (I.m1 + I.m2)) E
      encUnary := unary_add' nV_polyTime (unary_add' e_m1 e_m2)
  have hg := gensE_polyTime
  have hT : ComputableInPolyTime (fun I : IntersectEncInst =>
      ((QTMTInst.equivTuple (qInst (dispI I))).1, nV I + (I.m1 + I.m2), gensE I,
        (QTMTInst.equivTuple (qInst (dispI I))).2.2.2)) E encQTI := by
    polytime
  rw [show qInstE = fun I => QTMTInst.equivTuple.symm
    ((QTMTInst.equivTuple (qInst (dispI I))).1, nV I + (I.m1 + I.m2), gensE I,
      (QTMTInst.equivTuple (qInst (dispI I))).2.2.2) from funext qInstE_eq]
  exact ho.comp hT

theorem splitL_polyTime : ComputableInPolyTime (fun z : IntersectEncInst × List ℕ => splitL z.1 z.2)
    (encPair E (encList encUnary)) IntersectEncInst.encPairL := by
  have h1 := fst E (encList encUnary)
  have hpr : ComputableInPolyTime (fun z : IntersectEncInst × List ℕ => projL (nV z.1) z.2)
      (encPair E (encList encUnary)) (encList encUnary) :=
    projL_polyTime.comp (g := fun z : IntersectEncInst × List ℕ => (nV z.1, z.2))
      ((nV_polyTime.comp h1).prod (snd _ _))
  have hm1 := e_m1.comp h1
  have hd : ComputableInPolyTime (fun z : IntersectEncInst × List ℕ =>
      ((projL (nV z.1) z.2).drop z.1.m1).map (· - z.1.m1)) (encPair E (encList encUnary))
      (encList encUnary) := by
    have hdr : ComputableInPolyTime (fun z : IntersectEncInst × List ℕ =>
        (projL (nV z.1) z.2).drop z.1.m1) (encPair E (encList encUnary)) (encList encUnary) := by
      polytime
    exact mapWithInput (f := fun (z : IntersectEncInst × List ℕ) i => i - z.1.m1) hdr
      (unary_sub' (snd _ _) (hm1.comp (fst _ _)))
  have ht : ComputableInPolyTime (fun z : IntersectEncInst × List ℕ =>
      (projL (nV z.1) z.2).take z.1.m1) (encPair E (encList encUnary)) (encList encUnary) := by
    polytime
  unfold splitL
  exact ht.prod hd

/-- The encoding of a transporter answer's content. -/
abbrev encWGE : List ℕ × List (List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList (encList encUnary))

/-- The encoding of core answers. -/
noncomputable abbrev encCore : CoreOut ↪ List Bool :=
  encOption (encPair IntersectEncInst.encPairL (encPair (encList IntersectEncInst.encPairL)
    (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))

theorem coreConv_polyTime : ComputableInPolyTime (fun z : IntersectEncInst × TransOut =>
    coreConv z.1 z.2) (encPair E QTMTInst.encOut) encCore := by
  have h1 := fst E QTMTInst.encOut
  have g1 := fst (encPair E QTMTInst.encOut) encWGE
  have hI : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => q.1.1) (encPair (encPair E QTMTInst.encOut) encWGE) E :=
    h1.comp g1
  have hD := dispI_polyTime.comp hI
  have hw : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => q.2.1) (encPair (encPair E QTMTInst.encOut) encWGE)
      (encList encUnary) := (fst (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hgs : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => q.2.2) (encPair (encPair E QTMTInst.encOut) encWGE)
      (encList (encList encUnary)) :=
    (snd (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hs1 : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => splitL q.1.1 q.2.1)
      (encPair (encPair E QTMTInst.encOut) encWGE) IntersectEncInst.encPairL :=
    splitL_polyTime.comp (g := fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => (q.1.1, q.2.1)) (hI.prod hw)
  have hs2 : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => q.2.2.map (splitL q.1.1))
      (encPair (encPair E QTMTInst.encOut) encWGE) (encList IntersectEncInst.encPairL) :=
    mapWithInput (f := fun (q : (IntersectEncInst × TransOut) × (List ℕ × List (List ℕ))) g =>
      splitL q.1.1 g) hgs (splitL_polyTime.comp (g := fun q : ((IntersectEncInst × TransOut) ×
        (List ℕ × List (List ℕ))) × List ℕ => (q.1.1.1, q.2)) ((hI.comp (fst _ _)).prod (snd _ _)))
  have hW : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => readQ (dispI q.1.1) (wCols (dispI q.1.1) q.2.1))
      (encPair (encPair E QTMTInst.encOut) encWGE) QTMTInst.encFMat :=
    readQ_polyTime.comp (g := fun q : (IntersectEncInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (dispI q.1.1, wCols (dispI q.1.1) q.2.1)) (hD.prod (wCols_polyTime.comp (g := fun q :
        (IntersectEncInst × TransOut) × (List ℕ × List (List ℕ)) => (dispI q.1.1, q.2.1))
        (hD.prod hw)))
  have hD2 : ComputableInPolyTime (fun q : ((IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ))) × List ℕ => dispI q.1.1.1)
      (encPair (encPair (encPair E QTMTInst.encOut) encWGE) (encList encUnary))
      IntersectInst.enc := hD.comp (fst _ _)
  have hG : ComputableInPolyTime (fun q : ((IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ))) × List ℕ => readQ (dispI q.1.1.1) (colsP (dispI q.1.1.1) q.2))
      (encPair (encPair (encPair E QTMTInst.encOut) encWGE) (encList encUnary))
      QTMTInst.encFMat :=
    readQ_polyTime.comp (g := fun q : ((IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ))) × List ℕ => (dispI q.1.1.1, colsP (dispI q.1.1.1) q.2))
      (hD2.prod (colsP_polyTime.comp (g := fun q : ((IntersectEncInst × TransOut) ×
        (List ℕ × List (List ℕ))) × List ℕ => (dispI q.1.1.1, q.2)) (hD2.prod (snd _ _))))
  have hGs := mapWithInput (f := fun (q : (IntersectEncInst × TransOut) ×
    (List ℕ × List (List ℕ))) g => readQ (dispI q.1.1) (colsP (dispI q.1.1) g)) hgs hG
  have hbody : ComputableInPolyTime (fun q : (IntersectEncInst × TransOut) ×
      (List ℕ × List (List ℕ)) => (splitL q.1.1 q.2.1, q.2.2.map (splitL q.1.1),
        readQ (dispI q.1.1) (wCols (dispI q.1.1) q.2.1),
        q.2.2.map fun g => readQ (dispI q.1.1) (colsP (dispI q.1.1) g)))
      (encPair (encPair E QTMTInst.encOut) encWGE)
      (encPair IntersectEncInst.encPairL (encPair (encList IntersectEncInst.encPairL)
        (encPair QTMTInst.encFMat (encList QTMTInst.encFMat)))) :=
    hs1.prod (hs2.prod (hW.prod hGs))
  exact optionMapWithInput (encB := encWGE) (f := fun (z : IntersectEncInst × TransOut) wg =>
      (splitL z.1 wg.1, wg.2.map (splitL z.1), readQ (dispI z.1) (wCols (dispI z.1) wg.1),
        wg.2.map fun g => readQ (dispI z.1) (colsP (dispI z.1) g)))
    (snd E QTMTInst.encOut) hbody

theorem ker1I_eq (I : IntersectEncInst) : ker1I I = IntersectEncInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, I.m1, I.gens1, I.comp1, 0, [], [], I.u, I.u,
      I.budget) := rfl

theorem ker2I_eq (I : IntersectEncInst) : ker2I I = IntersectEncInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, 0, [], [], I.m2, I.gens2, I.comp2, I.v, I.v,
      I.budget) := rfl

theorem ker1I_polyTime : ComputableInPolyTime ker1I E E := by
  have h := eT_polyTime
  have hT : ComputableInPolyTime (fun I : IntersectEncInst =>
      ((IntersectEncInst.equivTuple I).1, (IntersectEncInst.equivTuple I).2.1,
        (IntersectEncInst.equivTuple I).2.2.1, (IntersectEncInst.equivTuple I).2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.1, 0, ([] : List (List ℕ)), ([] : List FMat),
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.2)) E IntersectEncInst.encT := by
    polytime
  rw [show ker1I = fun I => IntersectEncInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, I.m1, I.gens1, I.comp1, 0, [], [], I.u, I.u,
      I.budget) from funext ker1I_eq]
  exact eT_symm_polyTime.comp hT

theorem ker2I_polyTime : ComputableInPolyTime ker2I E E := by
  have h := eT_polyTime
  have hT : ComputableInPolyTime (fun I : IntersectEncInst =>
      ((IntersectEncInst.equivTuple I).1, (IntersectEncInst.equivTuple I).2.1, 0,
        ([] : List (List ℕ)), ([] : List FMat), (IntersectEncInst.equivTuple I).2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.1,
        (IntersectEncInst.equivTuple I).2.2.2.2.2.2.2.2.2.2)) E IntersectEncInst.encT := by
    polytime
  rw [show ker2I = fun I => IntersectEncInst.equivTuple.symm
    ((IntersectEncInst.equivTuple I).1, I.n, 0, [], [], I.m2, I.gens2, I.comp2, I.v, I.v,
      I.budget) from funext ker2I_eq]
  exact eT_symm_polyTime.comp hT

theorem kerL1_polyTime : ComputableInPolyTime kerL1 encCore (encList (encList encUnary)) := by
  unfold kerL1
  polytime

theorem kerL2_polyTime : ComputableInPolyTime kerL2 encCore (encList (encList encUnary)) := by
  unfold kerL2
  polytime

theorem coreE_polyTime {deg2 : QTMTInst → TransOut}
    (h : ComputableInPolyTime deg2 QTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (coreE deg2) E encCore :=
  coreConv_polyTime.comp (g := fun I : IntersectEncInst => (I, deg2 (qInstE I)))
    ((ComputableInPolyTime.id' (encIn := E)).prod (h.comp qInstE_polyTime))

theorem algE_polyTime {deg2 : QTMTInst → TransOut}
    (h : ComputableInPolyTime deg2 QTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (algE deg2) E IntersectEncInst.encOut := by
  have hc := coreE_polyTime h
  have hk1 : ComputableInPolyTime (fun I => kerL1 (coreE deg2 (ker1I I))) E
      (encList (encList encUnary)) := kerL1_polyTime.comp (hc.comp ker1I_polyTime)
  have hk2 : ComputableInPolyTime (fun I => kerL2 (coreE deg2 (ker2I I))) E
      (encList (encList encUnary)) := kerL2_polyTime.comp (hc.comp ker2I_polyTime)
  unfold algE
  exact optionMapWithInput (f := fun I (c : IntersectEncInst.PairL × List IntersectEncInst.PairL ×
      FMat × List FMat) => (c.1, c.2.1, c.2.2.1, c.2.2.2, kerL1 (coreE deg2 (ker1I I)),
        kerL2 (coreE deg2 (ker2I I)))) hc
    (by
      have g1 := fst E (encPair IntersectEncInst.encPairL (encPair (encList IntersectEncInst.encPairL)
        (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))
      have k1 := hk1.comp g1
      have k2 := hk2.comp g1
      polytime)

end GroupIso.F4Transp
