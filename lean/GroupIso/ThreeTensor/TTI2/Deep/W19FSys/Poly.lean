import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Alg
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.PolyGreedy

/-!
# Compatible field-value systems from listed operators: polynomial time

`fsGen_polyTime`: the list algorithm `W19FSys.fsGen` runs in polynomial time. The certificates are
those of `W18FMaps.fsAlg_polyTime` (`TTI2/Deep/W18FMaps/Poly*.lean`) with the operators read from
the input lists: linear algebra over `F_p` (`envBasis`), calls of `struct:algebra`
(`Cited.ron90_quotient`), the field arithmetic of `W18FMaps.PolyArith`, the fold `kField`
(`W18FMaps.kField_polyTime`) and the greedy fold, of bounded additive growth.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19FSys

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W15T23 (quotA entL entL_polyTime quotA_polyTime)
open GroupIso.W18FMaps (selJ piE evalE frobIt regL kField algInst_polyTime' selJ_polyTime
  kField_polyTime evalE_polyTime' entL_polyTime' frobIt_polyTime' regL_polyTime' piE_polyTime
  length_encFElt_evalE encKSt)
open GroupIso.ThreeTensor.Alg2 (envBasis envBasis_polyTime)

/-! ### The fields of an instance -/

theorem tup_polyTime : ComputableInPolyTime FSIn.equivTuple FSIn.enc FSIn.encTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem pp_polyTime : ComputableInPolyTime (fun P : FSIn => P.p) FSIn.enc encUnary := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).1) _ _ by polytime)

theorem pn_polyTime : ComputableInPolyTime (fun P : FSIn => P.n) FSIn.enc encUnary := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.1) _ _ by polytime)

theorem pd0_polyTime : ComputableInPolyTime (fun P : FSIn => P.d0) FSIn.enc encUnary := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.1) _ _ by polytime)

theorem pbudget_polyTime : ComputableInPolyTime (fun P : FSIn => P.budget) FSIn.enc encUnary := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.2.1) _ _ by polytime)

theorem pneed_polyTime : ComputableInPolyTime (fun P : FSIn => P.need) FSIn.enc encUnary := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.2.2.1) _ _ by
    polytime)

theorem pbF_polyTime : ComputableInPolyTime (fun P : FSIn => P.bF) FSIn.enc
    (encList QTMTInst.encFMat) := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.2.2.2.1) _ _ by
    polytime)

theorem pox_polyTime : ComputableInPolyTime (fun P : FSIn => P.ox) FSIn.enc
    (encList QTMTInst.encFMat) := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.2.2.2.2.1) _ _ by
    polytime)

theorem poy_polyTime : ComputableInPolyTime (fun P : FSIn => P.oy) FSIn.enc
    (encList QTMTInst.encFMat) := by
  have h := tup_polyTime
  exact (show ComputableInPolyTime (fun P : FSIn => (FSIn.equivTuple P).2.2.2.2.2.2.2) _ _ by
    polytime)

/-- `FSIn` from its fields. -/
theorem fsIn_polyTime' {α : Type} {encIn : α ↪ List Bool} {p n d0 b c : α → ℕ}
    {bF ox oy : α → List FMat} (hp : ComputableInPolyTime p encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d0 encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hF : ComputableInPolyTime bF encIn (encList QTMTInst.encFMat))
    (hx : ComputableInPolyTime ox encIn (encList QTMTInst.encFMat))
    (hy : ComputableInPolyTime oy encIn (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun a => (⟨p a, n a, d0 a, b a, c a, bF a, ox a, oy a⟩ : FSIn)) encIn
      FSIn.enc := by
  have h : ComputableInPolyTime FSIn.equivTuple.symm FSIn.encTuple FSIn.enc :=
    ComputableInPolyTime.of_eq fun _ => by rw [FSIn.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h.comp (g := fun a => (p a, n a, d0 a, b a, c a, bF a, ox a, oy a))
    (hp.prod (hn.prod (hd.prod (hb.prod (hc.prod (hF.prod (hx.prod hy)))))))

/-! ### The listed algebras -/

/-- The encoding of `(P, S)`. -/
noncomputable abbrev encPS : FSIn × (FMat × FMat) ↪ List Bool :=
  encPair FSIn.enc (encPair QTMTInst.encFMat QTMTInst.encFMat)

theorem gbX_polyTime : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => gbX z.1 z.2) encPS
    (encList QTMTInst.encFMat) := by
  have hI : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => z.1) encPS FSIn.enc := fst _ _
  have hp := pp_polyTime.comp hI
  have hn := pn_polyTime.comp hI
  have hF := pbF_polyTime.comp hI
  simp only [Function.comp_def] at hp hn hF
  have hg : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) =>
      z.1.bF ++ [z.2.1, z.2.2, ([] : FMat)]) encPS (encList QTMTInst.encFMat) := by
    clear hp hn
    polytime
  have he := envBasis_polyTime.comp (g := fun z : FSIn × (FMat × FMat) =>
    (z.1.p, z.1.n, z.1.bF ++ [z.2.1, z.2.2, ([] : FMat)])) (hp.prod (hn.prod hg))
  simp only [Function.comp_def] at he
  unfold gbX
  exact he

theorem gqX_polyTime : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => gqX z.1 z.2) encPS
    AlgInst.encQuotOut := by
  have hI : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => z.1) encPS FSIn.enc := fst _ _
  have hp := pp_polyTime.comp hI
  have hn := pn_polyTime.comp hI
  have hb := pbudget_polyTime.comp hI
  simp only [Function.comp_def] at hp hn hb
  unfold gqX
  exact quotA_polyTime.comp (algInst_polyTime' hp hn gbX_polyTime hb)

theorem gqF_polyTime : ComputableInPolyTime gqF FSIn.enc AlgInst.encQuotOut := by
  unfold gqF
  exact quotA_polyTime.comp (algInst_polyTime' pp_polyTime pn_polyTime pbF_polyTime
    pbudget_polyTime)

theorem gjX_polyTime : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => gjX z.1 z.2) encPS
    encUnary := by
  have hI : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => z.1) encPS FSIn.enc := fst _ _
  have hc := pneed_polyTime.comp hI
  have hp := pp_polyTime.comp hI
  have hn := pn_polyTime.comp hI
  simp only [Function.comp_def] at hc hp hn
  unfold gjX
  exact selJ_polyTime.comp (g := fun z : FSIn × (FMat × FMat) =>
    (z.1.need, z.1.p, z.1.n, gbX z.1 z.2, gqX z.1 z.2))
    (hc.prod (hp.prod (hn.prod (gbX_polyTime.prod gqX_polyTime))))

theorem ggX_polyTime : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) => ggX z.1 z.2) encPS
    (encList encUnary) := by
  have hq := gqX_polyTime
  have hj := gjX_polyTime
  unfold ggX
  polytime

theorem gjF_polyTime : ComputableInPolyTime gjF FSIn.enc encUnary := by
  have hq := gqF_polyTime
  unfold gjF
  polytime

/-! ### The field `𝕂` -/

theorem gpolys_polyTime : ComputableInPolyTime gpolys FSIn.enc (encList (encList encUnary)) := by
  have hg := ggX_polyTime
  have h0 := pd0_polyTime
  have hm : ∀ (os : FSIn → List FMat),
      ComputableInPolyTime os FSIn.enc (encList QTMTInst.encFMat) →
      ComputableInPolyTime (fun P : FSIn =>
        (List.range P.d0).map fun i => ggX P ((os P).getD i [], [])) FSIn.enc
        (encList (encList encUnary)) := by
    intro os hos
    refine mapWithInput (f := fun (P : FSIn) i => ggX P ((os P).getD i [], [])) (by polytime) ?_
    exact hg.comp (g := fun q : FSIn × ℕ => (q.1, ((os q.1).getD q.2 [], ([] : FMat))))
      (by clear hg; polytime)
  have hm2 : ∀ (os : FSIn → List FMat),
      ComputableInPolyTime os FSIn.enc (encList QTMTInst.encFMat) →
      ComputableInPolyTime (fun P : FSIn =>
        (List.range (P.d0 * P.d0)).map fun t =>
          ggX P ((os P).getD (t / P.d0) [], (os P).getD (t % P.d0) [])) FSIn.enc
        (encList (encList encUnary)) := by
    intro os hos
    refine mapWithInput (f := fun (P : FSIn) t =>
      ggX P ((os P).getD (t / P.d0) [], (os P).getD (t % P.d0) [])) (show ComputableInPolyTime (fun P : FSIn => List.range (P.d0 * P.d0)) FSIn.enc
        (encList encUnary) by clear hg hm hos; polytime) ?_
    have hq1 : ComputableInPolyTime (fun q : FSIn × ℕ => q.1) (encPair FSIn.enc encUnary)
        FSIn.enc := fst _ _
    have hd := pd0_polyTime.comp hq1
    have ho := hos.comp hq1
    have hq2 : ComputableInPolyTime (fun q : FSIn × ℕ => q.2) (encPair FSIn.enc encUnary)
        encUnary := snd _ _
    simp only [Function.comp_def] at hd ho
    have h1 : ComputableInPolyTime (fun q : FSIn × ℕ => (os q.1).getD (q.2 / q.1.d0) [])
        (encPair FSIn.enc encUnary) QTMTInst.encFMat :=
      listGetDWithInput ho (by clear hg hm ho; polytime) []
    have h2 : ComputableInPolyTime (fun q : FSIn × ℕ => (os q.1).getD (q.2 % q.1.d0) [])
        (encPair FSIn.enc encUnary) QTMTInst.encFMat :=
      listGetDWithInput ho (by clear hg hm ho h1; polytime) []
    exact hg.comp (g := fun q : FSIn × ℕ =>
      (q.1, ((os q.1).getD (q.2 / q.1.d0) [], (os q.1).getD (q.2 % q.1.d0) [])))
      (hq1.prod (h1.prod h2))
  have a1 := hm _ pox_polyTime
  have a2 := hm _ poy_polyTime
  have a3 := hm2 _ pox_polyTime
  have a4 := hm2 _ poy_polyTime
  have hq := gqF_polyTime
  have hj := gjF_polyTime
  unfold gpolys
  clear hm hm2 hg
  polytime

theorem gkData_polyTime : ComputableInPolyTime gkData FSIn.enc encKSt := by
  have hb := pbudget_polyTime
  unfold gkData
  exact kField_polyTime pp_polyTime (by unfold gcap; polytime) pbudget_polyTime gpolys_polyTime

theorem gkPoly_polyTime : ComputableInPolyTime (fun P => (gkData P).1) FSIn.enc
    (encList encUnary) := (fst _ _).comp gkData_polyTime

theorem grootL_polyTime : ComputableInPolyTime (fun q : FSIn × ℕ => grootL q.1 q.2)
    (encPair FSIn.enc encUnary) encFElt := by
  have h := ((snd (encList encUnary) (encList encFElt)).comp gkData_polyTime).comp
    (fst FSIn.enc encUnary)
  simp only [Function.comp_def] at h
  unfold grootL
  exact listGetDWithInput h (snd _ _) []

theorem gepsE_polyTime : ComputableInPolyTime (fun q : FSIn × ℕ => gepsE q.1 q.2)
    (encPair FSIn.enc encUnary) encFElt := by
  have hI : ComputableInPolyTime (fun q : FSIn × ℕ => q.1) (encPair FSIn.enc encUnary)
      FSIn.enc := fst _ _
  have hp := pp_polyTime.comp hI
  have hk := gkPoly_polyTime.comp hI
  have hq := gqF_polyTime.comp hI
  have hj := gjF_polyTime.comp hI
  have hr := grootL_polyTime.comp (g := fun q : FSIn × ℕ => (q.1, 0)) (by polytime)
  simp only [Function.comp_def] at hp hk hq hj hr
  unfold gepsE gkPres
  exact evalE_polyTime' hp hk (entL_polyTime' hq (snd _ _) hj) hr

/-! ### Values and tests -/

/-- The encoding of `(P, S, y, M)`. -/
noncomputable abbrev encV : FSIn × (FMat × FMat) × FElt × FMat ↪ List Bool :=
  encPair FSIn.enc (encPair (encPair QTMTInst.encFMat QTMTInst.encFMat)
    (encPair encFElt QTMTInst.encFMat))

theorem gvalE_polyTime : ComputableInPolyTime
    (fun z : FSIn × (FMat × FMat) × FElt × FMat => gvalE z.1 z.2.1 z.2.2.1 z.2.2.2) encV
    encFElt := by
  have hPS : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) × FElt × FMat => (z.1, z.2.1))
      encV encPS := by polytime
  have hI : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) × FElt × FMat => z.1) encV
      FSIn.enc := fst _ _
  have hp := pp_polyTime.comp hI
  have hn := pn_polyTime.comp hI
  have hk := gkPoly_polyTime.comp hI
  have hb := gbX_polyTime.comp hPS
  have hq := gqX_polyTime.comp hPS
  have hj := gjX_polyTime.comp hPS
  simp only [Function.comp_def] at hp hn hk hb hq hj
  have hpi := piE_polyTime.comp (g := fun z : FSIn × (FMat × FMat) × FElt × FMat =>
    (z.1.p, z.1.n, gbX z.1 z.2.1, gqX z.1 z.2.1, gjX z.1 z.2.1, z.2.2.2))
    (hp.prod (hn.prod (hb.prod (hq.prod (hj.prod (by polytime))))))
  simp only [Function.comp_def] at hpi
  unfold gvalE gkPres
  exact evalE_polyTime' hp hk hpi (by clear hpi hp hn hk hb hq hj hPS hI; polytime)

/-- The encoding of `(P, S, y)`. -/
noncomputable abbrev encE : FSIn × (FMat × FMat) × FElt ↪ List Bool :=
  encPair FSIn.enc (encPair (encPair QTMTInst.encFMat QTMTInst.encFMat) encFElt)

theorem gextOK_polyTime : ComputableInPolyTime
    (fun z : FSIn × (FMat × FMat) × FElt => gextOK z.1 z.2.1 z.2.2) encE encBool := by
  have hv := gvalE_polyTime
  have he := gepsE_polyTime
  have hbF := pbF_polyTime.comp (fst FSIn.enc (encPair (encPair QTMTInst.encFMat
    QTMTInst.encFMat) encFElt))
  simp only [Function.comp_def] at hbF
  have ht : ComputableInPolyTime (fun r : (FSIn × (FMat × FMat) × FElt) × ℕ =>
      gvalE r.1.1 r.1.2.1 r.1.2.2 (r.1.1.bF.getD r.2 []) == gepsE r.1.1 r.2)
      (encPair encE encUnary) encBool := by
    have hbF' := hbF.comp (fst encE encUnary)
    simp only [Function.comp_def] at hbF'
    have g1 : ComputableInPolyTime (fun r : (FSIn × (FMat × FMat) × FElt) × ℕ =>
        (r.1.1, r.1.2.1, r.1.2.2, r.1.1.bF.getD r.2 []))
        (encPair encE encUnary) encV := by clear hv he hbF; polytime
    have g2 : ComputableInPolyTime (fun r : (FSIn × (FMat × FMat) × FElt) × ℕ =>
        (r.1.1, r.2)) (encPair encE encUnary) (encPair FSIn.enc encUnary) := by
      clear hv he hbF g1 hbF'; polytime
    have a1 := hv.comp g1
    have a2 := he.comp g2
    clear g1 g2
    simp only [Function.comp_def] at a1 a2
    clear hv he hbF hbF'
    polytime
  unfold gextOK
  exact allWith (test := fun (r : (FSIn × (FMat × FMat) × FElt) × ℕ) =>
      gvalE r.1.1 r.1.2.1 r.1.2.2 (r.1.1.bF.getD r.2 []) == gepsE r.1.1 r.2) ht id'
    (by clear ht hv he; polytime)

/-- The encoding of `(P, S, t)`. -/
noncomputable abbrev encY : FSIn × (FMat × FMat) × ℕ ↪ List Bool :=
  encPair FSIn.enc (encPair (encPair QTMTInst.encFMat QTMTInst.encFMat) encUnary)

theorem gcandY_polyTime : ComputableInPolyTime
    (fun z : FSIn × (FMat × FMat) × ℕ => gcandY z.1 z.2.1 z.2.2) encY (encList encFElt) := by
  have g1 : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) × ℕ => (z.1, z.2.1)) encY
      encPS := by polytime
  have hg := ggX_polyTime.comp g1
  clear g1
  simp only [Function.comp_def] at hg
  have hp := pp_polyTime.comp (fst FSIn.enc (encPair (encPair QTMTInst.encFMat
    QTMTInst.encFMat) encUnary))
  simp only [Function.comp_def] at hp
  have hl : ComputableInPolyTime (fun z : FSIn × (FMat × FMat) × ℕ =>
      List.range (FieldPres.deg ⟨z.1.p, ggX z.1 z.2.1⟩)) encY (encList encUnary) := by
    unfold FieldPres.deg
    polytime
  unfold gcandY
  refine mapWithInput (f := fun (z : FSIn × (FMat × FMat) × ℕ) k =>
    frobIt (gkPres z.1) k (grootL z.1 z.2.2)) hl ?_
  have hI : ComputableInPolyTime (fun r : (FSIn × (FMat × FMat) × ℕ) × ℕ => r.1.1)
      (encPair encY encUnary) FSIn.enc := (fst _ _).comp (fst _ _)
  have hp' := pp_polyTime.comp hI
  have hk := gkPoly_polyTime.comp hI
  have g2 : ComputableInPolyTime (fun r : (FSIn × (FMat × FMat) × ℕ) × ℕ =>
      (r.1.1, r.1.2.2)) (encPair encY encUnary) (encPair FSIn.enc encUnary) := by
    clear hl hg hp hp' hk; polytime
  have hr := grootL_polyTime.comp g2
  simp only [Function.comp_def] at hp' hk hr
  unfold gkPres
  exact frobIt_polyTime' hp' hk (snd _ _) hr

/-- The encoding of `(P, os, i, t)`. -/
noncomputable abbrev encX : FSIn × List FMat × ℕ × ℕ ↪ List Bool :=
  encPair FSIn.enc (encPair (encList QTMTInst.encFMat) (encPair encUnary encUnary))

theorem gcandX_polyTime : ComputableInPolyTime
    (fun z : FSIn × List FMat × ℕ × ℕ => gcandX z.1 z.2.1 z.2.2.1 z.2.2.2) encX
    (encList encFElt) := by
  have hY := gcandY_polyTime
  have hE := gextOK_polyTime
  have hV := gvalE_polyTime
  have g1 : ComputableInPolyTime (fun z : FSIn × List FMat × ℕ × ℕ =>
      (z.1, (z.2.1.getD z.2.2.1 [], ([] : FMat)), z.2.2.2)) encX encY := by
    clear hY hE hV
    polytime
  have hl := hY.comp g1
  simp only [Function.comp_def] at hl
  have g2 : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ) × FElt =>
      (r.1.1, (r.1.2.1.getD r.1.2.2.1 [], ([] : FMat)), r.2)) (encPair encX encFElt) encE := by
    clear hY hE hV g1 hl
    polytime
  have ht := hE.comp g2
  simp only [Function.comp_def] at ht
  have hf := filterWithInput (test := fun (z : FSIn × List FMat × ℕ × ℕ) y =>
    gextOK z.1 (z.2.1.getD z.2.2.1 [], []) y) hl ht
  have g3 : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ) × FElt =>
      (r.1.1, (r.1.2.1.getD r.1.2.2.1 [], ([] : FMat)), r.2, r.1.2.1.getD r.1.2.2.1 []))
      (encPair encX encFElt) encV := by
    clear hY hE hV g1 hl g2 ht hf
    polytime
  unfold gcandX
  exact mapWithInput (f := fun (z : FSIn × List FMat × ℕ × ℕ) y =>
    gvalE z.1 (z.2.1.getD z.2.2.1 [], []) y (z.2.1.getD z.2.2.1 [])) hf (hV.comp g3)

/-- The encoding of `(P, os, k, i, t, xk, x)`. -/
noncomputable abbrev encPO : FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt ↪ List Bool :=
  encPair FSIn.enc (encPair (encList QTMTInst.encFMat) (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encFElt encFElt)))))

theorem gpairOK_polyTime : ComputableInPolyTime
    (fun z : FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt =>
      gpairOK z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2) encPO
      encBool := by
  have hY := gcandY_polyTime
  have hE := gextOK_polyTime
  have hV := gvalE_polyTime
  have g1 : ComputableInPolyTime (fun z : FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt =>
      (z.1, (z.2.1.getD z.2.2.1 [], z.2.1.getD z.2.2.2.1 []), z.2.2.2.2.1)) encPO encY := by
    clear hY hE hV
    polytime
  have hl := hY.comp g1
  simp only [Function.comp_def] at hl
  -- the test on `(z, y)`
  have hI : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      r.1.1) (encPair encPO encFElt) FSIn.enc := (fst _ _).comp (fst _ _)
  have hS : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 [])) (encPair encPO encFElt)
      (encPair QTMTInst.encFMat QTMTInst.encFMat) := by
    clear hY hE hV g1 hl
    polytime
  have hy : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      r.2) (encPair encPO encFElt) encFElt := snd _ _
  have hEt := hE.comp (g := fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []), r.2))
    (hI.prod (hS.prod hy))
  have hVk := hV.comp (g := fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []), r.2,
      r.1.2.1.getD r.1.2.2.1 [])) (hI.prod (hS.prod (hy.prod ((fst _ _).comp hS))))
  have hVi := hV.comp (g := fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
    (r.1.1, (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []), r.2,
      r.1.2.1.getD r.1.2.2.2.1 [])) (hI.prod (hS.prod (hy.prod ((snd _ _).comp hS))))
  simp only [Function.comp_def] at hEt hVk hVi
  have ht : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      gextOK r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2 &&
        (gvalE r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2
          (r.1.2.1.getD r.1.2.2.1 []) == r.1.2.2.2.2.2.1) &&
        (gvalE r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2
          (r.1.2.1.getD r.1.2.2.2.1 []) == r.1.2.2.2.2.2.2))
      (encPair encPO encFElt) encBool := by
    have h3 : ComputableInPolyTime (fun t : Bool × FElt × FElt × FElt × FElt =>
        t.1 && (t.2.1 == t.2.2.2.1) && (t.2.2.1 == t.2.2.2.2))
        (encPair encBool (encPair encFElt (encPair encFElt (encPair encFElt encFElt))))
        encBool := by
      clear hY hE hV g1 hl hS hy hI hEt hVk hVi
      polytime
    have hxk : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) ×
        FElt => r.1.2.2.2.2.2.1) (encPair encPO encFElt) encFElt := by
      clear hY hE hV g1 hl hS hy hI hEt hVk hVi h3
      polytime
    have hx : ComputableInPolyTime (fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) ×
        FElt => r.1.2.2.2.2.2.2) (encPair encPO encFElt) encFElt := by
      clear hY hE hV g1 hl hS hy hI hEt hVk hVi h3 hxk
      polytime
    have := h3.comp (g := fun r : (FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) × FElt =>
      (gextOK r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2,
        gvalE r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2
          (r.1.2.1.getD r.1.2.2.1 []),
        gvalE r.1.1 (r.1.2.1.getD r.1.2.2.1 [], r.1.2.1.getD r.1.2.2.2.1 []) r.2
          (r.1.2.1.getD r.1.2.2.2.1 []),
        r.1.2.2.2.2.2.1, r.1.2.2.2.2.2.2)) (hEt.prod (hVk.prod (hVi.prod (hxk.prod hx))))
    simp only [Function.comp_def] at this
    exact this
  unfold gpairOK
  exact anyWithInput (test := fun (z : FSIn × List FMat × ℕ × ℕ × ℕ × FElt × FElt) y =>
    gextOK z.1 (z.2.1.getD z.2.2.1 [], z.2.1.getD z.2.2.2.1 []) y &&
        (gvalE z.1 (z.2.1.getD z.2.2.1 [], z.2.1.getD z.2.2.2.1 []) y
          (z.2.1.getD z.2.2.1 []) == z.2.2.2.2.2.1) &&
        (gvalE z.1 (z.2.1.getD z.2.2.1 [], z.2.1.getD z.2.2.2.1 []) y
          (z.2.1.getD z.2.2.2.1 []) == z.2.2.2.2.2.2)) hl ht

/-! ### The greedy fold -/

/-- The encoding of the parameters `(P, os, o₁, o₂)` of `ggreedy`. -/
noncomputable abbrev encG : FSIn × List FMat × ℕ × ℕ ↪ List Bool :=
  encPair FSIn.enc (encPair (encList QTMTInst.encFMat) (encPair encUnary encUnary))

theorem gstep_polyTime : ComputableInPolyTime
    (fun a : ((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ =>
      gstep a.1.1.1 a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2 a.1.2 a.2)
    (encPair (encPair encG (encList encFElt)) encUnary) (encList encFElt) := by
  have hX := gcandX_polyTime
  have hP := gpairOK_polyTime
  have g1 : ComputableInPolyTime (fun a : ((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ =>
      (a.1.1.1, a.1.1.2.1, a.2, a.1.1.2.2.1 + a.2))
      (encPair (encPair encG (encList encFElt)) encUnary) encX := by
    clear hX hP
    polytime
  have hl := hX.comp g1
  simp only [Function.comp_def] at hl
  have g2 : ComputableInPolyTime
      (fun r : ((((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ) × FElt) × ℕ =>
        (r.1.1.1.1.1, r.1.1.1.1.2.1, r.2, r.1.1.2,
          r.1.1.1.1.2.2.2 + r.2 * r.1.1.1.1.1.d0 + r.1.1.2, r.1.1.1.2.getD r.2 [], r.1.2))
      (encPair (encPair (encPair (encPair encG (encList encFElt)) encUnary) encFElt) encUnary)
      encPO := by
    have h0 := pd0_polyTime.comp (g := fun r : ((((FSIn × List FMat × ℕ × ℕ) × List FElt) ×
      ℕ) × FElt) × ℕ => r.1.1.1.1.1) (show ComputableInPolyTime _ (encPair (encPair (encPair
        (encPair encG (encList encFElt)) encUnary) encFElt) encUnary) FSIn.enc by
          clear hX hP g1 hl; polytime)
    simp only [Function.comp_def] at h0
    clear hX hP g1 hl
    polytime
  have ht := hP.comp g2
  simp only [Function.comp_def] at ht
  have hall : ComputableInPolyTime
      (fun r : (((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ) × FElt =>
        (List.range r.1.2).all fun k => gpairOK r.1.1.1.1 r.1.1.1.2.1 k r.1.2
          (r.1.1.1.2.2.2 + k * r.1.1.1.1.d0 + r.1.2) (r.1.1.2.getD k []) r.2)
      (encPair (encPair (encPair encG (encList encFElt)) encUnary) encFElt) encBool :=
    allWith (test := fun (r : ((((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ) × FElt) × ℕ) =>
      gpairOK r.1.1.1.1.1 r.1.1.1.1.2.1 r.2 r.1.1.2
        (r.1.1.1.1.2.2.2 + r.2 * r.1.1.1.1.1.d0 + r.1.1.2) (r.1.1.1.2.getD r.2 []) r.1.2)
      ht id' (by clear hX hP g1 hl g2 ht; polytime)
  have hf := filterWithInput (test := fun (a : ((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ) x =>
    (List.range a.2).all fun k => gpairOK a.1.1.1 a.1.1.2.1 k a.2
      (a.1.1.2.2.2 + k * a.1.1.1.d0 + a.2) (a.1.2.getD k []) x) hl hall
  have hh := listHeadDWithInput hf (const [])
  unfold gstep
  have hxs : ComputableInPolyTime (fun a : ((FSIn × List FMat × ℕ × ℕ) × List FElt) × ℕ => a.1.2)
      (encPair (encPair encG (encList encFElt)) encUnary) (encList encFElt) := by
    clear hX hP g1 hl g2 ht hall hf hh
    polytime
  have := (listAppend encFElt).comp (hxs.prod ((cons encFElt).comp (hh.prod (const []))))
  simp only [Function.comp_def] at this
  exact this

theorem length_encFElt_gvalE (P : FSIn) (S : FMat × FMat) (y : FElt) (M : FMat) :
    (encFElt (gvalE P S y M)).length ≤ ((gkData P).1.length - 1) * (2 * P.p + 1) :=
  length_encFElt_evalE (gkPres P) _ _

theorem length_encFElt_ggreedy_new (P : FSIn) (os : List FMat) (i t : ℕ) (Q : FElt → Bool) :
    (encFElt (((gcandX P os i t).filter Q).headD [])).length ≤
      ((gkData P).1.length - 1) * (2 * P.p + 1) := by
  cases h : (gcandX P os i t).filter Q with
  | nil => simp
  | cons y l =>
    have hy : y ∈ gcandX P os i t := (List.mem_filter.1 (h ▸ List.mem_cons_self ..)).1
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hy
    exact length_encFElt_gvalE P _ y' _

theorem ggreedy_polyTime : ComputableInPolyTime
    (fun z : FSIn × List FMat × ℕ × ℕ => ggreedy z.1 z.2.1 z.2.2.1 z.2.2.2) encG
    (encList encFElt) := by
  have hgrowth : ComputableInPolyTime (fun z : FSIn × List FMat × ℕ × ℕ =>
      2 * (((gkData z.1).1.length - 1) * (2 * z.1.p + 1)) + 1) encG encUnary := by
    have hk := gkPoly_polyTime.comp (fst FSIn.enc (encPair (encList QTMTInst.encFMat)
      (encPair encUnary encUnary)))
    have hp := pp_polyTime.comp (fst FSIn.enc (encPair (encList QTMTInst.encFMat)
      (encPair encUnary encUnary)))
    simp only [Function.comp_def] at hk hp
    polytime
  unfold ggreedy
  refine foldlWith_of_bounded_growth (par := fun z : FSIn × List FMat × ℕ × ℕ => z)
    (list := fun z => List.range z.1.d0) (init := fun _ => [])
    (step := fun z xs i => gstep z.1 z.2.1 z.2.2.1 z.2.2.2 xs i) id'
    (show ComputableInPolyTime (fun z : FSIn × List FMat × ℕ × ℕ => List.range z.1.d0) encG
      (encList encUnary) by
      have h0 := pd0_polyTime.comp (fst FSIn.enc (encPair (encList QTMTInst.encFMat)
        (encPair encUnary encUnary)))
      simp only [Function.comp_def] at h0
      clear hgrowth; polytime)
    (show ComputableInPolyTime (fun _ : FSIn × List FMat × ℕ × ℕ => ([] : List FElt)) encG
      (encList encFElt) by clear hgrowth; polytime) gstep_polyTime
    hgrowth.polyBounded ?_
  intro z xs i _
  simp only [gstep, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have := length_encFElt_ggreedy_new z.1 z.2.1 i (z.2.2.1 + i) fun x =>
    (List.range i).all fun k => gpairOK z.1 z.2.1 k i (z.2.2.2 + k * z.1.d0 + i) (xs.getD k []) x
  simp only [length_encList] at this
  omega

/-! ### The algorithm -/

/-- **The list algorithm runs in polynomial time** (`tensor:compatible-field-quotients`: "the field and
embeddings can be constructed in `p^{O(d)}` times a polynomial in the explicit operator data"; the
construction paragraph `tensor:compatible-field-quotients`), as `W18FMaps.fsAlg_polyTime`. -/
theorem fsGen_polyTime : ComputableInPolyTime fsGen FSIn.enc
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hp := pp_polyTime
  have h0 := pd0_polyTime
  have hx := pox_polyTime
  have hy := poy_polyTime
  have hk := gkPoly_polyTime
  have hbF := pbF_polyTime
  have hdeg : ComputableInPolyTime (fun P : FSIn => (gkPres P).deg) FSIn.enc encUnary := by
    unfold gkPres FieldPres.deg
    clear hbF
    polytime
  have heps : ComputableInPolyTime (fun P : FSIn =>
      (List.range P.bF.length).map (fun i => regL (gkPres P) (gepsE P i)))
      FSIn.enc (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (P : FSIn) i => regL (gkPres P) (gepsE P i))
      (show ComputableInPolyTime (fun P : FSIn => List.range P.bF.length) FSIn.enc
        (encList encUnary) by polytime) ?_
    have hp' := hp.comp (fst FSIn.enc encUnary)
    have hk' := hk.comp (fst FSIn.enc encUnary)
    simp only [Function.comp_def] at hp' hk'
    unfold gkPres
    exact regL_polyTime' hp' hk' gepsE_polyTime
  have hgr : ∀ (os : FSIn → List FMat) (o1 o2 : FSIn → ℕ),
      ComputableInPolyTime os FSIn.enc (encList QTMTInst.encFMat) →
      ComputableInPolyTime o1 FSIn.enc encUnary → ComputableInPolyTime o2 FSIn.enc encUnary →
      ComputableInPolyTime (fun P : FSIn => (ggreedy P (os P) (o1 P) (o2 P)).map
        (regL (gkPres P))) FSIn.enc (encList QTMTInst.encFMat) := by
    intro os o1 o2 hos ho1 ho2
    have hG := ggreedy_polyTime.comp (g := fun P : FSIn => (P, os P, o1 P, o2 P))
      (id'.prod (hos.prod (ho1.prod ho2)))
    simp only [Function.comp_def] at hG
    refine mapWithInput (f := fun (P : FSIn) e => regL (gkPres P) e) hG ?_
    have hp' := hp.comp (fst FSIn.enc encFElt)
    have hk' := hk.comp (fst FSIn.enc encFElt)
    simp only [Function.comp_def] at hp' hk'
    unfold gkPres
    exact regL_polyTime' hp' hk' (snd _ _)
  have h1 := hgr (fun P => P.ox) (fun _ => 1) (fun P => 1 + 2 * P.d0) hx (const 1)
    (by clear hgr heps hdeg; polytime)
  have h2 := hgr (fun P => P.oy) (fun P => 1 + P.d0)
    (fun P => 1 + 2 * P.d0 + P.d0 * P.d0) hy (by clear hgr heps hdeg h1; polytime)
    (by clear hgr heps hdeg h1; polytime)
  unfold fsGen
  exact hdeg.prod (heps.prod (h1.prod h2))

end GroupIso.W19FSys
