import GroupIso.F3Enc.SymSLP
import GroupIso.F3Enc.SLPKitPT
import GroupIso.F2Enc.AlgPT

/-!
# Straight-line programs for the answers with an additive kernel: polynomial time

Polynomial-time certificates for the programs `symSLP` of `GroupIso/F3Enc/SymSLP.lean`
(`prelim:group-encoding`), from those of `GroupIso/F2Enc/AlgPT.lean`, of the program toolkit
(`SLPKitPT.lean`) and of the tagged span closure (`KerBW.lean`).
-/

namespace GroupIso.F3Enc

open GroupIso.F2Enc GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable {S : GrpEncScheme}

local notation "E" => QTMTSymInst.encI S

theorem letterP_polyTime : ComputableInPolyTime (fun x : ℕ × (ℕ × Bool) => letterP x.1 x.2)
    (encPair encUnary (encPair encUnary encBool)) SLP.enc := by
  unfold letterP; polytime

theorem wordP_polyTime : ComputableInPolyTime (fun x : ℕ × List (ℕ × Bool) => wordP x.1 x.2)
    (encPair encUnary (encList (encPair encUnary encBool))) SLP.enc := by
  unfold wordP
  have h := letterP_polyTime
  have hm : ComputableInPolyTime (fun x : ℕ × List (ℕ × Bool) => x.2.map (letterP x.1))
      (encPair encUnary (encList (encPair encUnary encBool))) (encList SLP.enc) :=
    mapWithInput (f := fun (x : ℕ × List (ℕ × Bool)) a => letterP x.1 a) (snd _ _)
      (h.comp (g := fun z : (ℕ × List (ℕ × Bool)) × (ℕ × Bool) => (z.1.1, z.2))
        ((fst _ _).fst'.prod (snd _ _)))
  exact prodP_polyTime.comp hm

theorem nG_polyTime : ComputableInPolyTime (fun I : QTMTSymInst S => nG I) E encUnary :=
  (ComputableInPolyTime.length_list _).comp s_gensE

section Steps

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpres : ComputableInPolyTime pres QuotGrp.enc
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))

include hpres in
theorem liftsP_polyTime : ComputableInPolyTime (liftsP pres (S := S)) E SLP.enc := by
  unfold liftsP
  exact sanitize_polyTime' nG_polyTime (presO_polyTime hpres).fst'.snd'

include hpres in
theorem nL_polyTime : ComputableInPolyTime (nL pres (S := S)) E encUnary := by
  unfold nL
  exact (ComputableInPolyTime.length_list _).comp (Deg2.W3Cl.outs_polyTime' (presO_polyTime hpres).fst'.snd')

include hpres in
theorem relPs_polyTime : ComputableInPolyTime (relPs pres (S := S)) E (encList SLP.enc) := by
  unfold relPs
  exact mapWithInput (f := fun (I : QTMTSymInst S) r => composeP (liftsP pres I) (wordP (nL pres I) r))
    (presO_polyTime hpres).snd'
    (composeP_polyTime' ((liftsP_polyTime hpres).comp (fst _ _))
      (wordP_polyTime.comp (g := fun z : QTMTSymInst S × List (ℕ × Bool) => (nL pres z.1, z.2))
        (((nL_polyTime hpres).comp (fst _ _)).prod (snd _ _))))

include hmemb hpres in
theorem overP_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ =>
    overP memb pres z.1 z.2) (encPair E encPermL) SLP.enc := by
  unfold overP
  have hG : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ =>
      (⟨mX z.1, (presO pres z.1).1.1⟩ : PermGrp)) (encPair E encPermL) PermGrp.enc :=
    permGrp_mk_polyTime'.comp (g := fun z : QTMTSymInst S × List ℕ =>
      (mX z.1, (presO pres z.1).1.1))
      ((mX_polyTime.comp (fst _ _)).prod ((presO_polyTime hpres).fst'.fst'.comp (fst _ _)))
  have hS := slpOf_polyTime' hmemb hG (snd _ _)
  exact composeP_polyTime' ((liftsP_polyTime hpres).comp (fst _ _))
    (headP_polyTime' (sanitize_polyTime' ((nL_polyTime hpres).comp (fst _ _)) hS))

include hmemb hpres in
theorem corrPs_polyTime : ComputableInPolyTime (corrPs memb pres (S := S)) E (encList SLP.enc) := by
  unfold corrPs
  have hl : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => (lamGens z.1).getD z.2 [])
      (encPair E encUnary) encPermL := listGetDWithInput (lamGens_polyTime.comp (fst _ _)) (snd _ _) _
  have ho := (overP_polyTime hmemb hpres).comp (g := fun z : QTMTSymInst S × ℕ =>
    (z.1, (lamGens z.1).getD z.2 [])) ((fst _ _).prod hl)
  have hn : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => nG z.1) (encPair E encUnary)
      encUnary := nG_polyTime.comp (fst _ _)
  have hj : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => z.2) (encPair E encUnary)
      encUnary := snd _ _
  exact mapWithInput (f := fun (I : QTMTSymInst S) j =>
      prodP [genP (nG I) j, invP (overP memb pres I ((lamGens I).getD j []))])
    (range.comp' nG_polyTime) (by polytime)

include hmemb hpres in
theorem K0Ps_polyTime : ComputableInPolyTime (K0Ps memb pres (S := S)) E (encList SLP.enc) :=
  listAppend' (relPs_polyTime hpres) (corrPs_polyTime hmemb hpres)

theorem gsPMP_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => gsPMP z.1 z.2)
    (encPair E encUnary) SLP.enc := by
  unfold gsPMP
  have hn : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => nG z.1) (encPair E encUnary)
      encUnary := nG_polyTime.comp (fst _ _)
  have hj : ComputableInPolyTime (fun z : QTMTSymInst S × ℕ => z.2) (encPair E encUnary)
      encUnary := snd _ _
  polytime

include hmemb hpres in
theorem tags_polyTime : ComputableInPolyTime (tags memb pres (S := S)) E (encList (encTC S)) :=
  kerBW_polyTime.comp (g := fun I : QTMTSymInst S =>
      (((par I, I.a), gsPM I), relC pres I ++ corrC memb pres I))
    (((par_polyTime.prod s_a).prod gsPM_polyTime).prod
      (listAppend' (relC_polyTime hpres) (corrC_polyTime hmemb hpres)))

include hmemb hpres in
theorem basisP_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × Tag => basisP memb pres z.1 z.2)
    (encPair E encTag) SLP.enc := by
  unfold basisP
  have hI : ComputableInPolyTime (fun z : QTMTSymInst S × Tag => z.1) (encPair E encTag) E :=
    fst _ _
  have hu : ComputableInPolyTime (fun z : QTMTSymInst S × Tag => z.2.2) (encPair E encTag)
      (encList encUnary) := (snd _ _).snd'
  have hg : ComputableInPolyTime (fun w : (QTMTSymInst S × Tag) × ℕ => gsPMP w.1.1 w.2)
      (encPair (encPair E encTag) encUnary) SLP.enc :=
    gsPMP_polyTime.comp (g := fun w : (QTMTSymInst S × Tag) × ℕ => (w.1.1, w.2))
      ((hI.comp (fst _ _)).prod (snd _ _))
  have h1 : ComputableInPolyTime (fun z : QTMTSymInst S × Tag => z.2.2.map (gsPMP z.1))
      (encPair E encTag) (encList SLP.enc) :=
    mapWithInput (f := fun (z : QTMTSymInst S × Tag) j => gsPMP z.1 j) hu hg
  have h3 : ComputableInPolyTime (fun z : QTMTSymInst S × Tag =>
      z.2.2.reverse.map fun j => invP (gsPMP z.1 j)) (encPair E encTag) (encList SLP.enc) := by
    have hr : ComputableInPolyTime (fun z : QTMTSymInst S × Tag => z.2.2.reverse)
        (encPair E encTag) (encList encUnary) := by polytime
    exact mapWithInput (f := fun (z : QTMTSymInst S × Tag) j => invP (gsPMP z.1 j)) hr
      (invP_polyTime' hg)
  have h2 : ComputableInPolyTime (fun z : QTMTSymInst S × Tag =>
      (K0Ps memb pres z.1).getD z.2.1 oneP) (encPair E encTag) SLP.enc :=
    listGetDWithInput ((K0Ps_polyTime hmemb hpres).comp hI) (snd _ _).fst' _
  have h2' : ComputableInPolyTime (fun z : QTMTSymInst S × Tag =>
      [(K0Ps memb pres z.1).getD z.2.1 oneP]) (encPair E encTag) (encList SLP.enc) := by
    polytime
  exact prodP_polyTime' (listAppend' (listAppend' h1 h2') h3)

include hmemb hpres in
theorem combP_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × FVec => combP memb pres z.1 z.2)
    (encPair E QTMTInst.encFVec) SLP.enc := by
  unfold combP
  have hI : ComputableInPolyTime (fun z : QTMTSymInst S × FVec => z.1)
      (encPair E QTMTInst.encFVec) E := fst _ _
  have hT : ComputableInPolyTime (fun z : QTMTSymInst S × FVec => tags memb pres z.1)
      (encPair E QTMTInst.encFVec) (encList (encTC S)) := (tags_polyTime hmemb hpres).comp hI
  have hl : ComputableInPolyTime (fun z : QTMTSymInst S × FVec =>
      List.range (tags memb pres z.1).length) (encPair E QTMTInst.encFVec) (encList encUnary) :=
    range.comp' ((ComputableInPolyTime.length_list _).comp hT)
  have he : ComputableInPolyTime (fun w : (QTMTSymInst S × FVec) × ℕ =>
      expo (par w.1.1).2.1 w.1.2 w.2) (encPair (encPair E QTMTInst.encFVec) encUnary) encUnary :=
    expo_polyTime.comp (g := fun w : (QTMTSymInst S × FVec) × ℕ =>
      (((par w.1.1).2.1, w.1.2), w.2))
      ((((par_polyTime.comp (hI.comp (fst _ _))).snd'.fst').prod (fst _ _).snd').prod (snd _ _))
  have ht : ComputableInPolyTime (fun w : (QTMTSymInst S × FVec) × ℕ =>
      ((tags memb pres w.1.1).getD w.2 default).2) (encPair (encPair E QTMTInst.encFVec) encUnary)
      encTag := (listGetDWithInput (hT.comp (fst _ _)) (snd _ _) _).snd'
  have hb := (basisP_polyTime hmemb hpres).comp (g := fun w : (QTMTSymInst S × FVec) × ℕ =>
    (w.1.1, ((tags memb pres w.1.1).getD w.2 default).2)) ((hI.comp (fst _ _)).prod ht)
  have hr : ComputableInPolyTime (fun w : (QTMTSymInst S × FVec) × ℕ =>
      List.replicate (expo (par w.1.1).2.1 w.1.2 w.2)
        (basisP memb pres w.1.1 ((tags memb pres w.1.1).getD w.2 default).2))
      (encPair (encPair E QTMTInst.encFVec) encUnary) (encList SLP.enc) := replicate he hb
  exact prodP_polyTime' (flatMapWithInput (f := fun (z : QTMTSymInst S × FVec) i =>
    List.replicate (expo (par z.1).2.1 z.2 i)
      (basisP memb pres z.1 ((tags memb pres z.1).getD i default).2)) hl hr)

include hmemb in
theorem liftP_polyTime : ComputableInPolyTime (fun z : QTMTSymInst S × List ℕ => liftP memb z.1 z.2)
    (encPair E encPermL) SLP.enc := by
  unfold liftP
  have hS := slpOf_polyTime' hmemb ((jGrp_polyTime (S := S)).comp (fst E encPermL))
    (snd E encPermL)
  exact headP_polyTime' (sanitize_polyTime' (nG_polyTime.comp (fst _ _)) hS)

/-- The input of `fixP`. -/
noncomputable abbrev encFx (S : GrpEncScheme) : (QTMTSymInst S × List ℕ) × FVec × FVec ↪ List Bool :=
  encPair (encPair (QTMTSymInst.encI S) encPermL) (encPair QTMTInst.encFVec QTMTInst.encFVec)

theorem fixP_eq (I : QTMTSymInst S) (σ : List ℕ) (z w : FVec) :
    fixP memb pres I σ z w =
      (FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
        (vecNegP I.B.field.p (dimD I) (resid I (liftE memb I σ) z w))).elim (liftP memb I σ)
        (fun γ => prodP [combP memb pres I γ, liftP memb I σ]) := by
  unfold fixP
  cases FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
    (vecNegP I.B.field.p (dimD I) (resid I (liftE memb I σ) z w)) <;> rfl

include hmemb hpres in
theorem fixP_polyTime : ComputableInPolyTime
    (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec => fixP memb pres q.1.1 q.1.2 q.2.1 q.2.2)
    (encFx S) SLP.enc := by
  have hI : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec => q.1.1)
      (encFx S) E := (fst _ _).fst'
  have hσ : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec => q.1.2)
      (encFx S) encPermL := (fst _ _).snd'
  have hp : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      q.1.1.B.field.p) (encFx S) encUnary := s_p.comp hI
  have hD : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      dimD q.1.1) (encFx S) encUnary := s_D.comp hI
  have hN : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      corrN memb pres q.1.1) (encFx S) encUnary := (corrN_polyTime hmemb hpres).comp hI
  have hM : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      corrM memb pres q.1.1) (encFx S) QTMTInst.encFMat := (corrM_polyTime hmemb hpres).comp hI
  have hres : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      resid q.1.1 (liftE memb q.1.1 q.1.2) q.2.1 q.2.2) (encFx S) QTMTInst.encFVec :=
    resid_polyTime.comp (g := fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      ((q.1.1, liftE memb q.1.1 q.1.2), q.2.1, q.2.2))
      ((hI.prod ((liftE_polyTime hmemb).comp (g := fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
        (q.1.1, q.1.2)) (hI.prod hσ))).prod ((snd _ _).fst'.prod (snd _ _).snd'))
  have hneg : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      vecNegP q.1.1.B.field.p (dimD q.1.1) (resid q.1.1 (liftE memb q.1.1 q.1.2) q.2.1 q.2.2))
      (encFx S) QTMTInst.encFVec := by
    polytime
  have hsol := solveW_polyTime hp hD hN hM hneg
  have hl : ComputableInPolyTime (fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      liftP memb q.1.1 q.1.2) (encFx S) SLP.enc :=
    (liftP_polyTime hmemb).comp (g := fun q : (QTMTSymInst S × List ℕ) × FVec × FVec =>
      (q.1.1, q.1.2)) (hI.prod hσ)
  have hbody : ComputableInPolyTime (fun r : ((QTMTSymInst S × List ℕ) × FVec × FVec) × FVec =>
      prodP [combP memb pres r.1.1.1 r.2, liftP memb r.1.1.1 r.1.1.2])
      (encPair (encFx S) QTMTInst.encFVec) SLP.enc := by
    have hc := (combP_polyTime hmemb hpres).comp (g := fun r : ((QTMTSymInst S × List ℕ) ×
      FVec × FVec) × FVec => (r.1.1.1, r.2)) ((hI.comp (fst _ _)).prod (snd _ _))
    have hl' := hl.comp (fst (encFx S) QTMTInst.encFVec)
    polytime
  have := optionElimWithInput (body := fun (q : (QTMTSymInst S × List ℕ) × FVec × FVec) γ =>
    prodP [combP memb pres q.1.1 γ, liftP memb q.1.1 q.1.2]) hsol hl hbody
  convert this using 1
  funext q
  exact fixP_eq _ _ _ _

include hmemb hpres in
theorem kerGensP_polyTime : ComputableInPolyTime (kerGensP memb pres (S := S)) E
    (encList SLP.enc) := by
  unfold kerGensP
  have hker : ComputableInPolyTime (fun I : QTMTSymInst S =>
      FpLA.kernel I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)) E
      (encList QTMTInst.encFVec) :=
    FpLA.kernel_polyTime.comp (g := fun I : QTMTSymInst S =>
      (I.B.field.p, dimD I, corrN memb pres I, corrM memb pres I))
      (s_p.prod (s_D.prod ((corrN_polyTime hmemb hpres).prod (corrM_polyTime hmemb hpres))))
  exact mapWithInput (f := fun (I : QTMTSymInst S) γ => combP memb pres I γ) hker
    (combP_polyTime hmemb hpres)

end Steps

theorem symSLP_eq (memb : PermGrp × List ℕ → Option SLP)
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (A : QTMTInst → TransOut)
    (I : QTMTSymInst S) :
    symSLP memb pres A I = (A (Jinst memb pres I)).elim []
      (fun wg => fixP memb pres I wg.1 I.B.x I.B.y ::
        (wg.2.map (fun σ => fixP memb pres I σ I.B.x I.B.x) ++ kerGensP memb pres I)) := by
  unfold symSLP
  rcases A (Jinst memb pres I) with _ | ⟨w, gs⟩ <;> rfl

/-- **The programs are computed in polynomial time.** -/
theorem symSLP_polyTime {memb : PermGrp × List ℕ → Option SLP}
    {pres : QuotGrp → ElemsOut × List QuotGrp.Word} {A : QTMTInst → TransOut}
    (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hpres : ComputableInPolyTime pres QuotGrp.enc
      (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (symSLP memb pres A (S := S)) E (encList SLP.enc) := by
  have hJ := hA.comp (Jinst_polyTime hmemb hpres (S := S))
  have hI : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) => r.1)
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) E := fst _ _
  have hfx : ∀ {γ : Type} {enc : γ ↪ List Bool} {I : γ → QTMTSymInst S} {σ : γ → List ℕ}
      {z w : γ → FVec}, ComputableInPolyTime I enc E → ComputableInPolyTime σ enc encPermL →
      ComputableInPolyTime z enc QTMTInst.encFVec → ComputableInPolyTime w enc QTMTInst.encFVec →
      ComputableInPolyTime (fun c => fixP memb pres (I c) (σ c) (z c) (w c)) enc SLP.enc := by
    intro γ enc I σ z w hI' hσ hz hw
    exact (fixP_polyTime hmemb hpres).comp (g := fun c => ((I c, σ c), z c, w c))
      ((hI'.prod hσ).prod (hz.prod hw))
  have hw := hfx hI (snd _ _).fst' (s_x.comp hI) (s_y.comp hI)
  have hgs : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) =>
      r.2.2.map (fun σ => fixP memb pres r.1 σ r.1.B.x r.1.B.x))
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) (encList SLP.enc) :=
    mapWithInput (f := fun (r : QTMTSymInst S × (List ℕ × List (List ℕ))) σ =>
        fixP memb pres r.1 σ r.1.B.x r.1.B.x) (snd _ _).snd'
      (hfx (hI.comp (fst _ _)) (snd _ _) (s_x.comp (hI.comp (fst _ _)))
        (s_x.comp (hI.comp (fst _ _))))
  have hk := (kerGensP_polyTime hmemb hpres).comp hI
  have hbody : ComputableInPolyTime (fun r : QTMTSymInst S × (List ℕ × List (List ℕ)) =>
      fixP memb pres r.1 r.2.1 r.1.B.x r.1.B.y ::
        (r.2.2.map (fun σ => fixP memb pres r.1 σ r.1.B.x r.1.B.x) ++ kerGensP memb pres r.1))
      (encPair E (encPair (encList encUnary) (encList (encList encUnary)))) (encList SLP.enc) := by
    have hap := listAppend' hgs hk
    polytime
  have := optionElimWithInput (body := fun (I : QTMTSymInst S) (wg : List ℕ × List (List ℕ)) =>
    fixP memb pres I wg.1 I.B.x I.B.y ::
      (wg.2.map (fun σ => fixP memb pres I σ I.B.x I.B.x) ++ kerGensP memb pres I))
    hJ (const []) hbody
  convert this using 1
  funext I
  exact symSLP_eq _ _ _ _

end GroupIso.F3Enc
