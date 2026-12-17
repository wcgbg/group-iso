import GroupIso.W4DMisc.LocalSizeAlg

/-!
# The algorithm of `transport:local-size`: polynomial time

Certificates for `GroupIso/W4DMisc/LocalSizeAlg.lean`, from those of the cited operations
(`memb`, `pres`, `succ`), of linear algebra over `F_p` and of the evaluations of element data.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fields of an instance -/

/-- The encoding of the tuple form of an instance. -/
abbrev encAGT : AffGroupInst.Tuple ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
    (encPair (encList QTMTInst.encFMat) (encPair (encList AffGroupInst.encPairElt)
      (encPair (encList AffGroupInst.encPairElt) (encPair AffGroupInst.encPairElt
        (encPair (encList (encList encUnary)) (encPair QTMTInst.encFMat QTMTInst.encFVec)))))))))

theorem agT_polyTime : ComputableInPolyTime AffGroupInst.equivTuple AffGroupInst.enc encAGT :=
  of_eq fun _ => rfl

theorem ag_p_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.p) AffGroupInst.enc
    encUnary := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst => (AffGroupInst.equivTuple I).1)
    AffGroupInst.enc encUnary by polytime)

theorem ag_m_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.m) AffGroupInst.enc
    encUnary := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst => (AffGroupInst.equivTuple I).2.1)
    AffGroupInst.enc encUnary by polytime)

theorem ag_gGens_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.gGens)
    AffGroupInst.enc encPermLs := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst => (AffGroupInst.equivTuple I).2.2.1)
    AffGroupInst.enc encPermLs by polytime)

theorem ag_n_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.n) AffGroupInst.enc
    encUnary := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst => (AffGroupInst.equivTuple I).2.2.2.1)
    AffGroupInst.enc encUnary by polytime)

theorem ag_act_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.act) AffGroupInst.enc
    (encList encFMat) := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.1) AffGroupInst.enc (encList encFMat) by polytime)

theorem ag_sGens_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.sGens)
    AffGroupInst.enc (encList AffGroupInst.encPairElt) := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.2.2.1) AffGroupInst.enc
    (encList AffGroupInst.encPairElt) by polytime)

theorem ag_query_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.query)
    AffGroupInst.enc AffGroupInst.encPairElt := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.2.2.2.1) AffGroupInst.enc AffGroupInst.encPairElt by
    polytime)

theorem ag_jGens_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.jGens)
    AffGroupInst.enc encPermLs := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.2.2.2.2.1) AffGroupInst.enc encPermLs by polytime)

theorem ag_corrA_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.corrA)
    AffGroupInst.enc encFMat := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.2.2.2.2.2.1) AffGroupInst.enc encFMat by polytime)

theorem ag_corrB_polyTime : ComputableInPolyTime (fun I : AffGroupInst => I.corrB)
    AffGroupInst.enc encFVec := by
  have h := agT_polyTime
  exact (show ComputableInPolyTime (fun I : AffGroupInst =>
    (AffGroupInst.equivTuple I).2.2.2.2.2.2.2.2.2.2) AffGroupInst.enc encFVec by polytime)

theorem quotGrp_mk_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) => (⟨x.1, x.2, []⟩ : QuotGrp)) (encPair encUnary encPermLs)
    QuotGrp.enc := by
  have h : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => (x.1, x.2, ([] : List (List ℕ))))
      (encPair encUnary encPermLs) (encPair encUnary (encPair encPermLs encPermLs)) := by
    polytime
  exact h.comp (g := id) (of_eq fun _ => rfl) |>.comp (g := id) (of_eq fun _ => rfl) |> fun h' =>
    (of_eq (encIn := encPair encUnary (encPair encPermLs encPermLs)) (encOut := QuotGrp.enc)
      (f := fun t : ℕ × List (List ℕ) × List (List ℕ) => (⟨t.1, t.2.1, t.2.2⟩ : QuotGrp))
      fun _ => rfl).comp h'

/-! ### The steps -/

section Steps

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  {succ : PermGrp → List ℕ}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpres : ComputableInPolyTime pres QuotGrp.enc
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))
  (hsucc : ComputableInPolyTime succ PermGrp.enc (encList encUnary))

local notation "E" => AffGroupInst.enc

theorem lsPar_polyTime : ComputableInPolyTime lsPar E encAPar :=
  ag_p_polyTime.prod ag_n_polyTime

theorem gGrp_polyTime : ComputableInPolyTime gGrp E PermGrp.enc :=
  permGrp_mk_polyTime'.comp (g := fun I : AffGroupInst => (I.m, I.gGens))
    (ag_m_polyTime.prod ag_gGens_polyTime)

theorem sPerms_polyTime : ComputableInPolyTime sPerms E encPermLs := by
  unfold sPerms
  have h := ag_sGens_polyTime
  polytime

theorem sGrp_polyTime : ComputableInPolyTime sGrp E PermGrp.enc :=
  permGrp_mk_polyTime'.comp (g := fun I : AffGroupInst => (I.m, sPerms I))
    (ag_m_polyTime.prod sPerms_polyTime)

include hmemb in
theorem rhoMat_polyTime : ComputableInPolyTime (fun x : AffGroupInst × List ℕ => rhoMat memb x.1 x.2)
    (encPair E encPermL) encFMat := by
  have hS := slpOf_polyTime' hmemb (gGrp_polyTime.comp (fst _ _)) (snd _ _)
  have hpa : ComputableInPolyTime (fun x : AffGroupInst × List ℕ => ((x.1.p, x.1.n), x.1.act))
      (encPair E encPermL) (encPair (encPair encUnary encUnary) (encList encFMat)) :=
    ((ag_p_polyTime.comp (fst _ _)).prod (ag_n_polyTime.comp (fst _ _))).prod
      (ag_act_polyTime.comp (fst _ _))
  have hEv := matOps_evalL_polyTime.comp (g := fun x : AffGroupInst × List ℕ =>
      (((x.1.p, x.1.n), x.1.act), slpOf memb (gGrp x.1) x.2)) (hpa.prod hS)
  unfold rhoMat
  exact (ComputableInPolyTime.headD (encA := encFMat) (encL := encList encFMat) []).comp hEv

include hmemb in
theorem gData_polyTime : ComputableInPolyTime (gData memb) E (encList encAData) := by
  have hr := rhoMat_polyTime hmemb
  have hbody : ComputableInPolyTime (fun x : AffGroupInst × (FVec × List ℕ) => genData memb x.1 x.2)
      (encPair E AffGroupInst.encPairElt) encAData := by
    unfold genData
    have h1 : ComputableInPolyTime (fun x : AffGroupInst × (FVec × List ℕ) =>
        rhoMat memb x.1 x.2.2) (encPair E AffGroupInst.encPairElt) encFMat :=
      hr.comp (g := fun x : AffGroupInst × (FVec × List ℕ) => (x.1, x.2.2))
        ((fst _ _).prod (snd _ _).snd')
    have hp := ag_p_polyTime.comp (fst E AffGroupInst.encPairElt)
    have hn := ag_n_polyTime.comp (fst E AffGroupInst.encPairElt)
    exact (normVecP_polyTime' hp hn (snd _ _).fst').prod h1
  unfold gData
  exact mapWithInput (f := genData memb) ag_sGens_polyTime hbody

include hpres in
theorem presOut_polyTime : ComputableInPolyTime (presOut pres) E
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))) :=
  hpres.comp (g := fun I : AffGroupInst => (⟨I.m, sPerms I, []⟩ : QuotGrp))
    (quotGrp_mk_polyTime.comp (g := fun I : AffGroupInst => (I.m, sPerms I))
      (ag_m_polyTime.prod sPerms_polyTime))

include hmemb hpres in
theorem lifts_polyTime : ComputableInPolyTime (lifts memb pres) E (encList encAData) := by
  unfold lifts
  exact affEval_polyTime.comp (g := fun I : AffGroupInst =>
    ((lsPar I, gData memb I), (presOut pres I).1.2))
    ((lsPar_polyTime.prod (gData_polyTime hmemb)).prod (presOut_polyTime hpres).fst'.snd')

include hmemb hpres in
theorem relVecs_polyTime : ComputableInPolyTime (relVecs memb pres) E (encList encFVec) := by
  have hl := lifts_polyTime hmemb hpres
  have hbody : ComputableInPolyTime (fun x : AffGroupInst × List (ℕ × Bool) =>
      (affWord (lsPar x.1) (lifts memb pres x.1) x.2).1)
      (encPair E (encList (encPair encUnary encBool))) encFVec :=
    (affWord_polyTime.comp (g := fun x : AffGroupInst × List (ℕ × Bool) =>
      ((lsPar x.1, lifts memb pres x.1), x.2))
      (((lsPar_polyTime.comp (fst _ _)).prod (hl.comp (fst _ _))).prod (snd _ _))).fst'
  unfold relVecs
  exact mapWithInput (f := fun I w => (affWord (lsPar I) (lifts memb pres I) w).1)
    (presOut_polyTime hpres).snd' hbody

include hmemb hpres in
theorem corrVec_polyTime : ComputableInPolyTime
    (fun x : AffGroupInst × (FVec × List ℕ) => corrVec memb pres x.1 x.2)
    (encPair E AffGroupInst.encPairElt) encFVec := by
  have hl := (lifts_polyTime hmemb hpres).comp (fst E AffGroupInst.encPairElt)
  have hp := ag_p_polyTime.comp (fst E AffGroupInst.encPairElt)
  have hn := ag_n_polyTime.comp (fst E AffGroupInst.encPairElt)
  have hG : ComputableInPolyTime (fun x : AffGroupInst × (FVec × List ℕ) =>
      (⟨x.1.m, (presOut pres x.1).1.1⟩ : PermGrp)) (encPair E AffGroupInst.encPairElt)
      PermGrp.enc :=
    permGrp_mk_polyTime'.comp (g := fun x : AffGroupInst × (FVec × List ℕ) =>
      (x.1.m, (presOut pres x.1).1.1))
      ((ag_m_polyTime.comp (fst _ _)).prod ((presOut_polyTime hpres).fst'.fst'.comp (fst _ _)))
  have hS := slpOf_polyTime' hmemb hG (snd _ _).snd'
  have hEv := affEval_polyTime.comp (g := fun x : AffGroupInst × (FVec × List ℕ) =>
      ((lsPar x.1, lifts memb pres x.1), slpOf memb ⟨x.1.m, (presOut pres x.1).1.1⟩ x.2.2))
      (((lsPar_polyTime.comp (fst _ _)).prod hl).prod hS)
  have hone := affOne_polyTime.comp (lsPar_polyTime.comp (fst E AffGroupInst.encPairElt))
  have hh := (listHeadDWithInput hEv hone).fst'
  unfold corrVec
  exact vecAddP_polyTime' hp hn (snd _ _).fst' (vecNegP_polyTime' hp hn hh)

include hmemb hpres in
theorem corrVecs_polyTime : ComputableInPolyTime (corrVecs memb pres) E (encList encFVec) := by
  unfold corrVecs
  exact mapWithInput (f := corrVec memb pres) ag_sGens_polyTime (corrVec_polyTime hmemb hpres)

include hmemb in
theorem kerMats_polyTime : ComputableInPolyTime (kerMats memb) E (encList encFMat) := by
  have hg := gData_polyTime hmemb
  have hp := ag_p_polyTime
  have hn := ag_n_polyTime
  unfold kerMats
  polytime

include hmemb hpres in
theorem kerBasis_polyTime : ComputableInPolyTime (kerBasis memb pres) E (encList encFVec) := by
  unfold kerBasis
  exact spanClose_polyTime.comp (g := fun I : AffGroupInst =>
    ((I.p, I.n, kerMats memb I), relVecs memb pres I ++ corrVecs memb pres I))
    ((ag_p_polyTime.prod (ag_n_polyTime.prod (kerMats_polyTime hmemb))).prod
      (listAppend' (relVecs_polyTime hmemb hpres) (corrVecs_polyTime hmemb hpres)))

include hmemb in
theorem sElem_polyTime : ComputableInPolyTime (fun x : AffGroupInst × List ℕ => sElem memb x.1 x.2)
    (encPair E encPermL) encAData := by
  have hS := slpOf_polyTime' hmemb (sGrp_polyTime.comp (fst _ _)) (snd _ _)
  have hEv := affEval_polyTime.comp (g := fun x : AffGroupInst × List ℕ =>
      ((lsPar x.1, gData memb x.1), slpOf memb (sGrp x.1) x.2))
      (((lsPar_polyTime.comp (fst _ _)).prod ((gData_polyTime hmemb).comp (fst _ _))).prod hS)
  unfold sElem
  exact listHeadDWithInput hEv (affOne_polyTime.comp (lsPar_polyTime.comp (fst _ _)))

include hmemb hpres in
theorem membAns_polyTime : ComputableInPolyTime (membAns memb pres) E encBool := by
  have hq := ag_query_polyTime
  have hm : ComputableInPolyTime (fun I : AffGroupInst => memb (sGrp I, I.query.2)) E
      (encOption SLP.enc) :=
    hmemb.comp (g := fun I : AffGroupInst => (sGrp I, I.query.2)) (sGrp_polyTime.prod hq.snd')
  have he : ComputableInPolyTime (fun I : AffGroupInst => sElem memb I I.query.2) E encAData :=
    (sElem_polyTime hmemb).comp (g := fun I : AffGroupInst => (I, I.query.2))
      (id'.prod hq.snd')
  have hk := kerBasis_polyTime hmemb hpres
  have hp := ag_p_polyTime
  have hn := ag_n_polyTime
  unfold membAns
  exact bool_and' (optionIsSome hm) (memSpanW_polyTime hp hn hk
    (vecAddP_polyTime' hp hn hq.fst' (vecNegP_polyTime' hp hn he.fst')))

include hmemb hpres hsucc in
theorem compressed_polyTime : ComputableInPolyTime (compressed memb pres succ) E
    (encList AffGroupInst.encPairElt) := by
  have hs : ComputableInPolyTime (fun I : AffGroupInst => succ (sGrp I)) E (encList encUnary) :=
    hsucc.comp sGrp_polyTime
  have hk := kerBasis_polyTime hmemb hpres
  have hg := ag_sGens_polyTime
  have hm := ag_m_polyTime
  have h1 : ComputableInPolyTime (fun x : AffGroupInst × ℕ => x.1.sGens.getD x.2 ([], []))
      (encPair E encUnary) AffGroupInst.encPairElt :=
    listGetDWithInput (hg.comp (fst _ _)) (snd _ _) _
  have h2 : ComputableInPolyTime (fun x : AffGroupInst × FVec => (x.2, List.range x.1.m))
      (encPair E encFVec) AffGroupInst.encPairElt := by
    have := hm.comp (fst E encFVec)
    polytime
  unfold compressed idPair
  exact listAppend' (mapWithInput (f := fun I i => I.sGens.getD i ([], [])) hs h1)
    (mapWithInput (f := fun I b => (b, List.range I.m)) hk h2)

include hmemb hpres in
theorem jOut_polyTime : ComputableInPolyTime (jOut memb pres) E
    (encList AffGroupInst.encPairElt) := by
  have he := sElem_polyTime hmemb
  have hbody : ComputableInPolyTime (fun x : AffGroupInst × List ℕ => ((sElem memb x.1 x.2).1, x.2))
      (encPair E encPermL) AffGroupInst.encPairElt := he.fst'.prod (snd _ _)
  have h1 := mapWithInput (f := fun I l => ((sElem memb I l).1, l)) ag_jGens_polyTime hbody
  have hk := kerBasis_polyTime hmemb hpres
  have hm := ag_m_polyTime
  unfold jOut idPair
  polytime

include hmemb hpres in
theorem corrMat_polyTime : ComputableInPolyTime (corrMat memb pres) E encFMat := by
  have hk := kerBasis_polyTime hmemb hpres
  have hA := ag_corrA_polyTime
  have hp := ag_p_polyTime
  have hn := ag_n_polyTime
  unfold corrMat
  polytime

theorem combo_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × FVec => combo x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encFVec := by
  unfold combo
  polytime

include hmemb hpres in
theorem corrSol_polyTime : ComputableInPolyTime (corrSol memb pres) E (encOption encFVec) := by
  have hk := kerBasis_polyTime hmemb hpres
  have hM := corrMat_polyTime hmemb hpres
  have hA := ag_corrA_polyTime
  have hB := ag_corrB_polyTime
  have hp := ag_p_polyTime
  have hn := ag_n_polyTime
  have hc := combo_polyTime
  have hs := solveW_polyTime hp (ComputableInPolyTime.length_list _ |>.comp hA) (ComputableInPolyTime.length_list _ |>.comp hk) hM hB
  have hbody : ComputableInPolyTime (fun x : AffGroupInst × FVec =>
      combo x.1.p x.1.n (kerBasis memb pres x.1) x.2) (encPair E encFVec) encFVec :=
    hc.comp (g := fun x : AffGroupInst × FVec => ((x.1.p, x.1.n, kerBasis memb pres x.1), x.2))
      (((hp.comp (fst _ _)).prod ((hn.comp (fst _ _)).prod (hk.comp (fst _ _)))).prod (snd _ _))
  unfold corrSol
  exact optionMapWithInput (f := fun I c => combo I.p I.n (kerBasis memb pres I) c) hs hbody

include hmemb hpres hsucc in
/-- **The algorithm is polynomial-time.** -/
theorem lsAlg_polyTime : ComputableInPolyTime (lsAlg memb pres succ) E AffGroupInst.encOut := by
  unfold lsAlg
  exact ag_sGens_polyTime.prod ((kerBasis_polyTime hmemb hpres).prod
    ((membAns_polyTime hmemb hpres).prod ((compressed_polyTime hmemb hpres hsucc).prod
      ((jOut_polyTime hmemb hpres).prod (corrSol_polyTime hmemb hpres)))))

end Steps

end GroupIso.W4DMisc
