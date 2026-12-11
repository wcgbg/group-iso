import GroupIso.W4DMisc.InterAlg

/-!
# The reduction of `transport:intersection` to `thm:deg2`: polynomial time

Certificates for `GroupIso/W4DMisc/InterAlg.lean`: the instance `qInst` and the reading back
`outConv` are polynomial-time (the number of vectors of `W ⊕ W` is at most the unary budget).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM ComputableInPolyTime

local notation "E" => IntersectInst.enc

/-- The encoding of the tuple form of an instance. -/
abbrev encIT : IntersectInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary
    (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
      (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat encUnary)))))

theorem iT_polyTime : ComputableInPolyTime IntersectInst.equivTuple E encIT := of_eq fun _ => rfl

theorem i_p : ComputableInPolyTime (fun I : IntersectInst => I.field.p) E encUnary := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst => (IntersectInst.equivTuple I).1.1) E
    encUnary by polytime)

theorem i_poly : ComputableInPolyTime (fun I : IntersectInst => I.field.poly) E
    (encList encUnary) := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst => (IntersectInst.equivTuple I).1.2) E
    (encList encUnary) by polytime)

theorem i_n : ComputableInPolyTime (fun I : IntersectInst => I.n) E encUnary := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst => (IntersectInst.equivTuple I).2.1) E
    encUnary by polytime)

theorem i_gens1 : ComputableInPolyTime (fun I : IntersectInst => I.gens1) E
    (encList QTMTInst.encFMat) := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst => (IntersectInst.equivTuple I).2.2.1) E
    (encList QTMTInst.encFMat) by polytime)

theorem i_gens2 : ComputableInPolyTime (fun I : IntersectInst => I.gens2) E
    (encList QTMTInst.encFMat) := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst =>
    (IntersectInst.equivTuple I).2.2.2.1) E (encList QTMTInst.encFMat) by polytime)

theorem i_u : ComputableInPolyTime (fun I : IntersectInst => I.u) E QTMTInst.encFMat := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst =>
    (IntersectInst.equivTuple I).2.2.2.2.1) E QTMTInst.encFMat by polytime)

theorem i_v : ComputableInPolyTime (fun I : IntersectInst => I.v) E QTMTInst.encFMat := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst =>
    (IntersectInst.equivTuple I).2.2.2.2.2.1) E QTMTInst.encFMat by polytime)

theorem i_budget : ComputableInPolyTime (fun I : IntersectInst => I.budget) E encUnary := by
  have h := iT_polyTime
  exact (show ComputableInPolyTime (fun I : IntersectInst =>
    (IntersectInst.equivTuple I).2.2.2.2.2.2) E encUnary by polytime)

theorem i_a : ComputableInPolyTime (fun I : IntersectInst => iA I) E encUnary := by
  have h1 := i_n
  have h2 := i_poly
  unfold iA FieldPres.deg
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool} {J : γ → IntersectInst}
  (hJ : ComputableInPolyTime J enc E)
include hJ

theorem eMat_polyTime {A : γ → FMat} (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => eMat (J x) (A x)) enc QTMTInst.encFMat :=
  FqLA.expandMat_polyTime (i_p.comp hJ) (i_poly.comp hJ) (i_n.comp hJ) (i_n.comp hJ) hA

end Compositional

theorem bdL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat × FMat => bdL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair QTMTInst.encFMat QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold bdL
  polytime

theorem gensJ_polyTime : ComputableInPolyTime gensJ E (encList (encList encUnary)) := by
  have hpar : ∀ {γ : Type} {enc : γ ↪ List Bool} {J : γ → IntersectInst},
      ComputableInPolyTime J enc E → ComputableInPolyTime (fun x =>
        ((J x).field.p, iA (J x) + iA (J x), (J x).budget, 0)) enc
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) := fun hJ =>
    (i_p.comp hJ).prod ((unary_add' (i_a.comp hJ) (i_a.comp hJ)).prod
      ((i_budget.comp hJ).prod (const _)))
  have hid : ∀ {γ : Type} {enc : γ ↪ List Bool} {J : γ → IntersectInst},
      ComputableInPolyTime J enc E → ComputableInPolyTime (fun x =>
        idMatP (J x).field.p (iA (J x))) enc QTMTInst.encFMat := fun hJ =>
    idMatP_polyTime' (i_p.comp hJ) (i_a.comp hJ)
  have h1 : ComputableInPolyTime (fun z : IntersectInst × FMat =>
      pairPermK z.1.field.p (iA z.1 + iA z.1) z.1.budget 0
        (bdL (iA z.1) (eMat z.1 z.2) (idMatP z.1.field.p (iA z.1)), []))
      (encPair E QTMTInst.encFMat) (encList encUnary) :=
    pairPermK_polyTime.comp (g := fun z : IntersectInst × FMat =>
      ((z.1.field.p, iA z.1 + iA z.1, z.1.budget, 0),
        (bdL (iA z.1) (eMat z.1 z.2) (idMatP z.1.field.p (iA z.1)), [])))
      ((hpar (fst _ _)).prod ((bdL_polyTime.comp (g := fun z : IntersectInst × FMat =>
        (iA z.1, eMat z.1 z.2, idMatP z.1.field.p (iA z.1)))
        ((i_a.comp (fst _ _)).prod ((eMat_polyTime (fst _ _) (snd _ _)).prod
          (hid (fst _ _))))).prod (const _)))
  have h2 : ComputableInPolyTime (fun z : IntersectInst × FMat =>
      pairPermK z.1.field.p (iA z.1 + iA z.1) z.1.budget 0
        (bdL (iA z.1) (idMatP z.1.field.p (iA z.1)) (eMat z.1 z.2), []))
      (encPair E QTMTInst.encFMat) (encList encUnary) :=
    pairPermK_polyTime.comp (g := fun z : IntersectInst × FMat =>
      ((z.1.field.p, iA z.1 + iA z.1, z.1.budget, 0),
        (bdL (iA z.1) (idMatP z.1.field.p (iA z.1)) (eMat z.1 z.2), [])))
      ((hpar (fst _ _)).prod ((bdL_polyTime.comp (g := fun z : IntersectInst × FMat =>
        (iA z.1, idMatP z.1.field.p (iA z.1), eMat z.1 z.2))
        ((i_a.comp (fst _ _)).prod ((hid (fst _ _)).prod
          (eMat_polyTime (fst _ _) (snd _ _))))).prod (const _)))
  unfold gensJ
  exact listAppend' (mapWithInput (f := fun I s => pairPermK I.field.p (iA I + iA I) I.budget 0
      (bdL (iA I) (eMat I s) (idMatP I.field.p (iA I)), [])) i_gens1 h1)
    (mapWithInput (f := fun I t => pairPermK I.field.p (iA I + iA I) I.budget 0
      (bdL (iA I) (idMatP I.field.p (iA I)) (eMat I t), [])) i_gens2 h2)

theorem repsJ_polyTime : ComputableInPolyTime repsJ E (encList (encList QTMTInst.encFMat)) := by
  have hid := idMatP_polyTime' (i_p.comp (fst E QTMTInst.encFMat)) (i_a.comp (fst _ _))
  have he := eMat_polyTime (fst E QTMTInst.encFMat) (snd _ _)
  unfold repsJ
  exact listAppend' (mapWithInput (f := fun I s => [eMat I s, idMatP I.field.p (iA I)]) i_gens1
      (cons' he (cons' hid (const []))))
    (mapWithInput (f := fun I t => [idMatP I.field.p (iA I), eMat I t]) i_gens2
      (cons' hid (cons' he (const []))))

theorem vecL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => vecL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFVec := by
  unfold vecL
  polytime

/-- The encoding of the tuple form of quotient tensor module transporter instances. -/
abbrev encQTI : QTMTInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList QTMTInst.encFVec)
              (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec encUnary))))))))))

/-- The tuple form of the instance. -/
def qTup (I : IntersectInst) : QTMTInst.Tuple :=
  ((I.field.p, [0, 1]), (allVecs I.field.p (iA I + iA I) I.budget).length + 0, gensJ I,
    [iA I, iA I], repsJ I, [[(0, false, 0), (1, true, 0)]], [],
    (List.range (iA I * iA I)).map (unitV (iA I * iA I)), [],
    vecL I.field.p (iA I) (idMatP I.field.p (iA I)),
    vecL I.field.p (iA I) (matMulP I.field.p (iA I) (matInvP I.field.p (iA I) (eMat I I.u))
      (eMat I I.v)), I.budget)

theorem qInst_eq (I : IntersectInst) : qInst I = QTMTInst.equivTuple.symm (qTup I) := rfl

theorem qInst_polyTime : ComputableInPolyTime qInst E QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm encQTI QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hp := i_p
  have ha := i_a
  have hb := i_budget
  have hall : ComputableInPolyTime (fun I : IntersectInst =>
      (allVecs I.field.p (iA I + iA I) I.budget).length + 0) E encUnary := by
    have := allVecs_polyTime' hp (unary_add' ha ha) hb
    polytime
  have hN : ComputableInPolyTime (fun I : IntersectInst =>
      (List.range (iA I * iA I)).map (unitV (iA I * iA I))) E (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun I k => unitV (iA I * iA I) k) (range.comp' (unary_mul' ha ha))
      (unitV_polyTime' (unary_mul' (ha.comp (fst _ _)) (ha.comp (fst _ _))) (snd _ _))
  have hx : ComputableInPolyTime (fun I : IntersectInst =>
      vecL I.field.p (iA I) (idMatP I.field.p (iA I))) E QTMTInst.encFVec :=
    vecL_polyTime.comp (g := fun I : IntersectInst =>
      (I.field.p, iA I, idMatP I.field.p (iA I))) (hp.prod (ha.prod (idMatP_polyTime' hp ha)))
  have hy : ComputableInPolyTime (fun I : IntersectInst =>
      vecL I.field.p (iA I) (matMulP I.field.p (iA I) (matInvP I.field.p (iA I) (eMat I I.u))
        (eMat I I.v))) E QTMTInst.encFVec := by
    have heu : ComputableInPolyTime (fun I : IntersectInst => eMat I I.u) E QTMTInst.encFMat :=
      FqLA.expandMat_polyTime i_p i_poly i_n i_n i_u
    have hev : ComputableInPolyTime (fun I : IntersectInst => eMat I I.v) E QTMTInst.encFMat :=
      FqLA.expandMat_polyTime i_p i_poly i_n i_n i_v
    have hinv := matInvP_polyTime' hp ha heu
    have hmul := matMulP_polyTime' hp ha hinv hev
    exact vecL_polyTime.comp (g := fun I : IntersectInst =>
      (I.field.p, iA I, matMulP I.field.p (iA I) (matInvP I.field.p (iA I) (eMat I I.u))
        (eMat I I.v))) (hp.prod (ha.prod hmul))
  have hT : ComputableInPolyTime qTup E encQTI := by
    unfold qTup
    have hd : ComputableInPolyTime (fun I : IntersectInst => [iA I, iA I]) E
        (encList encUnary) := cons' ha (cons' ha (const []))
    exact (hp.prod (const _)).prod (hall.prod (gensJ_polyTime.prod (hd.prod
      (repsJ_polyTime.prod ((const _).prod ((const _).prod (hN.prod
        ((const _).prod (hx.prod (hy.prod hb))))))))))
  rw [show qInst = fun I => QTMTInst.equivTuple.symm (qTup I) from funext qInst_eq]
  exact ho.comp hT

theorem colsP_polyTime : ComputableInPolyTime (fun z : IntersectInst × List ℕ => colsP z.1 z.2)
    (encPair E (encList encUnary)) (encList QTMTInst.encFVec) := by
  have h1 := fst E (encList encUnary)
  have hall : ComputableInPolyTime (fun z : IntersectInst × List ℕ =>
      allVecs z.1.field.p (iA z.1 + iA z.1) z.1.budget) (encPair E (encList encUnary))
      (encList QTMTInst.encFVec) :=
    allVecs_polyTime' (i_p.comp h1) (unary_add' (i_a.comp h1) (i_a.comp h1)) (i_budget.comp h1)
  have g1 := fst (encPair E (encList encUnary)) encUnary
  have hj := snd (encPair E (encList encUnary)) encUnary
  have hall' := hall.comp g1
  have hidx : ComputableInPolyTime (fun q : (IntersectInst × List ℕ) × ℕ =>
      @List.idxOf _ instBEqOfDecidableEq (unitV (iA q.1.1 + iA q.1.1) q.2)
        (allVecs q.1.1.field.p (iA q.1.1 + iA q.1.1) q.1.1.budget))
      (encPair (encPair E (encList encUnary)) encUnary) encUnary :=
    (ComputableInPolyTime.idxOf QTMTInst.encFVec).comp (hall'.prod
      (unitV_polyTime' (unary_add' (i_a.comp (h1.comp g1)) (i_a.comp (h1.comp g1))) hj))
  have hperm := (snd E (encList encUnary)).comp g1
  have hbody : ComputableInPolyTime (fun q : (IntersectInst × List ℕ) × ℕ =>
      (allVecs q.1.1.field.p (iA q.1.1 + iA q.1.1) q.1.1.budget).getD
        (q.1.2.getD (@List.idxOf _ instBEqOfDecidableEq (unitV (iA q.1.1 + iA q.1.1) q.2)
          (allVecs q.1.1.field.p (iA q.1.1 + iA q.1.1) q.1.1.budget)) 0) [])
      (encPair (encPair E (encList encUnary)) encUnary) QTMTInst.encFVec :=
    listGetDWithInput hall' (listGetDWithInput hperm hidx 0) []
  unfold colsP
  exact mapWithInput (f := fun (z : IntersectInst × List ℕ) j =>
    (allVecs z.1.field.p (iA z.1 + iA z.1) z.1.budget).getD
      (z.2.getD (@List.idxOf _ instBEqOfDecidableEq (unitV (iA z.1 + iA z.1) j)
        (allVecs z.1.field.p (iA z.1 + iA z.1) z.1.budget)) 0) [])
    (range.comp' (i_a.comp h1)) hbody

theorem readQ_polyTime : ComputableInPolyTime
    (fun z : IntersectInst × List FVec => readQ z.1 z.2)
    (encPair E (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  let E2 := encPair E (encList QTMTInst.encFVec)
  have h1 := fst E (encList QTMTInst.encFVec)
  have g1 := fst E2 encUnary
  have g2 := fst (encPair E2 encUnary) encUnary
  have hj := snd (encPair E2 encUnary) encUnary
  have hi := (snd E2 encUnary).comp g2
  have hz := g1.comp g2
  have hI := h1.comp hz
  have hcs := (snd E (encList QTMTInst.encFVec)).comp hz
  have hdeg : ComputableInPolyTime (fun q : ((IntersectInst × List FVec) × ℕ) × ℕ =>
      q.1.1.1.field.deg) (encPair (encPair E2 encUnary) encUnary) encUnary := by
    have := i_poly.comp hI
    unfold FieldPres.deg
    polytime
  have hcol : ComputableInPolyTime (fun q : ((IntersectInst × List FVec) × ℕ) × ℕ =>
      q.1.1.2.getD (q.2 * q.1.1.1.field.deg) []) (encPair (encPair E2 encUnary) encUnary)
      QTMTInst.encFVec := listGetDWithInput hcs (unary_mul' hj hdeg) []
  have hinner : ComputableInPolyTime (fun q : ((IntersectInst × List FVec) × ℕ) × ℕ =>
      (FqLA.collapse q.1.1.1.field q.1.1.1.n (q.1.1.2.getD (q.2 * q.1.1.1.field.deg) [])).getD
        q.1.2 []) (encPair (encPair E2 encUnary) encUnary) (encList encUnary) :=
    listGetDWithInput (FqLA.collapse_polyTime (i_p.comp hI) (i_poly.comp hI) (i_n.comp hI) hcol)
      hi []
  unfold readQ
  exact mapWithInput (f := fun (z : IntersectInst × List FVec) i =>
      (List.range z.1.n).map fun j =>
        (FqLA.collapse z.1.field z.1.n (z.2.getD (j * z.1.field.deg) [])).getD i [])
    (range.comp' (i_n.comp h1))
    (mapWithInput (f := fun (q : (IntersectInst × List FVec) × ℕ) j =>
        (FqLA.collapse q.1.1.field q.1.1.n (q.1.2.getD (j * q.1.1.field.deg) [])).getD q.2 [])
      (range.comp' (i_n.comp (h1.comp g1))) hinner)

theorem wCols_polyTime : ComputableInPolyTime (fun z : IntersectInst × List ℕ => wCols z.1 z.2)
    (encPair E (encList encUnary)) (encList QTMTInst.encFVec) := by
  have h1 := fst E (encList encUnary)
  have g1 := fst (encPair E (encList encUnary)) QTMTInst.encFVec
  have hI := h1.comp g1
  have heu : ComputableInPolyTime (fun q : (IntersectInst × List ℕ) × FVec => eMat q.1.1 q.1.1.u)
      (encPair (encPair E (encList encUnary)) QTMTInst.encFVec) QTMTInst.encFMat :=
    FqLA.expandMat_polyTime (i_p.comp hI) (i_poly.comp hI) (i_n.comp hI) (i_n.comp hI)
      (i_u.comp hI)
  unfold wCols
  exact mapWithInput (f := fun (z : IntersectInst × List ℕ) c =>
      matVecP z.1.field.p (iA z.1) (eMat z.1 z.1.u) c) colsP_polyTime
    (matVecP_polyTime' (i_p.comp hI) (i_a.comp hI) heu (snd _ _))

/-- The encoding of a transporter answer's content. -/
abbrev encWG : List ℕ × List (List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList (encList encUnary))

theorem outConv_polyTime : ComputableInPolyTime (fun z : IntersectInst × TransOut => outConv z.1 z.2)
    (encPair E QTMTInst.encOut) IntersectInst.encOut := by
  have h1 := fst E QTMTInst.encOut
  have g1 := fst (encPair E QTMTInst.encOut) encWG
  have hI : ComputableInPolyTime (fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.1.1) (encPair (encPair E QTMTInst.encOut) encWG) E := h1.comp g1
  have hw : ComputableInPolyTime (fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.1) (encPair (encPair E QTMTInst.encOut) encWG) (encList encUnary) :=
    (fst (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hgs : ComputableInPolyTime (fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2) (encPair (encPair E QTMTInst.encOut) encWG) (encList (encList encUnary)) :=
    (snd (encList encUnary) (encList (encList encUnary))).comp (snd _ _)
  have hW : ComputableInPolyTime (fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      readQ q.1.1 (wCols q.1.1 q.2.1)) (encPair (encPair E QTMTInst.encOut) encWG)
      QTMTInst.encFMat :=
    readQ_polyTime.comp (g := fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (q.1.1, wCols q.1.1 q.2.1)) (hI.prod (wCols_polyTime.comp (g := fun q :
        (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) => (q.1.1, q.2.1)) (hI.prod hw)))
  have hI2 : ComputableInPolyTime (fun q : ((IntersectInst × TransOut) ×
      (List ℕ × List (List ℕ))) × List ℕ => q.1.1.1)
      (encPair (encPair (encPair E QTMTInst.encOut) encWG) (encList encUnary)) E :=
    hI.comp (fst _ _)
  have hG : ComputableInPolyTime (fun q : ((IntersectInst × TransOut) × (List ℕ × List (List ℕ))) ×
      List ℕ => readQ q.1.1.1 (colsP q.1.1.1 q.2))
      (encPair (encPair (encPair E QTMTInst.encOut) encWG) (encList encUnary)) QTMTInst.encFMat :=
    readQ_polyTime.comp (g := fun q : ((IntersectInst × TransOut) × (List ℕ × List (List ℕ))) ×
      List ℕ => (q.1.1.1, colsP q.1.1.1 q.2)) (hI2.prod (colsP_polyTime.comp (g := fun q :
        ((IntersectInst × TransOut) × (List ℕ × List (List ℕ))) × List ℕ => (q.1.1.1, q.2))
        (hI2.prod (snd _ _))))
  have hGs := mapWithInput (f := fun (q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ))) g =>
    readQ q.1.1 (colsP q.1.1 g)) hgs hG
  have hbody : ComputableInPolyTime (fun q : (IntersectInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (readQ q.1.1 (wCols q.1.1 q.2.1), q.2.2.map fun g => readQ q.1.1 (colsP q.1.1 g)))
      (encPair (encPair E QTMTInst.encOut) encWG)
      (encPair QTMTInst.encFMat (encList QTMTInst.encFMat)) := hW.prod hGs
  have h := optionMapWithInput (encB := encWG) (f := fun (z : IntersectInst × TransOut) wg =>
      (readQ z.1 (wCols z.1 wg.1), wg.2.map fun g => readQ z.1 (colsP z.1 g)))
    (snd E QTMTInst.encOut) hbody
  exact h

end GroupIso.W4DMisc
