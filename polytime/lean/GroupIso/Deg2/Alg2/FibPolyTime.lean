import GroupIso.Deg2.Alg2.FibCall
import GroupIso.Deg2.Alg.PolyTime

/-!
# The fibre call: polynomial time

The fibre instance `fibInst` (`Deg2/Alg2/FibCall.lean`) is computed in polynomial time from the
instance, the listed subspace, the witness and the listed generators, for a polynomial-time
membership algorithm: the element data are evaluated along the membership programs
(`qEvalS_polyTime`), and the instance is assembled in tuple form (`fibT`).
-/

namespace GroupIso.Deg2.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Deg2.Alg GroupIso.Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.CohomAlg2

theorem qtmtOfTuple_polyTime :
    ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

/-! ### Parameters and generator data -/

/-- The parameters `parQ` on tuples. -/
def parQT (t : QTMTInst.Tuple) : QPar :=
  (t.1.1, t.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1.length)

/-- The generator data `qGenData` on tuples. -/
def qGenDataT (t : QTMTInst.Tuple) : List QData :=
  (List.range t.2.2.1.length).map (qdGen (parQT t) t.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1)

theorem parQT_eq (I : QTMTInst) : parQT (QTMTInst.equivTuple I) = parQ I := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [parQT, parQ, shapeT, toT, QTMTInst.equivTuple]

theorem qGenDataT_eq (I : QTMTInst) : qGenDataT (QTMTInst.equivTuple I) = qGenData I := by
  rw [qGenDataT, parQT_eq]; rfl

theorem qGenMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × ℕ × ℕ => qGenMat x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair encUnary encUnary)))) encFMat := by
  have hm : ComputableInPolyTime
      (fun x : ℕ × List ℕ × List (List FMat) × ℕ × ℕ => (x.2.2.1.getD x.2.2.2.1 []).getD x.2.2.2.2 [])
      (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
        (encPair encUnary encUnary)))) encFMat :=
    listGetDWithInput (listGetDWithInput (by polytime) (by polytime) []) (by polytime) []
  have hd : ComputableInPolyTime (fun x : ℕ × List ℕ × List (List FMat) × ℕ × ℕ =>
      x.2.1.getD x.2.2.2.2 0)
      (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
        (encPair encUnary encUnary)))) encUnary := listGetDWithInput (by polytime) (by polytime) 0
  unfold qGenMat
  exact normMatP_polyTime' (by polytime) hd hm

@[fun_prop]
theorem qGenMat_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p : γ → ℕ} {dims : γ → List ℕ}
    {reps : γ → List (List FMat)} {s k : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hr : ComputableInPolyTime reps enc (encList (encList encFMat)))
    (hs : ComputableInPolyTime s enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => qGenMat (p a) (dims a) (reps a) (s a) (k a)) enc encFMat :=
  qGenMat_polyTime.comp (g := fun a => (p a, dims a, reps a, s a, k a))
    (hp.prod (hd.prod (hr.prod (hs.prod hk))))

theorem qdGen_polyTime : ComputableInPolyTime
    (fun x : QPar × List (List FMat) × List FVec × ℕ => qdGen x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encQPar (encPair (encList (encList encFMat)) (encPair (encList encFVec) encUnary)))
    encQData := by
  have hc : ComputableInPolyTime
      (fun x : QPar × List (List FMat) × List FVec × ℕ => x.2.2.1.getD x.2.2.2 [])
      (encPair encQPar (encPair (encList (encList encFMat)) (encPair (encList encFVec) encUnary)))
      encFVec := listGetDWithInput (by polytime) (by polytime) []
  unfold qdGen
  polytime

@[fun_prop]
theorem qdGen_polyTime' {γ : Type} {enc : γ ↪ List Bool} {par : γ → QPar}
    {reps : γ → List (List FMat)} {c : γ → List FVec} {s : γ → ℕ}
    (hpar : ComputableInPolyTime par enc encQPar)
    (hreps : ComputableInPolyTime reps enc (encList (encList encFMat)))
    (hc : ComputableInPolyTime c enc (encList encFVec)) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => qdGen (par a) (reps a) (c a) (s a)) enc encQData :=
  qdGen_polyTime.comp (g := fun a => (par a, reps a, c a, s a)) (hpar.prod (hreps.prod (hc.prod hs)))

theorem parQT_polyTime : ComputableInPolyTime parQT encQT encQPar := by
  unfold parQT; polytime

@[fun_prop]
theorem parQT_polyTime' {γ : Type} {enc : γ ↪ List Bool} {t : γ → QTMTInst.Tuple}
    (ht : ComputableInPolyTime t enc encQT) :
    ComputableInPolyTime (fun a => parQT (t a)) enc encQPar :=
  parQT_polyTime.comp ht

theorem qGenDataT_polyTime : ComputableInPolyTime qGenDataT encQT (encList encQData) := by
  unfold qGenDataT
  polytime

theorem parQ_polyTime : ComputableInPolyTime parQ QTMTInst.enc encQPar := by
  have h := parQT_polyTime.comp tuple_polyTime
  convert h using 1
  funext I
  exact (parQT_eq I).symm

theorem qGenData_polyTime : ComputableInPolyTime qGenData QTMTInst.enc (encList encQData) := by
  have h := qGenDataT_polyTime.comp tuple_polyTime
  convert h using 1
  funext I
  exact (qGenDataT_eq I).symm

theorem permGrpOf_polyTime :
    ComputableInPolyTime (fun I : QTMTInst => (⟨I.m, I.gens⟩ : PermGrp)) QTMTInst.enc PermGrp.enc := by
  have h1 : ComputableInPolyTime (fun t : QTMTInst.Tuple => (t.2.1, t.2.2.1)) encQT
      (encPair encUnary encPermLs) := by polytime
  have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact h2.comp (h1.comp tuple_polyTime)

/-! ### Element data -/

theorem headD_eq_getOr' {β' : Type} [Inhabited β'] (l : List β') (d : β') :
    l.headD d = getOr l 0 d := by
  rw [getOr_eq]; cases l <;> rfl

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

/-- The data of a listed element, in polynomial time. -/
theorem elemData_polyTime : ComputableInPolyTime (fun x : QTMTInst × List ℕ => elemData memb x.1 x.2)
    (encPair QTMTInst.enc encPermL) encQData := by
  let E := encPair QTMTInst.enc encPermL
  have hI : ComputableInPolyTime (fun q : QTMTInst × List ℕ => q.1) E QTMTInst.enc := fst _ _
  have hP : ComputableInPolyTime (fun q : QTMTInst × List ℕ =>
      (memb (⟨q.1.m, q.1.gens⟩, q.2)).getD ⟨[], []⟩) E SLP.enc :=
    optionGetDWithInput (hmembPT.comp (g := fun q : QTMTInst × List ℕ =>
      ((⟨q.1.m, q.1.gens⟩ : PermGrp), q.2)) ((permGrpOf_polyTime.comp hI).prod (snd _ _)))
      (const _)
  have hev : ComputableInPolyTime (fun q : QTMTInst × List ℕ =>
      slpEval qdOne qdMul qdInv (parQ q.1) (qGenData q.1)
        ((memb (⟨q.1.m, q.1.gens⟩, q.2)).getD ⟨[], []⟩)) E (encList encQData) :=
    qEvalS_polyTime.comp (g := fun q : QTMTInst × List ℕ =>
      ((parQ q.1, qGenData q.1), (memb (⟨q.1.m, q.1.gens⟩, q.2)).getD ⟨[], []⟩))
      (((parQ_polyTime.comp hI).prod (qGenData_polyTime.comp hI)).prod hP)
  have hone : ComputableInPolyTime (fun q : QTMTInst × List ℕ => qdOne (parQ q.1)) E encQData :=
    qdOne_polyTime.comp (parQ_polyTime.comp hI)
  have hbody := getOr_polyTime hev (const 0) hone
  convert hbody using 1
  funext q
  simp only [elemData, qEval, headD_eq_getOr']

@[fun_prop]
theorem elemData_polyTime' {γ : Type} {enc : γ ↪ List Bool} {I : γ → QTMTInst} {l : γ → List ℕ}
    (hI : ComputableInPolyTime I enc QTMTInst.enc) (hl : ComputableInPolyTime l enc encPermL) :
    ComputableInPolyTime (fun x => elemData memb (I x) (l x)) enc encQData :=
  (elemData_polyTime hmembPT).comp (g := fun x => (I x, l x)) (hI.prod hl)

/-! ### The fibre instance -/

/-- The fibre instance on tuples, from the computed lists. -/
def fibT (t : QTMTInst.Tuple) (F : List FVec) (gs : List (List ℕ)) (reps : List (List FMat))
    (c : List FVec) (x y : FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, gs, t.2.2.2.1, reps, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, F, c, x, y,
    t.2.2.2.2.2.2.2.2.2.2.2)

omit hmembPT in
theorem fibInst_eq_fibT (I : QTMTInst) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) :
    fibInst memb I F a gs = QTMTInst.equivTuple.symm (fibT (QTMTInst.equivTuple I) F gs
      (gs.map fun l => (elemData memb I l).1)
      (gs.map fun l => affSub (parQ I) (elemData memb I l) I.x I.x)
      (normVecP I.field.p I.x.length [])
      (affSub (parQ I) (elemData memb I (permInvL I.m a)) I.y I.x)) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [fibInst, fibT, QTMTInst.equivTuple, Function.comp_def]

omit hmembPT in
theorem fibT_polyTime : ComputableInPolyTime
    (fun z : QTMTInst.Tuple × List FVec × List (List ℕ) × List (List FMat) × List FVec × FVec ×
      FVec => fibT z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
    (encPair encQT (encPair (encList QTMTInst.encFVec) (encPair encPermLs
      (encPair (encList (encList QTMTInst.encFMat)) (encPair (encList QTMTInst.encFVec)
        (encPair QTMTInst.encFVec QTMTInst.encFVec)))))) encQT := by
  unfold fibT
  polytime

/-- The encoding of the inputs of the fibre instance. -/
noncomputable abbrev encFibI : QTMTInst × List FVec × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs))

theorem fibInst_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) => fibInst memb z.1 z.2.1 z.2.2.1 z.2.2.2)
    encFibI QTMTInst.enc := by
  have hed := elemData_polyTime hmembPT
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) => z.1)
      encFibI QTMTInst.enc := fst _ _
  have hpar := parQ_polyTime
  have hx : ComputableInPolyTime (fun I : QTMTInst => I.x) QTMTInst.enc QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.1)
      QTMTInst.enc QTMTInst.encFVec by polytime)
  have hy : ComputableInPolyTime (fun I : QTMTInst => I.y) QTMTInst.enc QTMTInst.encFVec := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime
      (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.1)
      QTMTInst.enc QTMTInst.encFVec by polytime)
  have hp : ComputableInPolyTime (fun I : QTMTInst => I.field.p) QTMTInst.enc encUnary := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).1.1)
      QTMTInst.enc encUnary by polytime)
  have hm : ComputableInPolyTime (fun I : QTMTInst => I.m) QTMTInst.enc encUnary := by
    have h := tuple_polyTime
    exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).2.1)
      QTMTInst.enc encUnary by polytime)
  have hq1 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × List ℕ × List (List ℕ)) ×
      List ℕ => q.1) (encPair encFibI encPermL) encFibI := fst _ _
  have hq11 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × List ℕ × List (List ℕ)) ×
      List ℕ => q.1.1) (encPair encFibI encPermL) QTMTInst.enc := hI.comp hq1
  have hq2 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × List ℕ × List (List ℕ)) ×
      List ℕ => q.2) (encPair encFibI encPermL) encPermL := snd _ _
  have hgs : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      z.2.2.2) encFibI encPermLs := by polytime
  -- the generator matrices
  have hreps : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      z.2.2.2.map fun l => (elemData memb z.1 l).1) encFibI (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (f := fun (z : QTMTInst × List FVec × List ℕ × List (List ℕ)) l =>
      (elemData memb z.1 l).1) hgs
      ((fst _ _).comp (elemData_polyTime' hmembPT hq11 hq2))
  -- the translations
  have hcs : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      z.2.2.2.map fun l => affSub (parQ z.1) (elemData memb z.1 l) z.1.x z.1.x) encFibI
      (encList QTMTInst.encFVec) := by
    refine mapWithInput (f := fun (z : QTMTInst × List FVec × List ℕ × List (List ℕ)) l =>
      affSub (parQ z.1) (elemData memb z.1 l) z.1.x z.1.x) hgs ?_
    have h2 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × List ℕ × List (List ℕ)) ×
        List ℕ => q.1.1) (encPair encFibI encPermL) QTMTInst.enc := hq11
    have h1 : ComputableInPolyTime (fun q : (QTMTInst × List FVec × List ℕ × List (List ℕ)) ×
        List ℕ => elemData memb q.1.1 q.2) (encPair encFibI encPermL) encQData :=
      elemData_polyTime' hmembPT hq11 hq2
    have h3 := hpar.comp h2
    have h4 := hx.comp h2
    unfold affSub
    clear hed hI hreps hmembPT hpar hx hy hp hm hq1 hq11 hq2 hgs
    polytime
  -- the target
  have hyv : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      affSub (parQ z.1) (elemData memb z.1 (permInvL z.1.m z.2.2.1)) z.1.y z.1.x) encFibI
      QTMTInst.encFVec := by
    have h1 : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
        elemData memb z.1 (permInvL z.1.m z.2.2.1)) encFibI encQData :=
      elemData_polyTime' hmembPT hI (permInvL_polyTime' (hm.comp hI) (by polytime))
    have h3 := hpar.comp hI
    have h4 := hx.comp hI
    have h5 := hy.comp hI
    unfold affSub
    clear hed hreps hcs hmembPT hpar hx hy hp hm hq1 hq11 hq2 hgs
    polytime
  have hxv : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      normVecP z.1.field.p z.1.x.length []) encFibI QTMTInst.encFVec := by
    have h3 := hp.comp hI
    have h4 := hx.comp hI
    clear hed hreps hcs hyv hmembPT hpar hx hy hp hm hq1 hq11 hq2 hgs
    polytime
  have hF : ComputableInPolyTime (fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      z.2.1) encFibI (encList QTMTInst.encFVec) := by polytime
  have h := qtmtOfTuple_polyTime.comp (fibT_polyTime.comp
    (g := fun z : QTMTInst × List FVec × List ℕ × List (List ℕ) =>
      (QTMTInst.equivTuple z.1, z.2.1, z.2.2.2, z.2.2.2.map fun l => (elemData memb z.1 l).1,
        z.2.2.2.map (fun l => affSub (parQ z.1) (elemData memb z.1 l) z.1.x z.1.x),
        normVecP z.1.field.p z.1.x.length [],
        affSub (parQ z.1) (elemData memb z.1 (permInvL z.1.m z.2.2.1)) z.1.y z.1.x))
    ((tuple_polyTime.comp hI).prod (hF.prod (hgs.prod
      (hreps.prod (hcs.prod (hxv.prod hyv)))))))
  convert h using 1
  funext z
  exact fibInst_eq_fibT z.1 z.2.1 z.2.2.1 z.2.2.2

end Memb

end GroupIso.Deg2.Alg2
