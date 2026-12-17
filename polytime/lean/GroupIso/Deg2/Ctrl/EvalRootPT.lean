import GroupIso.Deg2.Ctrl.EvalRootDef

/-!
# The root call of `transport:tree-general` on the evaluation problem: polynomial time

`transport:tree-general`. The root call `rootE r κ I` is computed in polynomial time from the
encoding of `I` (`rootE_polyTime`): bases of the summands (`FpLA.spanBasis`), the matrix of the
concatenated bases and its inverse (`FpA.matInvP`), the change of basis `R1.bcCall`, the kinds
(`W3Convert.usedB`), the blocks and the computed `b` (`Alg3.bnumC`).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Convert GroupIso.GroupIsoSec.ModAlg Turing.MultiTapeTM ComputableInPolyTime

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem spanBasis_pt' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList QTMTInst.encFVec)) :
    ComputableInPolyTime (fun x => FpLA.spanBasis (p x) (n x) (vs x)) enc
      (encList QTMTInst.encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hvs))

/-- The encoding of the data of `adCat`. -/
abbrev encAdIn : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair encUnary
    (encPair (encList (encList (encList QTMTInst.encFVec))) encUnary))))

theorem sumBases_pt : ComputableInPolyTime (fun x : ℕ × ℕ × List (List FVec) =>
    sumBases x.1 x.2.1 x.2.2) (encPair encUnary (encPair encUnary
      (encList (encList QTMTInst.encFVec)))) (encList (encList QTMTInst.encFVec)) := by
  have h : ComputableInPolyTime (fun y : (ℕ × ℕ × List (List FVec)) × List FVec =>
      FpLA.spanBasis y.1.1 y.1.2.1 y.2) (encPair (encPair encUnary (encPair encUnary
        (encList (encList QTMTInst.encFVec)))) (encList QTMTInst.encFVec))
        (encList QTMTInst.encFVec) :=
    spanBasis_pt' (by polytime) (by polytime) (by polytime)
  unfold sumBases
  polytime

theorem catBasis_pt : ComputableInPolyTime (fun x : ℕ × ℕ × List (List FVec) =>
    catBasis x.1 x.2.1 x.2.2) (encPair encUnary (encPair encUnary
      (encList (encList QTMTInst.encFVec)))) (encList QTMTInst.encFVec) := by
  have h := sumBases_pt
  unfold catBasis
  polytime

theorem adCat_eq (x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ) :
    adCat x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 =
      if x.2.2.1 ≤ x.2.2.2.2.2 && decide (x.2.2.2.2.2 < x.2.2.1 + x.2.2.2.1) then
        (colsMatR (x.2.1.getD x.2.2.2.2.2 0) (catBasis x.1 (x.2.1.getD x.2.2.2.2.2 0)
            (x.2.2.2.2.1.getD (x.2.2.2.2.2 - x.2.2.1) [])),
          FpA.matInvP x.1 (x.2.1.getD x.2.2.2.2.2 0)
            (colsMatR (x.2.1.getD x.2.2.2.2.2 0) (catBasis x.1 (x.2.1.getD x.2.2.2.2.2 0)
              (x.2.2.2.2.1.getD (x.2.2.2.2.2 - x.2.2.1) []))),
          List.replicate (x.2.1.getD x.2.2.2.2.2 0) 0)
      else (FpA.idMatP x.1 (x.2.1.getD x.2.2.2.2.2 0), FpA.idMatP x.1 (x.2.1.getD x.2.2.2.2.2 0),
        List.replicate (x.2.1.getD x.2.2.2.2.2 0) 0) := by
  unfold adCat
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem adCat_pt : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ =>
    adCat x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encAdIn PT.encAd := by
  have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ =>
      catBasis x.1 (x.2.1.getD x.2.2.2.2.2 0) (x.2.2.2.2.1.getD (x.2.2.2.2.2 - x.2.2.1) []))
      encAdIn (encList QTMTInst.encFVec) :=
    catBasis_pt.comp (g := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ =>
      (x.1, x.2.1.getD x.2.2.2.2.2 0, x.2.2.2.2.1.getD (x.2.2.2.2.2 - x.2.2.1) []))
      (by polytime)
  have h2 := MatrixGroup.Alg.colsMatR_polyTime' (enc := encAdIn)
    (N := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ => x.2.1.getD x.2.2.2.2.2 0)
    (by polytime) h1
  have h3 := FpA.matInvP_polyTime' (enc := encAdIn)
    (p := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ => x.1)
    (d := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ => x.2.1.getD x.2.2.2.2.2 0)
    (by polytime) (by polytime) h2
  have h4 := FpA.idMatP_polyTime' (enc := encAdIn)
    (p := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ => x.1)
    (d := fun x : ℕ × List ℕ × ℕ × ℕ × List (List (List FVec)) × ℕ => x.2.1.getD x.2.2.2.2.2 0)
    (by polytime) (by polytime)
  rw [funext adCat_eq]
  clear h1
  polytime

end PolyTime

/-! ### The fields of an evaluation instance -/

/-- The encoding of the tuple form of evaluation instances. -/
noncomputable abbrev encEvT : QTMTInst × ℕ × CataloguePres ↪ List Bool :=
  encPair QTMTInst.enc (encPair encUnary CataloguePres.enc)

theorem evTuple_pt : ComputableInPolyTime EvalQTMTInst.equivTuple EvalQTMTInst.enc encEvT :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem base_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.base) EvalQTMTInst.enc
    QTMTInst.enc :=
  (fst _ _).comp evTuple_pt

theorem s_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.s) EvalQTMTInst.enc encUnary :=
  (fst _ _).comp ((snd _ _).comp evTuple_pt)

theorem catTuple_pt : ComputableInPolyTime CataloguePres.equivTuple CataloguePres.enc
    (encPair encUnary (encPair (encList (encList (encList QTMTInst.encFVec)))
      (encPair (encList (encList (encList encUnary)))
        (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary))))))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem cat_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.cat) EvalQTMTInst.enc
    CataloguePres.enc :=
  (snd _ _).comp ((snd _ _).comp evTuple_pt)

theorem nR_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.cat.nR) EvalQTMTInst.enc
    encUnary :=
  (fst _ _).comp (catTuple_pt.comp cat_pt)

theorem summands_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.cat.summands)
    EvalQTMTInst.enc (encList (encList (encList QTMTInst.encFVec))) :=
  (fst _ _).comp ((snd _ _).comp (catTuple_pt.comp cat_pt))

theorem baseP_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.base.field.p) EvalQTMTInst.enc
    encUnary := by
  have h := tuple_polyTime.comp base_pt
  have e : (fun I : EvalQTMTInst => I.base.field.p) =
      fun I => (QTMTInst.equivTuple I.base).1.1 := rfl
  rw [e]
  polytime

theorem baseDims_pt : ComputableInPolyTime (fun I : EvalQTMTInst => I.base.dims) EvalQTMTInst.enc
    (encList encUnary) := by
  have h := tuple_polyTime.comp base_pt
  have e : (fun I : EvalQTMTInst => I.base.dims) =
      fun I => (QTMTInst.equivTuple I.base).2.2.2.1 := rfl
  rw [e]
  polytime

theorem baseShape_pt : ComputableInPolyTime (fun I : EvalQTMTInst =>
    I.base.shape.map (List.map fun f => (f.idx, f.dual, f.twist))) EvalQTMTInst.enc
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  have h := tuple_polyTime.comp base_pt
  have e : (fun I : EvalQTMTInst => I.base.shape.map (List.map fun f => (f.idx, f.dual, f.twist))) =
      fun I => (QTMTInst.equivTuple I.base).2.2.2.2.2.1 := rfl
  rw [e]
  polytime

theorem adE_pt : ComputableInPolyTime adE EvalQTMTInst.enc (encList PT.encAd) := by
  have h1 := baseP_pt
  have h2 := baseDims_pt
  have h3 := s_pt
  have h4 := nR_pt
  have h5 := summands_pt
  have h6 : ComputableInPolyTime (fun y : EvalQTMTInst × ℕ =>
      adCat y.1.base.field.p y.1.base.dims y.1.s y.1.cat.nR y.1.cat.summands y.2)
      (encPair EvalQTMTInst.enc encUnary) PT.encAd :=
    adCat_pt.comp (g := fun y : EvalQTMTInst × ℕ =>
      (y.1.base.field.p, y.1.base.dims, y.1.s, y.1.cat.nR, y.1.cat.summands, y.2)) (by polytime)
  unfold adE
  polytime

/-! ### The root call -/

theorem instE_pt (r kap : ℕ) : ComputableInPolyTime (instE r kap) EvalQTMTInst.enc QTMTInst.enc := by
  have h := PT.bcCall_pt.comp (g := fun I : EvalQTMTInst => (rootCall r kap I.base, adE I))
    (((rootCall_polyTime r kap).comp base_pt).prod adE_pt)
  exact (fst _ _).comp h

theorem kindE_eq (f0 : CallSt) (s i : ℕ) :
    kindE f0 s i = if decide (s ≤ i) && usedB f0 i then 1 else 0 := by
  unfold kindE
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem kindE_pt : ComputableInPolyTime (fun x : CallSt × ℕ × ℕ => kindE x.1 x.2.1 x.2.2)
    (encPair encCallSt (encPair encUnary encUnary)) encUnary := by
  have h := usedB_polyTime.comp (g := fun x : CallSt × ℕ × ℕ => (x.1, x.2.2))
    (show ComputableInPolyTime (fun x : CallSt × ℕ × ℕ => (x.1, x.2.2))
      (encPair encCallSt (encPair encUnary encUnary)) (encPair encCallSt encUnary) by polytime)
  rw [funext fun x : CallSt × ℕ × ℕ => kindE_eq x.1 x.2.1 x.2.2]
  polytime

/-- The encoding of the data of `blocksE`. -/
noncomputable abbrev encBlIn : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ ↪
    List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encPair encUnary (encPair encUnary
    (encList (encList (encList QTMTInst.encFVec))))))) (encPair encCallSt encUnary)

theorem blocksE_eq (x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ) :
    blocksE x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2 =
      if kindE x.2.1 x.1.2.2.1 x.2.2 == 1 then
        (if decide (x.2.2 < x.1.2.2.1 + x.1.2.2.2.1) then
          (sumBases x.1.1 (x.1.2.1.getD x.2.2 0) (x.1.2.2.2.2.getD (x.2.2 - x.1.2.2.1) [])).map
            List.length
          else [x.1.2.1.getD x.2.2 0])
      else [] := by
  unfold blocksE
  simp only [beq_iff_eq, decide_eq_true_eq]

theorem blocksE_pt : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ =>
      blocksE x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2) encBlIn
    (encList encUnary) := by
  have h1 := kindE_pt.comp
    (g := fun x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ =>
      (x.2.1, x.1.2.2.1, x.2.2))
    (show ComputableInPolyTime
      (fun x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ =>
        (x.2.1, x.1.2.2.1, x.2.2)) encBlIn (encPair encCallSt (encPair encUnary encUnary))
      by polytime)
  have h2 := sumBases_pt.comp
    (g := fun x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ =>
      (x.1.1, x.1.2.1.getD x.2.2 0, x.1.2.2.2.2.getD (x.2.2 - x.1.2.2.1) []))
    (show ComputableInPolyTime
      (fun x : (ℕ × List ℕ × ℕ × ℕ × List (List (List FVec))) × CallSt × ℕ =>
        (x.1.1, x.1.2.1.getD x.2.2 0, x.1.2.2.2.2.getD (x.2.2 - x.1.2.2.1) [])) encBlIn
      (encPair encUnary (encPair encUnary (encList (encList QTMTInst.encFVec)))) by polytime)
  rw [funext blocksE_eq]
  polytime

theorem pos_eq (I : QTMTInst) : I.shape.map (fun c => List.range c.length) =
    (I.shape.map (List.map fun f => (f.idx, f.dual, f.twist))).map fun c => List.range c.length := by
  simp [Function.comp_def]

theorem bookE_pt (r kap : ℕ) : ComputableInPolyTime (bookE r kap) EvalQTMTInst.enc encBook := by
  have h0 := (rootCall_polyTime r kap).comp base_pt
  have h1 := baseDims_pt
  have h2 := s_pt
  have hk : ComputableInPolyTime (fun y : EvalQTMTInst × ℕ => kindE (rootCall r kap y.1.base) y.1.s y.2)
      (encPair EvalQTMTInst.enc encUnary) encUnary :=
    kindE_pt.comp (g := fun y : EvalQTMTInst × ℕ => (rootCall r kap y.1.base, y.1.s, y.2))
      ((h0.comp (fst _ _)).prod ((h2.comp (fst _ _)).prod (snd _ _)))
  have hb : ComputableInPolyTime (fun y : EvalQTMTInst × ℕ => blocksE y.1.base.field.p y.1.base.dims
      y.1.s y.1.cat.nR y.1.cat.summands (rootCall r kap y.1.base) y.2)
      (encPair EvalQTMTInst.enc encUnary) (encList encUnary) :=
    blocksE_pt.comp (g := fun y : EvalQTMTInst × ℕ => ((y.1.base.field.p, y.1.base.dims,
      y.1.s, y.1.cat.nR, y.1.cat.summands), rootCall r kap y.1.base, y.2))
      ((((baseP_pt.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod ((h2.comp (fst _ _)).prod
        ((nR_pt.comp (fst _ _)).prod (summands_pt.comp (fst _ _))))))).prod
        ((h0.comp (fst _ _)).prod (snd _ _)))
  have hpos' : ComputableInPolyTime
      (fun l : List (List (ℕ × Bool × ℕ)) => l.map fun c => List.range c.length)
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) (encList (encList encUnary)) :=
    by polytime
  have hpos : ComputableInPolyTime (fun I : EvalQTMTInst => I.base.shape.map fun c => List.range c.length)
      EvalQTMTInst.enc (encList (encList encUnary)) := by
    rw [funext fun I : EvalQTMTInst => pos_eq I.base]
    exact hpos'.comp baseShape_pt
  have hsum := MTC.Alg.sumL_polyTime.comp baseDims_pt
  have e : bookE r kap = fun I : EvalQTMTInst =>
      ((List.range I.base.dims.length).map fun i => kindE (rootCall r kap I.base) I.s i,
        (List.range I.base.dims.length).map fun i => blocksE I.base.field.p I.base.dims I.s
          I.cat.nR I.cat.summands (rootCall r kap I.base) i,
        List.range I.base.dims.length,
        I.base.shape.map fun c => List.range c.length, 0, MTC.Alg.sumL I.base.dims) := by
    funext I
    simp only [bookE, MTC.Alg.sumL_eq]
  rw [e]
  clear h0 hpos'
  polytime

/-- **The root call is computed in polynomial time.** -/
theorem rootE_pt (r kap : ℕ) : ComputableInPolyTime (rootE r kap) EvalQTMTInst.enc encCallSt := by
  have h1 := instE_pt r kap
  have h2 := bookE_pt r kap
  have h3 := (LPT.bnumC_pt r).comp (g := fun I => (instE r kap I, bookE r kap I)) (h1.prod h2)
  have hsum := MTC.Alg.sumL_polyTime.comp baseDims_pt
  have e : rootE r kap = fun I => (instE r kap I, ((bookE r kap I).1, (bookE r kap I).2.1,
      (bookE r kap I).2.2.1, (bookE r kap I).2.2.2.1, bnumC r (instE r kap I, bookE r kap I),
      MTC.Alg.sumL I.base.dims)) := by
    funext I
    simp only [rootE, MTC.Alg.sumL_eq]
  rw [e]
  polytime

end GroupIso.Deg2.W4Eval
