import GroupIso.MTC.Alg.W5.QuadDefs

/-!
# The quadratic step of `cor:form-tuples-char2`: polynomial time

The list routines of `QuadDefs.lean` are polynomial-time (`polytime`), hence so are the instance
builder `mkAT` (`mkAT_polyTime`) and the whole step `quadAlg` for any polynomial-time point
affine transporter algorithm (`quadAlg_polyTime`). The number `q^n ≤ budget` of numbered vectors
enters in unary through the budget.
-/

namespace GroupIso.W5MTC

open GroupIso.MTC.Alg GroupIso.FqLA Turing.MultiTapeTM ComputableInPolyTime

theorem eL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ => eL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encUnary)) encFVec := by
  unfold eL
  polytime

@[fun_prop]
theorem eL_polyTime' {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
    {D k : α → ℕ} (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hD : ComputableInPolyTime D encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => eL ⟨p x, poly x⟩ (D x) (k x)) encIn encFVec :=
  eL_polyTime.comp (g := fun x => ((p x, poly x), D x, k x)) ((hp.prod hpoly).prod (hD.prod hk))

theorem qvalL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat × FVec => qvalL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encFMat encFVec))) encFElt := by
  unfold qvalL
  polytime

@[fun_prop]
theorem qvalL_polyTime' {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {Mt : α → FMat} {u : α → FVec} (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hM : ComputableInPolyTime Mt encIn encFMat)
    (hu : ComputableInPolyTime u encIn encFVec) :
    ComputableInPolyTime (fun x => qvalL ⟨p x, poly x⟩ (n x) (Mt x) (u x)) encIn encFElt :=
  qvalL_polyTime.comp (g := fun x => ((p x, poly x), n x, Mt x, u x))
    ((hp.prod hpoly).prod (hn.prod (hM.prod hu)))

theorem zeroV_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => zeroV ⟨x.1.1, x.1.2⟩ x.2) (encPair encField encUnary) encFVec := by
  unfold zeroV
  polytime

theorem permL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat => permL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary encFMat))) (encList encUnary) := by
  unfold permL
  polytime

theorem matOfPermL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × List ℕ => matOfPermL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encList encUnary)))) encFMat := by
  unfold matOfPermL
  polytime

theorem sqBlkL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat => sqBlkL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  unfold sqBlkL
  polytime

theorem dvecL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat × List FMat × FMat =>
      dvecL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encField (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
      encFMat)))) encFVec := by
  unfold dvecL
  polytime

theorem flagL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × ℕ => flagL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary encUnary)))
    (encList (encList encFVec)) := by
  unfold flagL
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem zeroV_polyTime' {D : α → ℕ} (hD : ComputableInPolyTime D encIn encUnary) :
    ComputableInPolyTime (fun x => zeroV ⟨p x, poly x⟩ (D x)) encIn encFVec :=
  zeroV_polyTime.comp (g := fun x => ((p x, poly x), D x)) ((hp.prod hpoly).prod hD)

@[fun_prop]
theorem permL_polyTime' {n M : α → ℕ} {U : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hM : ComputableInPolyTime M encIn encUnary)
    (hU : ComputableInPolyTime U encIn encFMat) :
    ComputableInPolyTime (fun x => permL ⟨p x, poly x⟩ (n x) (M x) (U x)) encIn
      (encList encUnary) :=
  permL_polyTime.comp (g := fun x => ((p x, poly x), n x, M x, U x))
    ((hp.prod hpoly).prod (hn.prod (hM.prod hU)))

@[fun_prop]
theorem matOfPermL_polyTime' {n M : α → ℕ} {w : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hM : ComputableInPolyTime M encIn encUnary)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => matOfPermL ⟨p x, poly x⟩ (n x) (M x) (w x)) encIn encFMat :=
  matOfPermL_polyTime.comp (g := fun x => ((p x, poly x), n x, M x, w x))
    ((hp.prod hpoly).prod (hn.prod (hM.prod hw)))

@[fun_prop]
theorem sqBlkL_polyTime' {n r : α → ℕ} {U : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary)
    (hU : ComputableInPolyTime U encIn encFMat) :
    ComputableInPolyTime (fun x => sqBlkL ⟨p x, poly x⟩ (n x) (r x) (U x)) encIn encFMat :=
  sqBlkL_polyTime.comp (g := fun x => ((p x, poly x), n x, r x, U x))
    ((hp.prod hpoly).prod (hn.prod (hr.prod hU)))

@[fun_prop]
theorem dvecL_polyTime' {n : α → ℕ} {As Bs : α → List FMat} {U : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hA : ComputableInPolyTime As encIn (encList encFMat))
    (hB : ComputableInPolyTime Bs encIn (encList encFMat))
    (hU : ComputableInPolyTime U encIn encFMat) :
    ComputableInPolyTime (fun x => dvecL ⟨p x, poly x⟩ (n x) (As x) (Bs x) (U x)) encIn encFVec :=
  dvecL_polyTime.comp (g := fun x => ((p x, poly x), n x, As x, Bs x, U x))
    ((hp.prod hpoly).prod (hn.prod (hA.prod (hB.prod hU))))

@[fun_prop]
theorem flagL_polyTime' {D n r : α → ℕ} (hD : ComputableInPolyTime D encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => flagL ⟨p x, poly x⟩ (D x) (n x) (r x)) encIn
      (encList (encList encFVec)) :=
  flagL_polyTime.comp (g := fun x => ((p x, poly x), D x, n x, r x))
    ((hp.prod hpoly).prod (hD.prod (hn.prod hr)))

end Compositional

/-- The instance builder on tuples. -/
def mkATT (z : MTC.FormInst.Tuple × (FMat × List FMat)) : MTC.ATInst.Tuple :=
  MTC.ATInst.equivTuple (mkAT (MTC.FormInst.equivTuple.symm z.1) z.2.1 z.2.2)

/-- The encoding of the input of the quadratic step's instance builder, on tuples. -/
abbrev encMkIn : MTC.FormInst.Tuple × (FMat × List FMat) ↪ List Bool :=
  encPair MTC.FormInst.encTuple (encPair MTC.encFMat (encList MTC.encFMat))

/-- The encoding of point affine transporter instances, on tuples. -/
abbrev encATT : MTC.ATInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
      (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFVec)
        (encPair (encList (encList QTMTInst.encFVec)) (encPair QTMTInst.encFVec
          (encPair QTMTInst.encFVec (encPair encUnary encUnary)))))))))

theorem mkATT_polyTime : ComputableInPolyTime mkATT encMkIn encATT := by
  have e : mkATT = fun z => ((z.1.1.1, z.1.1.2),
      capPow z.1.1.1 (z.1.2.1 * (z.1.1.2.length - 1)) z.1.2.2.2.2.2.2,
      z.2.2.map (permL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1
        (capPow z.1.1.1 (z.1.2.1 * (z.1.1.2.length - 1)) z.1.2.2.2.2.2.2)),
      z.1.2.2.2.2.2.1.length * z.1.2.1,
      z.2.2.map (sqBlkL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.2.2.2.1.length),
      z.2.2.map (dvecL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.2.2.2.1 z.1.2.2.2.2.2.1),
      (if 0 < z.1.2.1 then flagL ⟨z.1.1.1, z.1.1.2⟩ (z.1.2.2.2.2.2.1.length * z.1.2.1) z.1.2.1
        z.1.2.2.2.2.2.1.length else []),
      zeroV ⟨z.1.1.1, z.1.1.2⟩ (z.1.2.2.2.2.2.1.length * z.1.2.1),
      dvecL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.2.2.1 z.1.2.2.2.2.2.1
        (invMat ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2.1),
      z.1.2.1, z.1.2.2.2.2.2.2) := rfl
  rw [e]
  polytime

theorem mkAT_polyTime : ComputableInPolyTime (fun z : MTC.FormInst × (FMat × List FMat) =>
    mkAT z.1 z.2.1 z.2.2) (encPair MTC.FormInst.enc (encPair MTC.encFMat (encList MTC.encFMat)))
    MTC.ATInst.enc := by
  have hin : ComputableInPolyTime (fun z : MTC.FormInst × (FMat × List FMat) =>
      (MTC.FormInst.equivTuple z.1, z.2))
      (encPair MTC.FormInst.enc (encPair MTC.encFMat (encList MTC.encFMat))) encMkIn :=
    ComputableInPolyTime.of_eq fun _ => by
      simp only [encPair_apply, MTC.FormInst.enc, encOfEquiv_apply]
  have hout : ComputableInPolyTime MTC.ATInst.equivTuple.symm encATT MTC.ATInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [MTC.ATInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h := hout.comp (mkATT_polyTime.comp hin)
  convert h using 1
  funext z
  simp [mkATT]

theorem quadOutT_polyTime : ComputableInPolyTime
    (fun z : (MTC.FormInst.Tuple × (FMat × List FMat)) × (List ℕ × List (List ℕ)) =>
      ((matMul ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2.1
        (matOfPermL ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1
          (capPow z.1.1.1.1 (z.1.1.2.1 * (z.1.1.1.2.length - 1)) z.1.1.2.2.2.2.2.2) z.2.1),
        z.2.2.map (matOfPermL ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1
          (capPow z.1.1.1.1 (z.1.1.2.1 * (z.1.1.1.2.length - 1)) z.1.1.2.2.2.2.2.2))) :
        FMat × List FMat))
    (encPair encMkIn (encPair (encList encUnary) (encList (encList encUnary))))
    (encPair MTC.encFMat (encList MTC.encFMat)) := by
  polytime

theorem quadOut_polyTime : ComputableInPolyTime
    (fun z : (MTC.FormInst × (FMat × List FMat)) × (List ℕ × List (List ℕ)) =>
      quadOut z.1.1 z.1.2.1 z.2)
    (encPair (encPair MTC.FormInst.enc (encPair MTC.encFMat (encList MTC.encFMat)))
      (encPair (encList encUnary) (encList (encList encUnary))))
    (encPair MTC.encFMat (encList MTC.encFMat)) := by
  have hin : ComputableInPolyTime
      (fun z : (MTC.FormInst × (FMat × List FMat)) × (List ℕ × List (List ℕ)) =>
        ((MTC.FormInst.equivTuple z.1.1, z.1.2), z.2))
      (encPair (encPair MTC.FormInst.enc (encPair MTC.encFMat (encList MTC.encFMat)))
        (encPair (encList encUnary) (encList (encList encUnary))))
      (encPair encMkIn (encPair (encList encUnary) (encList (encList encUnary)))) :=
    ComputableInPolyTime.of_eq fun _ => by
      simp only [encPair_apply, MTC.FormInst.enc, encOfEquiv_apply]
  have h := quadOutT_polyTime.comp hin
  convert h using 1
  funext z
  simp only [Function.comp, quadOut, numV, FieldPres.deg]
  rfl

/-- **Polynomial time of the quadratic step**, for a polynomial-time transporter algorithm. -/
theorem quadAlg_polyTime {atA : MTC.ATInst → TransOut}
    (hat : ComputableInPolyTime atA MTC.ATInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (quadAlg atA) (encPair MTC.FormInst.enc MTC.encMatCosetOut)
      MTC.encMatCosetOut := by
  have h1 := fst MTC.FormInst.enc MTC.encMatCosetOut
  have h2 := snd MTC.FormInst.enc MTC.encMatCosetOut
  have hpair : ComputableInPolyTime
      (fun q : (MTC.FormInst × MTC.MatCosetOut) × (FMat × List FMat) => (q.1.1, q.2))
      (encPair (encPair MTC.FormInst.enc MTC.encMatCosetOut)
        (encPair MTC.encFMat (encList MTC.encFMat)))
      (encPair MTC.FormInst.enc (encPair MTC.encFMat (encList MTC.encFMat))) :=
    (fst _ _).fst'.prod (snd _ _)
  have hAT := hat.comp (mkAT_polyTime.comp hpair)
  have hbody : ComputableInPolyTime
      (fun q : ((MTC.FormInst × MTC.MatCosetOut) × (FMat × List FMat)) ×
          (List ℕ × List (List ℕ)) => some (quadOut q.1.1.1 q.1.2.1 q.2))
      (encPair (encPair (encPair MTC.FormInst.enc MTC.encMatCosetOut)
        (encPair MTC.encFMat (encList MTC.encFMat)))
        (encPair (encList encUnary) (encList (encList encUnary)))) MTC.encMatCosetOut :=
    (optionSome _).comp (quadOut_polyTime.comp (g := fun q :
      ((MTC.FormInst × MTC.MatCosetOut) × (FMat × List FMat)) × (List ℕ × List (List ℕ)) =>
        ((q.1.1.1, q.1.2), q.2)) ((hpair.comp (fst _ _)).prod (snd _ _)))
  have hinner : ComputableInPolyTime
      (fun q : (MTC.FormInst × MTC.MatCosetOut) × (FMat × List FMat) =>
        (atA (mkAT q.1.1 q.2.1 q.2.2)).elim none fun wg => some (quadOut q.1.1 q.2.1 wg))
      (encPair (encPair MTC.FormInst.enc MTC.encMatCosetOut)
        (encPair MTC.encFMat (encList MTC.encFMat))) MTC.encMatCosetOut :=
    optionElimWithInput hAT (const none) hbody
  unfold quadAlg
  exact optionElimWithInput h2 (const none) hinner

end GroupIso.W5MTC
