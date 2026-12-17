import GroupIso.Deg2.Alg.BridgeOut
import GroupIso.Deg2.R4b.KerPolyTime
import GroupIso.MTC.Alg.SLPEval

/-!
# The local step on call states in polynomial time

The local call `locOf` (`Deg2/Alg/BridgeLoc.lean`) and the translation of the output `outOf`
(`Deg2/Alg/BridgeOut.lean`) are computable in polynomial time, given polynomial-time sub-steps
(`normal_core`, `R4.coset_reps`, `natural_modules`), the pointwise stabilizer, membership and
succinct generating set algorithms of `Cited.sims71_*`, and a polynomial-time local step on the
local calls.
-/

namespace GroupIso.Deg2.W3Bridge

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.ThreeTensor.Alg (LocInst LocOut)

/-- The tuple encoding of local calls. -/
noncomputable abbrev encLocT : LocInst.Tuple ↪ List Bool :=
  encPair QTMTInst.enc (encPair encPermLs (encPair encPermLs (encPair encPermLs
    (encPair encUnary (encPair encPermLs (encPair encPermLs (encPair (encList encUnary)
      (encList (encList QTMTInst.encFMat)))))))))

theorem locOfTuple_polyTime : ComputableInPolyTime LocInst.equivTuple.symm encLocT LocInst.enc :=
  of_eq fun t => by simp only [LocInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

section Loc

variable {ng : CallSt → List (List ℕ)}
  {cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)}
  {nm : CallSt × List (List ℕ) → List ℕ × List (List FMat)} {pws : PermGrp × List ℕ → ElemsOut}

/-- The local call in tuple form. -/
def locTup (ng : CallSt → List (List ℕ))
    (cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ))
    (nm : CallSt × List (List ℕ) → List ℕ × List (List FMat)) (pws : PermGrp × List ℕ → ElemsOut)
    (b0 cst cstab : ℕ) (f : CallSt) : LocInst.Tuple :=
  (f.1, kerGens pws f.1, ng f, (jointOf ng cr b0 cst cstab f).1, cmOf f, ng f, ng f,
    (nm (f, ng f)).1, (nm (f, ng f)).2)

theorem locOf_eq (b0 cst cstab : ℕ) :
    locOf ng cr nm pws b0 cst cstab = LocInst.equivTuple.symm ∘ locTup ng cr nm pws b0 cst cstab :=
  rfl

theorem locOf_polyTime (b0 cst cstab : ℕ) (hng : ComputableInPolyTime ng encCallSt encPermLs)
    (hcr : ComputableInPolyTime cr encCosIn encPermLs)
    (hnm : ComputableInPolyTime nm (encPair encCallSt encPermLs)
      (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))))
    (hpws : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (locOf ng cr nm pws b0 cst cstab) encCallSt LocInst.enc := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have h2 : ComputableInPolyTime (fun f : CallSt => kerGens pws f.1) encCallSt encPermLs :=
    (kerGens_polyTime hpws).comp h1
  have h3 : ComputableInPolyTime (fun f : CallSt => (jointOf ng cr b0 cst cstab f).1) encCallSt
      encPermLs := (fst _ _).comp (jointOf_polyTime b0 cst cstab hng hcr)
  have h5 : ComputableInPolyTime (fun f : CallSt => nm (f, ng f)) encCallSt
      (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) :=
    hnm.comp (g := fun f : CallSt => (f, ng f)) (id'.prod hng)
  have h6 := (fst _ _).comp h5
  have h7 := (snd _ _).comp h5
  have ht : ComputableInPolyTime (locTup ng cr nm pws b0 cst cstab) encCallSt encLocT :=
    h1.prod (h2.prod (hng.prod (h3.prod (cmOf_polyTime.prod (hng.prod (hng.prod (h6.prod h7)))))))
  rw [locOf_eq]
  exact locOfTuple_polyTime.comp ht

end Loc

/-! ### The output -/

theorem normL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => normL x.1 x.2)
    (encPair encUnary encPermL) encPermL := by
  unfold normL
  polytime

theorem isPermL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => isPermL x.1 x.2)
    (encPair encUnary encPermL) encBool := by
  unfold isPermL
  polytime

theorem cmpOut_polyTime {sg : ℕ × List (List ℕ) → List ℕ}
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime (fun x : ℕ × TransOut => cmpOut sg x.1 x.2)
      (encPair encUnary QTMTInst.encOut) QTMTInst.encOut := by
  have hc := compress_polyTime hsg
  clear hsg
  unfold cmpOut
  polytime

section Out

variable {memb : PermGrp × List ℕ → Option SLP} {sg : ℕ × List (List ℕ) → List ℕ}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hsgPT : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary))

include hmembPT in
theorem okW_polyTime : ComputableInPolyTime (fun x : CallSt × List ℕ => okW memb x.1 x.2)
    (encPair encCallSt encPermL) encBool := by
  have hm : ComputableInPolyTime (fun x : CallSt × List ℕ => cmOf x.1) (encPair encCallSt encPermL)
      encUnary := cmOf_polyTime.comp (fst _ _)
  have hn : ComputableInPolyTime (fun x : CallSt × List ℕ => normL (cmOf x.1) x.2)
      (encPair encCallSt encPermL) encPermL :=
    normL_polyTime.comp (g := fun x : CallSt × List ℕ => (cmOf x.1, x.2)) (hm.prod (snd _ _))
  have hp : ComputableInPolyTime
      (fun x : CallSt × List ℕ => isPermL (cmOf x.1) (normL (cmOf x.1) x.2))
      (encPair encCallSt encPermL) encBool :=
    isPermL_polyTime.comp (g := fun x : CallSt × List ℕ => (cmOf x.1, normL (cmOf x.1) x.2))
      (hm.prod hn)
  have hs : ComputableInPolyTime
      (fun x : CallSt × List ℕ => inSub memb (cmOf x.1) (cgensOf x.1) (normL (cmOf x.1) x.2))
      (encPair encCallSt encPermL) encBool :=
    inSub_polyTime' hmembPT hm (cgensOf_polyTime.comp (fst _ _)) hn
  clear hmembPT
  unfold okW
  polytime

include hmembPT in
theorem fibOut_polyTime : ComputableInPolyTime
    (fun x : CallSt × (List ℕ × QTMTInst) => fibOut memb x.1 x.2)
    (encPair encCallSt (encPair encPermL QTMTInst.enc)) encLocOut := by
  have hok : ComputableInPolyTime (fun x : CallSt × (List ℕ × QTMTInst) => okW memb x.1 x.2.1)
      (encPair encCallSt (encPair encPermL QTMTInst.enc)) encBool :=
    (okW_polyTime hmembPT).comp (g := fun x : CallSt × (List ℕ × QTMTInst) => (x.1, x.2.1))
      ((fst _ _).prod ((fst _ _).comp (snd _ _)))
  have hn : ComputableInPolyTime (fun x : CallSt × (List ℕ × QTMTInst) => normL (cmOf x.1) x.2.1)
      (encPair encCallSt (encPair encPermL QTMTInst.enc)) encPermL :=
    normL_polyTime.comp (g := fun x : CallSt × (List ℕ × QTMTInst) => (cmOf x.1, x.2.1))
      ((cmOf_polyTime.comp (fst _ _)).prod ((fst _ _).comp (snd _ _)))
  have hyes : ComputableInPolyTime (fun x : CallSt × (List ℕ × QTMTInst) =>
      ((some (normL (cmOf x.1) x.2.1, (x.2.2, x.1.2)), none) :
        Option (List ℕ × CallSt) × TransOut))
      (encPair encCallSt (encPair encPermL QTMTInst.enc)) encLocOut := by
    clear hok hmembPT
    polytime
  have hno : ComputableInPolyTime (fun _ : CallSt × (List ℕ × QTMTInst) =>
      ((none, none) : Option (List ℕ × CallSt) × TransOut))
      (encPair encCallSt (encPair encPermL QTMTInst.enc)) encLocOut := const _
  unfold fibOut
  exact ComputableInPolyTime.ite hok hyes hno

include hmembPT hsgPT in
theorem outOf_polyTime : ComputableInPolyTime (outOf memb sg)
    (encPair encCallSt ThreeTensor.Alg.encLocOut) encLocOut := by
  have hfib := fibOut_polyTime hmembPT
  have hans : ComputableInPolyTime
      (fun p : (CallSt × LocOut) × TransOut => ansOut sg p.1.1 p.2)
      (encPair (encPair encCallSt ThreeTensor.Alg.encLocOut) QTMTInst.encOut) encLocOut := by
    have hc : ComputableInPolyTime
        (fun p : (CallSt × LocOut) × TransOut => cmpOut sg (cmOf p.1.1) p.2)
        (encPair (encPair encCallSt ThreeTensor.Alg.encLocOut) QTMTInst.encOut)
        QTMTInst.encOut :=
      (cmpOut_polyTime hsgPT).comp
        (g := fun p : (CallSt × LocOut) × TransOut => (cmOf p.1.1, p.2))
        ((cmOf_polyTime.comp ((fst _ _).comp (fst _ _))).prod (snd _ _))
    clear hfib hmembPT hsgPT
    unfold ansOut
    polytime
  have hR : ComputableInPolyTime (fun x : CallSt × LocOut => x.2.getRight?)
      (encPair encCallSt ThreeTensor.Alg.encLocOut)
      (encOption (encPair encPermL QTMTInst.enc)) :=
    MTC.Alg.getRight?_polyTime' (snd _ _)
  have hL : ComputableInPolyTime (fun x : CallSt × LocOut => x.2.getLeft?)
      (encPair encCallSt ThreeTensor.Alg.encLocOut) (encOption QTMTInst.encOut) :=
    MTC.Alg.getLeft?_polyTime' (snd _ _)
  have hinner : ComputableInPolyTime
      (fun x : CallSt × LocOut => x.2.getRight?.elim (none, none) (fibOut memb x.1))
      (encPair encCallSt ThreeTensor.Alg.encLocOut) encLocOut :=
    optionElimWithInput hR (const _)
      (hfib.comp (g := fun p : (CallSt × LocOut) × (List ℕ × QTMTInst) => (p.1.1, p.2))
        ((fst _ _).comp (fst _ _) |>.prod (snd _ _)))
  unfold outOf
  exact optionElimWithInput hL hinner hans

end Out

/-- **The local step on call states runs in polynomial time.** -/
theorem bridgeF_polyTime {lc : CallSt → LocInst} {loc : LocInst → LocOut}
    {memb : PermGrp × List ℕ → Option SLP} {sg : ℕ × List (List ℕ) → List ℕ}
    (hlc : ComputableInPolyTime lc encCallSt LocInst.enc)
    (hloc : ComputableInPolyTime loc LocInst.enc ThreeTensor.Alg.encLocOut)
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hsgPT : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime (bridgeF lc loc memb sg) encCallSt encLocOut :=
  (outOf_polyTime hmembPT hsgPT).comp (g := fun f : CallSt => (f, loc (lc f)))
    (id'.prod (hloc.comp hlc))

end GroupIso.Deg2.W3Bridge
