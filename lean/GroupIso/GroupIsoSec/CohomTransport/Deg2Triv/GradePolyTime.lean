import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.LamInst
import GroupIso.GroupIsoSec.CohomTransport.Grade.PolyTime

/-!
# Degree two with trivial coefficients: the grade instances in polynomial time

The constructions `kapInst` and `lamInst` of the instances of `def:QTMT-deg3` for the grades
through `κ` and `λ` (`group:degree-two`) run in polynomial time. Every helper is certified by
the `polytime` tactic, with a composed `@[fun_prop]` form; the instances are built on the tuple
form of `QTMTInst`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4
  GroupIso.Layer

section Helpers

variable {γ : Type} {enc : γ ↪ List Bool}

theorem zeroV_polyTime : ComputableInPolyTime zeroV encUnary encFVec := by
  unfold zeroV
  polytime

@[fun_prop]
theorem zeroV_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => zeroV (n a)) enc encFVec :=
  zeroV_polyTime.comp hn

theorem dRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ => dRow x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encFVec := by
  unfold dRow
  polytime

@[fun_prop]
theorem dRow_polyTime' {p N i j : γ → ℕ} (hp : ComputableInPolyTime p enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => dRow (p a) (N a) (i a) (j a)) enc encFVec :=
  dRow_polyTime.comp (g := fun a => (p a, N a, i a, j a)) (hp.prod (hN.prod (hi.prod hj)))

theorem relL_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × List ℕ × ℕ × ℕ => relL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encTable (encPair encL (encPair encUnary encUnary))) encBool := by
  unfold relL
  polytime

@[fun_prop]
theorem relL_polyTime' {T : γ → CayleyTable} {M : γ → List ℕ} {a b : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (hM : ComputableInPolyTime M enc encL)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => relL (T x) (M x) (a x) (b x)) enc encBool :=
  relL_polyTime.comp (g := fun x => (T x, M x, a x, b x)) (hT.prod (hM.prod (ha.prod hb)))

theorem memL_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => memL x.1 x.2)
    (encPair encL encUnary) encBool := by
  unfold memL
  polytime

@[fun_prop]
theorem memL_polyTime' {M : γ → List ℕ} {a : γ → ℕ} (hM : ComputableInPolyTime M enc encL)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => memL (M x) (a x)) enc encBool :=
  memL_polyTime.comp (g := fun x => (M x, a x)) (hM.prod ha)

theorem inflRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × CayleyTable × List ℕ × ℕ =>
      inflRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable (encPair encL encUnary)))))) encFVec := by
  unfold inflRow
  polytime

theorem inflEqs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × CayleyTable × List ℕ =>
      inflEqs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable encL))))) encFMat := by
  have := inflRow_polyTime
  unfold inflEqs
  polytime

@[fun_prop]
theorem inflEqs_polyTime' {p n L D : γ → ℕ} {T : γ → CayleyTable} {M : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hT : ComputableInPolyTime T enc encTable) (hM : ComputableInPolyTime M enc encL) :
    ComputableInPolyTime (fun x => inflEqs (p x) (n x) (L x) (D x) (T x) (M x)) enc encFMat :=
  inflEqs_polyTime.comp (g := fun x => (p x, n x, L x, D x, T x, M x))
    (hp.prod (hn.prod (hL.prod (hD.prod (hT.prod hM)))))

theorem kzRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ =>
      kzRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encL encUnary))))) encFVec := by
  unfold kzRow
  polytime

theorem kzEqs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List ℕ => kzEqs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encL)))) encFMat := by
  have := kzRow_polyTime
  unfold kzEqs
  polytime

@[fun_prop]
theorem kzEqs_polyTime' {p n L D : γ → ℕ} {M : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hM : ComputableInPolyTime M enc encL) :
    ComputableInPolyTime (fun x => kzEqs (p x) (n x) (L x) (D x) (M x)) enc encFMat :=
  kzEqs_polyTime.comp (g := fun x => (p x, n x, L x, D x, M x))
    (hp.prod (hn.prod (hL.prod (hD.prod hM))))

theorem kIdx_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => kIdx x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
    encUnary := by
  unfold kIdx
  polytime

@[fun_prop]
theorem kIdx_polyTime' {n D u c a : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => kIdx (n x) (D x) (u x) (c x) (a x)) enc encUnary :=
  kIdx_polyTime.comp (g := fun x => (n x, D x, u x, c x, a x))
    (hn.prod (hD.prod (hu.prod (hc.prod ha))))

theorem getD0_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.getD x.2 0)
    (encPair encL encUnary) encUnary := by
  polytime

@[fun_prop]
theorem getD0_polyTime' {l : γ → List ℕ} {i : γ → ℕ} (hl : ComputableInPolyTime l enc encL)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) 0) enc encUnary :=
  getD0_polyTime.comp (g := fun x => (l x, i x)) (hl.prod hi)

theorem kapRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ =>
      kapRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encL (encPair encL encUnary)))))))) encFVec := by
  unfold kapRow
  polytime

theorem kapA_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ =>
      kapA x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encL encL))))))) encFMat := by
  have := kapRow_polyTime
  unfold kapA
  polytime

@[fun_prop]
theorem kapA_polyTime' {p n L D r s : γ → ℕ} {ss cs : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hss : ComputableInPolyTime ss enc encL) (hcs : ComputableInPolyTime cs enc encL) :
    ComputableInPolyTime (fun x => kapA (p x) (n x) (L x) (D x) (r x) (s x) (ss x) (cs x)) enc
      encFMat :=
  kapA_polyTime.comp (g := fun x => (p x, n x, L x, D x, r x, s x, ss x, cs x))
    (hp.prod (hn.prod (hL.prod (hD.prod (hr.prod (hs.prod (hss.prod hcs)))))))

theorem lamCnt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × CayleyTable × ℕ × ℕ × ℕ =>
      lamCnt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encTable (encPair encUnary
      (encPair encUnary encUnary)))))) encUnary := by
  unfold lamCnt
  polytime

@[fun_prop]
theorem lamCnt_polyTime' {p n D c a col : γ → ℕ} {T : γ → CayleyTable}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hT : ComputableInPolyTime T enc encTable)
    (hc : ComputableInPolyTime c enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun x => lamCnt (p x) (n x) (D x) (T x) (c x) (a x) (col x)) enc
      encUnary :=
  lamCnt_polyTime.comp (g := fun x => (p x, n x, D x, T x, c x, a x, col x))
    (hp.prod (hn.prod (hD.prod (hT.prod (hc.prod (ha.prod hcol))))))

theorem lamRow_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × CayleyTable × List ℕ × ℕ =>
      lamRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable (encPair encL encUnary))))))) encFVec := by
  unfold lamRow
  polytime

theorem lamA_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × CayleyTable × List ℕ =>
      lamA x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encTable encL)))))) encFMat := by
  have := lamRow_polyTime
  unfold lamA
  polytime

@[fun_prop]
theorem lamA_polyTime' {p n L D s : γ → ℕ} {T : γ → CayleyTable} {cs : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hT : ComputableInPolyTime T enc encTable)
    (hcs : ComputableInPolyTime cs enc encL) :
    ComputableInPolyTime (fun x => lamA (p x) (n x) (L x) (D x) (s x) (T x) (cs x)) enc encFMat :=
  lamA_polyTime.comp (g := fun x => (p x, n x, L x, D x, s x, T x, cs x))
    (hp.prod (hn.prod (hL.prod (hD.prod (hs.prod (hT.prod hcs))))))

theorem matD_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (List FMat) × ℕ => matD x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList (encList encFMat)) encUnary)))
    encFMat := by
  unfold matD
  polytime

@[fun_prop]
theorem matD_polyTime' {p D g : γ → ℕ} {alphaΓ : γ → List (List FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hα : ComputableInPolyTime alphaΓ enc (encList (encList encFMat)))
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => matD (p x) (D x) (alphaΓ x) (g x)) enc encFMat :=
  matD_polyTime.comp (g := fun x => (p x, D x, alphaΓ x, g x)) (hp.prod (hD.prod (hα.prod hg)))

theorem trA_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × List FVec × List FVec × FVec =>
      trA x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair (encList encFVec)
      (encPair (encList encFVec) encFVec)))))) encFVec := by
  unfold trA
  polytime

@[fun_prop]
theorem trA_polyTime' {p D' N : γ → ℕ} {A : γ → FMat} {ZN PG : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D' enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hZ : ComputableInPolyTime ZN enc (encList encFVec))
    (hP : ComputableInPolyTime PG enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => trA (p x) (D' x) (N x) (A x) (ZN x) (PG x) (w x)) enc encFVec :=
  trA_polyTime.comp (g := fun x => (p x, D' x, N x, A x, ZN x, PG x, w x))
    (hp.prod (hD.prod (hN.prod (hA.prod (hZ.prod (hP.prod hw))))))

end Helpers


/-! ### Fields of an instance -/

section Fields

variable {γ : Type} {enc : γ ↪ List Bool} {I : γ → CohomTransInst}
  (hI : ComputableInPolyTime I enc CohomTransInst.enc)
include hI

theorem fm_polyTime : ComputableInPolyTime (fun a => (I a).base.m) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.2.1) encCohomT
    encUnary).comp (tup_polyTime hI)

theorem fΓgens_polyTime : ComputableInPolyTime (fun a => (I a).base.Γgens) enc
    (encList (encList encUnary)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.2.2.1) encCohomT
    (encList (encList encUnary))).comp (tup_polyTime hI)

theorem fβgens_polyTime : ComputableInPolyTime (fun a => (I a).base.βgens) enc
    (encList (encList encUnary)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.2.2.2) encCohomT
    (encList (encList encUnary))).comp (tup_polyTime hI)

theorem fα_polyTime : ComputableInPolyTime (fun a => (I a).alphaΓ) enc
    (encList (encList encFMat)) :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.1) encCohomT
    (encList (encList encFMat))).comp (tup_polyTime hI)

theorem fbudget_polyTime : ComputableInPolyTime (fun a => (I a).budget) enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple =>
    t.2.2.2.2.2.2.2.2.2.2.2.2.2) encCohomT encUnary).comp (tup_polyTime hI)

theorem fgenData_polyTime : ComputableInPolyTime (fun a => genData (I a)) enc (encList encEData) :=
  (snd _ _).comp (parGen_polyTime.comp hI)

theorem fparOf_polyTime : ComputableInPolyTime (fun a => parOf (I a)) enc encEPar :=
  (fst _ _).comp (parGen_polyTime.comp hI)

theorem subX_polyTime' {f : γ → List FVec} (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => subX (I a) (f a)) enc encFVec := by
  have hp := fp_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hx := fx_polyTime hI
  unfold subX
  exact subF_polyTime' hp (by polytime) (flatC_polyTime' hD hL hf) (flatC_polyTime' hD hL hx)

end Fields

/-! ### The listed data of the grades -/

/-- The encoding of an instance with a listed subgroup. -/
noncomputable abbrev encIM : CohomTransInst × List ℕ ↪ List Bool := encPair CohomTransInst.enc encL

section Data

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))

theorem hsC_polyTime : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => hsC x.1 x.2) encIM
    (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.2) encIM encL := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      nextL x.1.base.Q x.1.base.p x.2) encIM encL :=
    nextL_polyTime.comp (g := fun x : CohomTransInst × List ℕ => (x.1.base.Q, x.1.base.p, x.2))
      (hQ.prod (hp.prod hM))
  exact homBasisK_polyTime' hp hQ hn

theorem kapRepsAt_polyTime : ComputableInPolyTime
    (fun y : (CohomTransInst × List ℕ) × ℕ => kapRepsAt y.1.1 y.1.2 y.2)
    (encPair encIM encUnary) (encList encFMat) := by
  have hI : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ => y.1.1)
    (encPair encIM encUnary) CohomTransInst.enc := (fst _ _).fst'
  have hg : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ => y.2)
    (encPair encIM encUnary) encUnary := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hα := fα_polyTime hI
  have hβ := fβgens_polyTime hI
  have hC := hsC_polyTime.comp (fst (encPair CohomTransInst.enc encL) encUnary)
  have hV : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ => hsV y.1.1)
      (encPair encIM encUnary) (encList encFVec) := homBasis_polyTime' hp hQ
  have hβg : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ =>
      y.1.1.base.βgens.getD y.2 []) (encPair encIM encUnary) encL :=
    ComputableInPolyTime.listGetDWithInput hβ hg []
  have h1 := matD_polyTime' hp hD hα hg
  have h2 := repV_polyTime' hp hC (dualElts_polyTime' hp hn hC) hβg
  have h3 := repV_polyTime' hp hV (dualElts_polyTime' hp hn hV) hβg
  unfold kapRepsAt
  polytime

theorem lamRepsAt_polyTime : ComputableInPolyTime
    (fun y : (CohomTransInst × List ℕ) × ℕ => lamRepsAt y.1.1 y.1.2 y.2)
    (encPair encIM encUnary) (encList encFMat) := by
  have hI : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ => y.1.1)
    (encPair encIM encUnary) CohomTransInst.enc := (fst _ _).fst'
  have hg : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ => y.2)
    (encPair encIM encUnary) encUnary := snd _ _
  have hp := fp_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hα := fα_polyTime hI
  have hβ := fβgens_polyTime hI
  have hC := hsC_polyTime.comp (fst (encPair CohomTransInst.enc encL) encUnary)
  have hβg : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × ℕ =>
      y.1.1.base.βgens.getD y.2 []) (encPair encIM encUnary) encL :=
    ComputableInPolyTime.listGetDWithInput hβ hg []
  have h1 := matD_polyTime' hp hD hα hg
  have h2 := repV_polyTime' hp hC (dualElts_polyTime' hp hn hC) hβg
  unfold lamRepsAt
  polytime

end Data

/-! ### The instances -/

/-- The dimension of `(D ⊗ V_{M'}^*) ⊗ V^*`. -/
def kD (x : CohomTransInst × List ℕ) : ℕ := gD x.1 * (hsC x.1 x.2).length * (hsV x.1).length

/-- The matrix of `κ`. -/
def kA (x : CohomTransInst × List ℕ) : FMat :=
  kapA x.1.base.p x.1.base.Q.length (gL x.1) (gD x.1) (hsV x.1).length (hsC x.1 x.2).length
    (dualElts x.1.base.p x.1.base.Q.length (hsV x.1))
    (dualElts x.1.base.p x.1.base.Q.length (hsC x.1 x.2))

/-- The instance of the grade through `κ`, as a tuple. -/
def kapT (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) : QTMTInst.Tuple :=
  ((x.1.base.p, [0, 1]), x.1.base.m, x.1.base.Γgens,
    [gD x.1, (hsC x.1 x.2).length, (hsV x.1).length],
    (List.range x.1.base.Γgens.length).map (kapRepsAt x.1 x.2),
    [[(0, false, 0), (1, true, 0), (2, true, 0)]],
    (kapZP memb x.1 x.2).map (matVecR x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x)),
    (kapZN memb x.1 x.2).map (matVecR x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x)),
    (genData x.1).map (fun e => trA x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x)
      (kapZN memb x.1 x.2) (gPG memb x.1) (subX x.1 (psiC (parOf x.1) e x.1.x))),
    zeroV (kD x),
    trA x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x) (kapZN memb x.1 x.2) (gPG memb x.1)
      (subX x.1 x.1.y),
    x.1.budget * x.1.base.Q.length * x.1.base.Q.length)

theorem kapInst_eq_T (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) :
    kapInst memb x = QTMTInst.equivTuple.symm (kapT memb x) := rfl

/-- The dimension of `D ⊗ V_{M'}^*`. -/
def lD (x : CohomTransInst × List ℕ) : ℕ := gD x.1 * (hsC x.1 x.2).length

/-- The matrix of `λ`. -/
def lA (x : CohomTransInst × List ℕ) : FMat :=
  lamA x.1.base.p x.1.base.Q.length (gL x.1) (gD x.1) (hsC x.1 x.2).length x.1.base.Q
    (dualElts x.1.base.p x.1.base.Q.length (hsC x.1 x.2))

/-- The instance of the grade through `λ`, as a tuple. -/
def lamT (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) : QTMTInst.Tuple :=
  ((x.1.base.p, [0, 1]), x.1.base.m, x.1.base.Γgens,
    [gD x.1, (hsC x.1 x.2).length],
    (List.range x.1.base.Γgens.length).map (lamRepsAt x.1 x.2),
    [[(0, false, 0), (1, true, 0)]],
    (lamZP memb x.1 x.2).map (matVecR x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x)),
    (lamZN memb x.1 x.2).map (matVecR x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x)),
    (genData x.1).map (fun e => trA x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x)
      (lamZN memb x.1 x.2) (gPG memb x.1) (subX x.1 (psiC (parOf x.1) e x.1.x))),
    zeroV (lD x),
    trA x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x) (lamZN memb x.1 x.2) (gPG memb x.1)
      (subX x.1 x.1.y),
    x.1.budget * x.1.base.Q.length)

theorem lamInst_eq_T (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) :
    lamInst memb x = QTMTInst.equivTuple.symm (lamT memb x) := rfl

section Inst

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem kapZN_polyTime :
    ComputableInPolyTime (fun x : CohomTransInst × List ℕ => kapZN memb x.1 x.2)
    encIM (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.2) encIM encL := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hS := (gNG_polyTime hmembPT).comp hI
  unfold kapZN
  exact preimSpan_polyTime' hp (by polytime) (by polytime) hS
    (inflEqs_polyTime' hp hn hL hD hQ hM) (const [])

theorem kapZP_polyTime :
    ComputableInPolyTime (fun x : CohomTransInst × List ℕ => kapZP memb x.1 x.2)
    encIM (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.2) encIM encL := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hS := (gPG_polyTime hmembPT).comp hI
  unfold kapZP
  exact preimSpan_polyTime' hp (by polytime) (by polytime) hS
    (inflEqs_polyTime' hp hn hL hD hQ hM) (const [])

theorem lamZN_polyTime :
    ComputableInPolyTime (fun x : CohomTransInst × List ℕ => lamZN memb x.1 x.2)
    encIM (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.2) encIM encL := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hS := kapZN_polyTime hmembPT
  have hM' : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      nextL x.1.base.Q x.1.base.p x.2) encIM encL :=
    nextL_polyTime.comp (g := fun x : CohomTransInst × List ℕ => (x.1.base.Q, x.1.base.p, x.2))
      (hQ.prod (hp.prod hM))
  unfold lamZN
  exact preimSpan_polyTime' hp (by polytime) (by polytime) hS
    (kzEqs_polyTime' hp hn hL hD hM') (const [])

theorem lamZP_polyTime :
    ComputableInPolyTime (fun x : CohomTransInst × List ℕ => lamZP memb x.1 x.2)
    encIM (encList encFVec) := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hM : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.2) encIM encL := snd _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hS := kapZP_polyTime hmembPT
  have hM' : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      nextL x.1.base.Q x.1.base.p x.2) encIM encL :=
    nextL_polyTime.comp (g := fun x : CohomTransInst × List ℕ => (x.1.base.Q, x.1.base.p, x.2))
      (hQ.prod (hp.prod hM))
  unfold lamZP
  exact preimSpan_polyTime' hp (by polytime) (by polytime) hS
    (kzEqs_polyTime' hp hn hL hD hM') (const [])

theorem kapT_polyTime : ComputableInPolyTime (kapT memb) encIM encQTMTT := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hm := fm_polyTime hI
  have hΓ := fΓgens_polyTime hI
  have hb := fbudget_polyTime hI
  have hC := hsC_polyTime
  have hV : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => hsV x.1) encIM
    (encList encFVec) := homBasis_polyTime' hp hQ
  have hlen : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec) encUnary := by
    polytime
  have hs := hlen.comp hC
  have hr := hlen.comp hV
  have hkD : ComputableInPolyTime kD encIM encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (gD x.1, (hsC x.1 x.2).length, (hsV x.1).length))
      (hD.prod (hs.prod hr))
  have hkA : ComputableInPolyTime kA encIM encFMat :=
    kapA_polyTime' hp hn hL hD hr hs (dualElts_polyTime' hp hn hV) (dualElts_polyTime' hp hn hC)
  have hLD : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => gL x.1 * gD x.1) encIM
      encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * t.2)
      (encPair encUnary encUnary) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (gL x.1, gD x.1)) (hL.prod hD)
  have hZN := kapZN_polyTime hmembPT
  have hZP := kapZP_polyTime hmembPT
  have hPG := (gPG_polyTime hmembPT).comp hI
  have c1 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => (x.1.base.p, [0, 1]))
      encIM (encPair encUnary (encList encUnary)) := hp.prod (const _)
  have c4 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      [gD x.1, (hsC x.1 x.2).length, (hsV x.1).length]) encIM (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => [t.1, t.2.1, t.2.2])
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary)).comp
      (g := fun x : CohomTransInst × List ℕ => (gD x.1, (hsC x.1 x.2).length, (hsV x.1).length))
      (hD.prod (hs.prod hr))
  have hrange : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      List.range x.1.base.Γgens.length) encIM (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => List.range l.length)
      (encList (encList encUnary)) (encList encUnary)).comp hΓ
  have c5 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) g => kapRepsAt x.1 x.2 g)
    hrange kapRepsAt_polyTime
  have hmv : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × FVec =>
      matVecR y.1.1.base.p (kD y.1) (gL y.1.1 * gD y.1.1) (kA y.1) y.2)
      (encPair encIM encFVec) encFVec :=
    matVecR_polyTime' (hp.comp (fst _ _)) (hkD.comp (fst _ _)) (hLD.comp (fst _ _))
      (hkA.comp (fst _ _)) (snd _ _)
  have c7 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) v =>
    matVecR x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x) v) hZP hmv
  have c8 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) v =>
    matVecR x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x) v) hZN hmv
  have hI2 : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData => y.1.1)
      (encPair encIM encEData) CohomTransInst.enc := hI.comp (fst _ _)
  have hpsi : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData =>
      psiC (parOf y.1.1) y.2 y.1.1.x) (encPair encIM encEData) (encList encFVec) :=
    psiC_polyTime.comp (g := fun y : (CohomTransInst × List ℕ) × EData =>
      (parOf y.1.1, y.2, y.1.1.x)) ((fparOf_polyTime hI2).prod ((snd _ _).prod (fx_polyTime hI2)))
  have htr : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData =>
      trA y.1.1.base.p (kD y.1) (gL y.1.1 * gD y.1.1) (kA y.1) (kapZN memb y.1.1 y.1.2)
        (gPG memb y.1.1) (subX y.1.1 (psiC (parOf y.1.1) y.2 y.1.1.x)))
      (encPair encIM encEData) encFVec :=
    trA_polyTime' (hp.comp (fst _ _)) (hkD.comp (fst _ _)) (hLD.comp (fst _ _))
      (hkA.comp (fst _ _)) (hZN.comp (fst _ _)) (hPG.comp (fst _ _)) (subX_polyTime' hI2 hpsi)
  have c9 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) e =>
    trA x.1.base.p (kD x) (gL x.1 * gD x.1) (kA x) (kapZN memb x.1 x.2) (gPG memb x.1)
      (subX x.1 (psiC (parOf x.1) e x.1.x))) (fgenData_polyTime hI) htr
  have c10 := zeroV_polyTime' hkD
  have c11 := trA_polyTime' hp hkD hLD hkA hZN hPG (subX_polyTime' hI (fy_polyTime hI))
  have c12 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      x.1.budget * x.1.base.Q.length * x.1.base.Q.length) encIM encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * t.2 * t.2)
      (encPair encUnary encUnary) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (x.1.budget, x.1.base.Q.length)) (hb.prod hn)
  exact c1.prod (hm.prod (hΓ.prod (c4.prod (c5.prod ((const _).prod (c7.prod (c8.prod
    (c9.prod (c10.prod (c11.prod c12))))))))))

/-- **Polynomial time of the construction** of the instance of the grade through `κ`. -/
theorem kapInst_polyTime : ComputableInPolyTime (kapInst memb) encIM QTMTInst.enc := by
  have h := qtmtOfTuple_polyTime.comp (g := kapT memb) (kapT_polyTime hmembPT)
  convert h using 1
  funext x
  exact kapInst_eq_T memb x

theorem lamT_polyTime : ComputableInPolyTime (lamT memb) encIM encQTMTT := by
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => x.1) encIM
    CohomTransInst.enc := fst _ _
  have hp := fp_polyTime hI
  have hQ := fQ_polyTime hI
  have hn := fn_polyTime hI
  have hD := fD_polyTime hI
  have hL := fL_polyTime hI
  have hm := fm_polyTime hI
  have hΓ := fΓgens_polyTime hI
  have hb := fbudget_polyTime hI
  have hC := hsC_polyTime
  have hlen : ComputableInPolyTime (fun l : List FVec => l.length) (encList encFVec) encUnary := by
    polytime
  have hs := hlen.comp hC
  have hkD : ComputableInPolyTime lD encIM encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * t.2)
      (encPair encUnary encUnary) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (gD x.1, (hsC x.1 x.2).length))
      (hD.prod hs)
  have hkA : ComputableInPolyTime lA encIM encFMat :=
    lamA_polyTime' hp hn hL hD hs hQ (dualElts_polyTime' hp hn hC)
  have hLD : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => gL x.1 * gD x.1) encIM
      encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * t.2)
      (encPair encUnary encUnary) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (gL x.1, gD x.1)) (hL.prod hD)
  have hZN := lamZN_polyTime hmembPT
  have hZP := lamZP_polyTime hmembPT
  have hPG := (gPG_polyTime hmembPT).comp hI
  have c1 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => (x.1.base.p, [0, 1]))
      encIM (encPair encUnary (encList encUnary)) := hp.prod (const _)
  have c4 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      [gD x.1, (hsC x.1 x.2).length]) encIM (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => [t.1, t.2])
      (encPair encUnary encUnary) (encList encUnary)).comp
      (g := fun x : CohomTransInst × List ℕ => (gD x.1, (hsC x.1 x.2).length))
      (hD.prod hs)
  have hrange : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      List.range x.1.base.Γgens.length) encIM (encList encUnary) :=
    (by polytime : ComputableInPolyTime (fun l : List (List ℕ) => List.range l.length)
      (encList (encList encUnary)) (encList encUnary)).comp hΓ
  have c5 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) g => lamRepsAt x.1 x.2 g)
    hrange lamRepsAt_polyTime
  have hmv : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × FVec =>
      matVecR y.1.1.base.p (lD y.1) (gL y.1.1 * gD y.1.1) (lA y.1) y.2)
      (encPair encIM encFVec) encFVec :=
    matVecR_polyTime' (hp.comp (fst _ _)) (hkD.comp (fst _ _)) (hLD.comp (fst _ _))
      (hkA.comp (fst _ _)) (snd _ _)
  have c7 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) v =>
    matVecR x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x) v) hZP hmv
  have c8 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) v =>
    matVecR x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x) v) hZN hmv
  have hI2 : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData => y.1.1)
      (encPair encIM encEData) CohomTransInst.enc := hI.comp (fst _ _)
  have hpsi : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData =>
      psiC (parOf y.1.1) y.2 y.1.1.x) (encPair encIM encEData) (encList encFVec) :=
    psiC_polyTime.comp (g := fun y : (CohomTransInst × List ℕ) × EData =>
      (parOf y.1.1, y.2, y.1.1.x)) ((fparOf_polyTime hI2).prod ((snd _ _).prod (fx_polyTime hI2)))
  have htr : ComputableInPolyTime (fun y : (CohomTransInst × List ℕ) × EData =>
      trA y.1.1.base.p (lD y.1) (gL y.1.1 * gD y.1.1) (lA y.1) (lamZN memb y.1.1 y.1.2)
        (gPG memb y.1.1) (subX y.1.1 (psiC (parOf y.1.1) y.2 y.1.1.x)))
      (encPair encIM encEData) encFVec :=
    trA_polyTime' (hp.comp (fst _ _)) (hkD.comp (fst _ _)) (hLD.comp (fst _ _))
      (hkA.comp (fst _ _)) (hZN.comp (fst _ _)) (hPG.comp (fst _ _)) (subX_polyTime' hI2 hpsi)
  have c9 := mapWithInput (f := fun (x : CohomTransInst × List ℕ) e =>
    trA x.1.base.p (lD x) (gL x.1 * gD x.1) (lA x) (lamZN memb x.1 x.2) (gPG memb x.1)
      (subX x.1 (psiC (parOf x.1) e x.1.x))) (fgenData_polyTime hI) htr
  have c10 := zeroV_polyTime' hkD
  have c11 := trA_polyTime' hp hkD hLD hkA hZN hPG (subX_polyTime' hI (fy_polyTime hI))
  have c12 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ =>
      x.1.budget * x.1.base.Q.length) encIM encUnary :=
    (by polytime : ComputableInPolyTime (fun t : ℕ × ℕ => t.1 * t.2)
      (encPair encUnary encUnary) encUnary).comp
      (g := fun x : CohomTransInst × List ℕ => (x.1.budget, x.1.base.Q.length)) (hb.prod hn)
  exact c1.prod (hm.prod (hΓ.prod (c4.prod (c5.prod ((const _).prod (c7.prod (c8.prod
    (c9.prod (c10.prod (c11.prod c12))))))))))

/-- **Polynomial time of the construction** of the instance of the grade through `λ`. -/
theorem lamInst_polyTime : ComputableInPolyTime (lamInst memb) encIM QTMTInst.enc := by
  have h := qtmtOfTuple_polyTime.comp (g := lamT memb) (lamT_polyTime hmembPT)
  convert h using 1
  funext x
  exact lamInst_eq_T memb x

end Inst

/-! ### The algorithmic sub-steps -/

/-- **The grade through `κ`**, in the standard form of an algorithmic statement (`group:degree-two`): the statement of `CohomAlg4.kapInst_exists`, with the
straight-line programs of `Cited.sims71_membership`. -/
theorem kapInst_exists' : ∃ inst : CohomTransInst × List ℕ → QTMTInst,
    ComputableInPolyTime inst encIM QTMTInst.enc ∧
    ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      CharL I.base.Q M → Full I M false →
      ThreeTensor.def_QTMT_deg3 (inst (I, M)) ∧
        ∀ out, (inst (I, M)).SpecFp out → LSpec I M true out := by
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  exact ⟨kapInst memb, kapInst_polyTime hmembPT,
    fun I M hI hj _ htriv hM hfull => kapInst_correct hmemb hI hj htriv hM hfull⟩

/-- **The grade through `λ`**, in the standard form of an algorithmic statement (`group:degree-two`): the statement of `CohomAlg4.lamInst_exists`, with the
straight-line programs of `Cited.sims71_membership`. -/
theorem lamInst_exists' : ∃ inst : CohomTransInst × List ℕ → QTMTInst,
    ComputableInPolyTime inst encIM QTMTInst.enc ∧
    ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      CharL I.base.Q M → Full I M true →
      ThreeTensor.def_QTMT_deg3 (inst (I, M)) ∧
        ∀ out, (inst (I, M)).SpecFp out → LSpec I (nextL I.base.Q I.base.p M) false out := by
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  exact ⟨lamInst memb, lamInst_polyTime hmembPT,
    fun I M hI hj _ htriv hM hfull => lamInst_correct hmemb hI hj htriv hM hfull⟩

end GroupIso.GroupIsoSec.CohomAlg6
