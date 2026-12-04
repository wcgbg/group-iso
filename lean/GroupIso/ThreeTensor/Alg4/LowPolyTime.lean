import GroupIso.ThreeTensor.Alg4.LowDefs

/-!
# The construction of `cubic:low-presentation` runs in polynomial time

`tensor:cubic-targets-semisimple-comparison` ("All spaces have polynomial dimension"). Every list built by `lowAlg`
(`LowDefs.lean`) is a map over a range of unary length: the dimension `s = w2Dim` of `W₂` is
`1 + 2S + 4S²` for the total dimension `S` of the natural modules (computed as a length,
`natSum`), the algebra has at most `(s + D)²` basis vectors (`envBasis_polyTime`), and the linear
algebra is `FpLA` (`spanBasis`, `solve`, `kernel`). The certificates are by the `polytime` tactic,
with `fun_prop` forms of the building blocks.

* `lowGensT`: the generator blocks as a function of a tuple, `lowGensT_polyTime`;
* `lowStage`: the last stage from `(p, n, s, D, AB, U, P)`, `lowStage_polyTime`;
* `lowParams`: those parameters from the input, `lowParams_polyTime`;
* `lowAlg_polyTime`: `lowAlg = lowStage ∘ lowParams` (`lowAlg_eq`).
-/

namespace GroupIso.ThreeTensor.Alg4

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3

theorem blockP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FMat => blockP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))) encFMat := by
  unfold blockP
  polytime

theorem facsT_polyTime : ComputableInPolyTime facsT encUnary
    (encList (encPair encUnary (encPair encBool encUnary))) := by
  unfold facsT
  polytime

theorem w2T_polyTime : ComputableInPolyTime w2T encUnary encShapeT := by
  have h := facsT_polyTime
  unfold w2T
  polytime

theorem natSum_polyTime : ComputableInPolyTime natSum (encList encUnary) encUnary := by
  have h : ComputableInPolyTime (fun l : List ℕ => l.flatMap List.range) (encList encUnary)
      (encList encUnary) := by polytime
  exact (length_list encUnary).comp h

theorem lamM_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × List FVec => lamM x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFMat := by
  unfold lamM
  polytime

theorem botVec_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => botVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold botVec
  polytime

@[fun_prop]
theorem botVec_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p s D : γ → ℕ} {a : γ → FMat}
    {u : γ → FVec} (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (ha : ComputableInPolyTime a enc encFMat) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun x => botVec (p x) (s x) (D x) (a x) (u x)) enc encFVec :=
  botVec_polyTime.comp (g := fun x => (p x, s x, D x, a x, u x))
    (hp.prod (hs.prod (hD.prod (ha.prod hu))))

theorem cvecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FVec => cvecs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFVec))))) (encList encFVec) := by
  unfold cvecs
  polytime

theorem qMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec => qMat x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encFVec)))) encFMat := by
  unfold qMat
  polytime

theorem kerS_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec => kerS x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encFVec))))
      (encList encFVec) := by
  have h1 := qMat_polyTime
  have h2 := FpLA.kernel_polyTime
  unfold kerS
  polytime

theorem iotaRows_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => iotaRows x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encFMat := by
  unfold iotaRows iotaE
  polytime

theorem rmvP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => rmvP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold rmvP
  polytime

theorem thetaM_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × FMat => thetaM x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encFMat)))) encFMat := by
  unfold thetaM thetaE
  polytime

theorem shapeW_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => shapeW x.1 x.2)
    (encPair encUnary encUnary) encShapeT := by
  have h := w2T_polyTime
  unfold shapeW
  polytime

theorem w2Dim_polyTime : ComputableInPolyTime w2Dim (encList encUnary) encUnary := by
  have h := natSum_polyTime
  unfold w2Dim
  polytime

section FunProp

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem iotaRows_polyTime' {p s r : γ → ℕ} {AB : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hAB : ComputableInPolyTime AB enc (encList encFMat)) :
    ComputableInPolyTime (fun x => iotaRows (p x) (s x) (r x) (AB x)) enc encFMat :=
  iotaRows_polyTime.comp (g := fun x => (p x, s x, r x, AB x)) (hp.prod (hs.prod (hr.prod hAB)))

@[fun_prop]
theorem rmvP_polyTime' {p R C : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hR : ComputableInPolyTime R enc encUnary)
    (hC : ComputableInPolyTime C enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => rmvP (p x) (R x) (C x) (A x) (v x)) enc encFVec :=
  rmvP_polyTime.comp (g := fun x => (p x, R x, C x, A x, v x))
    (hp.prod (hR.prod (hC.prod (hA.prod hv))))

@[fun_prop]
theorem blockP_polyTime' {p a b : γ → ℕ} {X Y : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hX : ComputableInPolyTime X enc encFMat)
    (hY : ComputableInPolyTime Y enc encFMat) :
    ComputableInPolyTime (fun x => blockP (p x) (a x) (b x) (X x) (Y x)) enc encFMat :=
  blockP_polyTime.comp (g := fun x => (p x, a x, b x, X x, Y x))
    (hp.prod (ha.prod (hb.prod (hX.prod hY))))

@[fun_prop]
theorem w2T_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => w2T (n x)) enc encShapeT :=
  w2T_polyTime.comp hn

theorem lMat_polyTime : ComputableInPolyTime (fun x : APar × RData => lMat x.1 x.2)
    (encPair encAPar encRData) encFMat := by
  unfold lMat
  polytime

@[fun_prop]
theorem lMat_polyTime' {par : γ → APar} {a : γ → RData}
    (hpar : ComputableInPolyTime par enc encAPar) (ha : ComputableInPolyTime a enc encRData) :
    ComputableInPolyTime (fun x => lMat (par x) (a x)) enc encFMat :=
  lMat_polyTime.comp (g := fun x => (par x, a x)) (hpar.prod ha)

theorem rdGen_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List FMat) × ℕ => rdGen x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat)) encUnary)))
    encRData := by
  unfold rdGen genMatQ
  polytime

@[fun_prop]
theorem rdGen_polyTime' {p : γ → ℕ} {dims : γ → List ℕ} {reps : γ → List (List FMat)} {j : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hr : ComputableInPolyTime reps enc (encList (encList encFMat)))
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => rdGen (p x) (dims x) (reps x) (j x)) enc encRData :=
  rdGen_polyTime.comp (g := fun x => (p x, dims x, reps x, j x)) (hp.prod (hd.prod (hr.prod hj)))

end FunProp

theorem nVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => nVecs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) (encList encFVec) := by
  unfold nVecs
  polytime

theorem pVecs_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat × List FVec => pVecs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encList encFVec))))) (encList encFVec) := by
  unfold pVecs
  polytime

/-- The generator blocks, from `(p, natDims, natReps, s, D, aparOf base, reps, |gens|)`. -/
def lowGensT (q : ℕ × List ℕ × List (List FMat) × ℕ × ℕ × APar × List (List FMat) × ℕ) :
    List FMat :=
  (List.range q.2.2.2.2.2.2.2).map fun j => blockP q.1 q.2.2.2.1 q.2.2.2.2.1
    (lMat (q.1, q.2.1, q.2.2.2.1, w2T q.2.1.length) (rdGen q.1 q.2.1 q.2.2.1 j))
    (lMat q.2.2.2.2.2.1 (rdGen q.1 q.2.2.2.2.2.1.2.1 q.2.2.2.2.2.2.1 j))

theorem lowGensT_polyTime : ComputableInPolyTime lowGensT
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
      (encPair encUnary (encPair encUnary (encPair encAPar (encPair (encList (encList encFMat))
        encUnary))))))) (encList encFMat) := by
  unfold lowGensT
  polytime

section FunProp2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shapeW_polyTime' {n c : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => shapeW (n x) (c x)) enc encShapeT :=
  shapeW_polyTime.comp (g := fun x => (n x, c x)) (hn.prod hc)

@[fun_prop]
theorem nVecs_polyTime' {p s r : γ → ℕ} {AB : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hAB : ComputableInPolyTime AB enc (encList encFMat)) :
    ComputableInPolyTime (fun x => nVecs (p x) (s x) (r x) (AB x)) enc (encList encFVec) :=
  nVecs_polyTime.comp (g := fun x => (p x, s x, r x, AB x)) (hp.prod (hs.prod (hr.prod hAB)))

@[fun_prop]
theorem pVecs_polyTime' {p s r : γ → ℕ} {AB : γ → List FMat} {KS : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hAB : ComputableInPolyTime AB enc (encList encFMat))
    (hKS : ComputableInPolyTime KS enc (encList encFVec)) :
    ComputableInPolyTime (fun x => pVecs (p x) (s x) (r x) (AB x) (KS x)) enc (encList encFVec) :=
  pVecs_polyTime.comp (g := fun x => (p x, s x, r x, AB x, KS x))
    (hp.prod (hs.prod (hr.prod (hAB.prod hKS))))

@[fun_prop]
theorem kerS_polyTime' {p D : γ → ℕ} {Pl CV : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hPl : ComputableInPolyTime Pl enc (encList encFVec))
    (hCV : ComputableInPolyTime CV enc (encList encFVec)) :
    ComputableInPolyTime (fun x => kerS (p x) (D x) (Pl x) (CV x)) enc (encList encFVec) :=
  kerS_polyTime.comp (g := fun x => (p x, D x, Pl x, CV x)) (hp.prod (hD.prod (hPl.prod hCV)))

@[fun_prop]
theorem cvecs_polyTime' {p s D : γ → ℕ} {AB : γ → List FMat} {U : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hAB : ComputableInPolyTime AB enc (encList encFMat))
    (hU : ComputableInPolyTime U enc (encList encFVec)) :
    ComputableInPolyTime (fun x => cvecs (p x) (s x) (D x) (AB x) (U x)) enc (encList encFVec) :=
  cvecs_polyTime.comp (g := fun x => (p x, s x, D x, AB x, U x))
    (hp.prod (hs.prod (hD.prod (hAB.prod hU))))

@[fun_prop]
theorem thetaM_polyTime' {p s r D : γ → ℕ} {L : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hL : ComputableInPolyTime L enc encFMat) :
    ComputableInPolyTime (fun x => thetaM (p x) (s x) (r x) (D x) (L x)) enc encFMat :=
  thetaM_polyTime.comp (g := fun x => (p x, s x, r x, D x, L x))
    (hp.prod (hs.prod (hr.prod (hD.prod hL))))

@[fun_prop]
theorem lamM_polyTime' {p D : γ → ℕ} {U : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hU : ComputableInPolyTime U enc (encList encFVec)) :
    ComputableInPolyTime (fun x => lamM (p x) (D x) (U x)) enc encFMat :=
  lamM_polyTime.comp (g := fun x => (p x, D x, U x)) (hp.prod (hD.prod hU))

end FunProp2

/-- The parameters `(p, n, s, D, AB, U, P)` of the last stage. -/
abbrev LowParT : Type := ℕ × ℕ × ℕ × ℕ × List FMat × List FVec × List FVec

/-- The encoding of the parameters of the last stage. -/
abbrev encLowParT : LowParT ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
    (encPair (encList encFVec) (encList encFVec))))))

/-- The last stage of `lowAlg`, from `(p, n, s, D, AB, U, P)`. -/
def lowStage (t : LowParT) : PresOut :=
  (shapeW t.2.1 (t.2.2.2.2.2.1.length * t.2.2.1),
    nVecs t.1 t.2.2.1 t.2.2.2.2.2.1.length t.2.2.2.2.1,
    pVecs t.1 t.2.2.1 t.2.2.2.2.2.1.length t.2.2.2.2.1
      (kerS t.1 t.2.2.2.1 t.2.2.2.2.2.2 (cvecs t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1)),
    thetaM t.1 t.2.2.1 t.2.2.2.2.2.1.length t.2.2.2.1 (lamM t.1 t.2.2.2.1 t.2.2.2.2.2.1))

theorem lowStage_polyTime : ComputableInPolyTime lowStage encLowParT encPresOut := by
  unfold lowStage
  polytime

/-- The parameters of the last stage, from the input. -/
def lowParams (z : HeadInst × List FVec) : LowParT :=
  (z.1.p, z.1.natDims.length, w2Dim z.1.natDims, z.1.base.x.length,
    envBasis z.1.p (w2Dim z.1.natDims + z.1.base.x.length)
      (lowGensT (z.1.p, z.1.natDims, z.1.natReps, w2Dim z.1.natDims, z.1.base.x.length,
        aparOf z.1.base, z.1.base.reps, z.1.base.gens.length)),
    FpLA.spanBasis z.1.p z.1.base.x.length z.2, z.1.base.P)

theorem lowAlg_eq (z : HeadInst × List FVec) : lowAlg z = lowStage (lowParams z) := rfl

theorem lowParams_polyTime : ComputableInPolyTime lowParams
    (encPair HeadInst.enc (encList encFVec)) encLowParT := by
  let E := encPair HeadInst.enc (encList encFVec)
  have hb : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.base) E QTMTInst.enc :=
    headBase_polyTime.comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : HeadInst × List FVec => QTMTInst.equivTuple z.1.base) E
      encQT := qtup_polyTime.comp hb
  have hp : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.p) E encUnary :=
    qp_polyTime.comp hb
  have htr : ComputableInPolyTime (fun z : HeadInst × List FVec => HeadInst.equivTriple z.1) E
      (encPair QTMTInst.enc (encPair (encList encUnary) (encList (encList QTMTInst.encFMat)))) :=
    headTriple_polyTime.comp (fst _ _)
  have hnd : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.natDims) E
      (encList encUnary) := (fst _ _).comp ((snd _ _).comp htr)
  have hnr : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.natReps) E
      (encList (encList encFMat)) := (snd _ _).comp ((snd _ _).comp htr)
  have hn : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.natDims.length) E
      encUnary := (length_list _).comp hnd
  have hs : ComputableInPolyTime (fun z : HeadInst × List FVec => w2Dim z.1.natDims) E encUnary :=
    w2Dim_polyTime.comp hnd
  have hD : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.base.x.length) E encUnary :=
    (length_list _).comp (qx_polyTime.comp hb)
  have hgl : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.base.gens.length) E
      encUnary := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.1.length) encQT encUnary := by
      polytime
    exact h.comp ht
  have hreps : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.base.reps) E
      (encList (encList encFMat)) := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.1) encQT
        (encList (encList encFMat)) := by
      polytime
    exact h.comp ht
  have hP : ComputableInPolyTime (fun z : HeadInst × List FVec => z.1.base.P) E
      (encList encFVec) := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.1) encQT
        (encList encFVec) := by
      polytime
    exact h.comp ht
  have hapar : ComputableInPolyTime (fun z : HeadInst × List FVec => aparOf z.1.base) E encAPar :=
    aparOf_polyTime.comp hb
  have hadd : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) (encPair encUnary encUnary)
      encUnary := by polytime
  have hsD : ComputableInPolyTime (fun z : HeadInst × List FVec =>
      w2Dim z.1.natDims + z.1.base.x.length) E encUnary :=
    hadd.comp (g := fun z : HeadInst × List FVec => (w2Dim z.1.natDims, z.1.base.x.length))
      (hs.prod hD)
  have hgens : ComputableInPolyTime (fun z : HeadInst × List FVec =>
      lowGensT (z.1.p, z.1.natDims, z.1.natReps, w2Dim z.1.natDims, z.1.base.x.length,
        aparOf z.1.base, z.1.base.reps, z.1.base.gens.length)) E (encList encFMat) :=
    lowGensT_polyTime.comp (g := fun z : HeadInst × List FVec =>
      (z.1.p, z.1.natDims, z.1.natReps, w2Dim z.1.natDims, z.1.base.x.length,
        aparOf z.1.base, z.1.base.reps, z.1.base.gens.length))
      (hp.prod (hnd.prod (hnr.prod (hs.prod (hD.prod (hapar.prod (hreps.prod hgl)))))))
  have hAB := envBasis_polyTime.comp (g := fun z : HeadInst × List FVec =>
      (z.1.p, w2Dim z.1.natDims + z.1.base.x.length,
        lowGensT (z.1.p, z.1.natDims, z.1.natReps, w2Dim z.1.natDims, z.1.base.x.length,
          aparOf z.1.base, z.1.base.reps, z.1.base.gens.length)))
    (hp.prod (hsD.prod hgens))
  have hU := FpLA.spanBasis_polyTime.comp (g := fun z : HeadInst × List FVec =>
      (z.1.p, z.1.base.x.length, z.2)) (hp.prod (hD.prod (snd _ _)))
  exact hp.prod (hn.prod (hs.prod (hD.prod (hAB.prod (hU.prod hP)))))

/-- **The construction of `cubic:low-presentation` runs in polynomial time.** -/
theorem lowAlg_polyTime : ComputableInPolyTime lowAlg
    (encPair HeadInst.enc (encList QTMTInst.encFVec)) encPresOut := by
  have h := lowStage_polyTime.comp lowParams_polyTime
  convert h using 1
  funext z
  exact lowAlg_eq z

end GroupIso.ThreeTensor.Alg4
