import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Defs
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Degree one with trivial coefficients: polynomial time

The construction of the degree-3 instance (`H1Triv.inst`, `group:h1-transport`) runs in
polynomial time. Every helper is certified by the `polytime` tactic, with a composed `@[fun_prop]`
form; the instance is built on the tuple forms of the two instance types.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

section Helpers

variable {γ : Type} {enc : γ ↪ List Bool}

theorem homRow_polyTime : ComputableInPolyTime (fun x : ℕ × CayleyTable × ℕ => homRow x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encTable encUnary)) encFVec := by
  unfold homRow
  polytime

theorem homEqs_polyTime : ComputableInPolyTime (fun x : ℕ × CayleyTable => homEqs x.1 x.2)
    (encPair encUnary encTable) encFMat := by
  have := homRow_polyTime
  unfold homEqs
  polytime

theorem homBasis_polyTime : ComputableInPolyTime (fun x : ℕ × CayleyTable => homBasis x.1 x.2)
    (encPair encUnary encTable) (encList encFVec) := by
  have := homEqs_polyTime
  have := FpLA.kernel_polyTime
  unfold homBasis
  polytime

@[fun_prop]
theorem homBasis_polyTime' {p : γ → ℕ} {Q : γ → CayleyTable}
    (hp : ComputableInPolyTime p enc encUnary) (hQ : ComputableInPolyTime Q enc encTable) :
    ComputableInPolyTime (fun x => homBasis (p x) (Q x)) enc (encList encFVec) :=
  homBasis_polyTime.comp (g := fun x => (p x, Q x)) (hp.prod hQ)

theorem dualElt_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × ℕ => dualElt x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encUnary))) encUnary := by
  unfold dualElt hval
  polytime

theorem dualElts_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => dualElts x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encUnary) := by
  have := dualElt_polyTime
  unfold dualElts
  polytime

@[fun_prop]
theorem dualElts_polyTime' {p n : γ → ℕ} {hs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hhs : ComputableInPolyTime hs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => dualElts (p x) (n x) (hs x)) enc (encList encUnary) :=
  dualElts_polyTime.comp (g := fun x => (p x, n x, hs x)) (hp.prod (hn.prod hhs))

theorem lam_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List ℕ × List FVec => lam x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encUnary)
      (encList encFVec))))) encFVec := by
  unfold lam
  polytime

@[fun_prop]
theorem lam_polyTime' {p D r : γ → ℕ} {ss : γ → List ℕ} {f : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hss : ComputableInPolyTime ss enc (encList encUnary))
    (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun x => lam (p x) (D x) (r x) (ss x) (f x)) enc encFVec :=
  lam_polyTime.comp (g := fun x => (p x, D x, r x, ss x, f x)) (hp.prod (hD.prod (hr.prod (hss.prod hf))))

theorem pbTensor_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec => pbTensor x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFVec)))) (encList encFVec) := by
  unfold pbTensor
  polytime

@[fun_prop]
theorem pbTensor_polyTime' {p D r : γ → ℕ} {PB : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hPB : ComputableInPolyTime PB enc (encList encFVec)) :
    ComputableInPolyTime (fun x => pbTensor (p x) (D x) (r x) (PB x)) enc (encList encFVec) :=
  pbTensor_polyTime.comp (g := fun x => (p x, D x, r x, PB x)) (hp.prod (hD.prod (hr.prod hPB)))

theorem repV_polyTime : ComputableInPolyTime
    (fun x : ℕ × List FVec × List ℕ × List ℕ => repV x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encFVec) (encPair (encList encUnary) (encList encUnary))))
    encFMat := by
  unfold repV hval
  polytime

@[fun_prop]
theorem repV_polyTime' {p : γ → ℕ} {hs : γ → List FVec} {ss βl : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hhs : ComputableInPolyTime hs enc (encList encFVec))
    (hss : ComputableInPolyTime ss enc (encList encUnary))
    (hβ : ComputableInPolyTime βl enc (encList encUnary)) :
    ComputableInPolyTime (fun x => repV (p x) (hs x) (ss x) (βl x)) enc encFMat :=
  repV_polyTime.comp (g := fun x => (p x, hs x, ss x, βl x)) (hp.prod (hhs.prod (hss.prod hβ)))

theorem normMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat => normMat x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold normMat
  polytime

@[fun_prop]
theorem normMat_polyTime' {p d : γ → ℕ} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => normMat (p x) (d x) (A x)) enc encFMat :=
  normMat_polyTime.comp (g := fun x => (p x, d x, A x)) (hp.prod (hd.prod hA))

theorem idMat_polyTime : ComputableInPolyTime idMat encUnary encFMat := by
  unfold idMat
  polytime

@[fun_prop]
theorem idMat_polyTime' {d : γ → ℕ} (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => idMat (d x)) enc encFMat :=
  idMat_polyTime.comp hd

theorem matAt_polyTime : ComputableInPolyTime
    (fun x : List (List FMat) × ℕ × ℕ => matAt x.1 x.2.1 x.2.2)
    (encPair (encList (encList encFMat)) (encPair encUnary encUnary)) encFMat :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []) (by polytime) []

@[fun_prop]
theorem matAt_polyTime' {L : γ → List (List FMat)} {g k : γ → ℕ}
    (hL : ComputableInPolyTime L enc (encList (encList encFMat)))
    (hg : ComputableInPolyTime g enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => matAt (L x) (g x) (k x)) enc encFMat :=
  matAt_polyTime.comp (g := fun x => (L x, g x, k x)) (hL.prod (hg.prod hk))

theorem repsAt_polyTime : ComputableInPolyTime
    (fun x : ℕ × CayleyTable × List ℕ × List (List FMat) × List (List ℕ) × ℕ =>
      H1Triv.repsAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encTable (encPair (encList encUnary)
      (encPair (encList (encList encFMat)) (encPair (encList (encList encUnary)) encUnary)))))
    (encList encFMat) := by
  unfold H1Triv.repsAt
  polytime

@[fun_prop]
theorem repsAt_polyTime' {p g : γ → ℕ} {Q : γ → CayleyTable} {dims : γ → List ℕ}
    {alphaΓ : γ → List (List FMat)} {βgens : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p enc encUnary) (hQ : ComputableInPolyTime Q enc encTable)
    (hdims : ComputableInPolyTime dims enc (encList encUnary))
    (hα : ComputableInPolyTime alphaΓ enc (encList (encList encFMat)))
    (hβ : ComputableInPolyTime βgens enc (encList (encList encUnary)))
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => H1Triv.repsAt (p x) (Q x) (dims x) (alphaΓ x) (βgens x) (g x))
      enc (encList encFMat) :=
  repsAt_polyTime.comp (g := fun x => (p x, Q x, dims x, alphaΓ x, βgens x, g x))
    (hp.prod (hQ.prod (hdims.prod (hα.prod (hβ.prod hg)))))

theorem lamQ_polyTime : ComputableInPolyTime
    (fun x : ℕ × CayleyTable × ℕ × List FVec => H1Triv.lamQ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encTable (encPair encUnary (encList encFVec)))) encFVec := by
  unfold H1Triv.lamQ
  polytime

@[fun_prop]
theorem lamQ_polyTime' {p D : γ → ℕ} {Q : γ → CayleyTable} {f : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hQ : ComputableInPolyTime Q enc encTable)
    (hD : ComputableInPolyTime D enc encUnary) (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun x => H1Triv.lamQ (p x) (Q x) (D x) (f x)) enc encFVec :=
  lamQ_polyTime.comp (g := fun x => (p x, Q x, D x, f x)) (hp.prod (hQ.prod (hD.prod hf)))

theorem dimZ_polyTime : ComputableInPolyTime H1Triv.dimZ (encList encFVec) encUnary := by
  have h1 : ComputableInPolyTime (fun x : FVec => x.length) encFVec encUnary := by polytime
  have h2 : ComputableInPolyTime (fun x : List FVec => (x.getD 0 [])) (encList encFVec) encFVec := by
    polytime
  exact h1.comp h2

@[fun_prop]
theorem dimZ_polyTime' {x : γ → List FVec} (hx : ComputableInPolyTime x enc (encList encFVec)) :
    ComputableInPolyTime (fun a => H1Triv.dimZ (x a)) enc encUnary :=
  dimZ_polyTime.comp hx

theorem appendShapeT_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List (ℕ × Bool × ℕ)) => H1Triv.appendShapeT x.1 x.2)
    (encPair encUnary (encList (encList (encPair encUnary (encPair encBool encUnary)))))
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  unfold H1Triv.appendShapeT
  polytime

@[fun_prop]
theorem appendShapeT_polyTime' {s : γ → ℕ} {Z : γ → List (List (ℕ × Bool × ℕ))}
    (hs : ComputableInPolyTime s enc encUnary)
    (hZ : ComputableInPolyTime Z enc (encList (encList (encPair encUnary (encPair encBool encUnary))))) :
    ComputableInPolyTime (fun x => H1Triv.appendShapeT (s x) (Z x)) enc
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
  appendShapeT_polyTime.comp (g := fun x => (s x, Z x)) (hs.prod hZ)

end Helpers

end GroupIso.GroupIsoSec.CohomAlg

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- The encoding of the tuple form of `CohomTransInst`. -/
abbrev encCohomT : CohomTransInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))))))
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList (encList QTMTInst.encFVec))
              (encPair (encList (encList QTMTInst.encFVec))
                (encPair (encList (encList QTMTInst.encFVec))
                  (encPair (encList QTMTInst.encFVec)
                    (encPair (encList QTMTInst.encFVec) encUnary))))))))))))

/-- The encoding of the tuple form of `QTMTInst`. -/
abbrev encQTMTT : QTMTInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList QTMTInst.encFVec)
              (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec encUnary))))))))))

theorem cohomTuple_polyTime :
    ComputableInPolyTime CohomTransInst.equivTuple CohomTransInst.enc encCohomT :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem qtmtOfTuple_polyTime :
    ComputableInPolyTime QTMTInst.equivTuple.symm encQTMTT QTMTInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem instT_polyTime : ComputableInPolyTime H1Triv.instT encCohomT encQTMTT := by
  unfold H1Triv.instT
  polytime

/-- **Polynomial time of the construction** of the degree-3 instance. -/
theorem inst_polyTime : ComputableInPolyTime H1Triv.inst CohomTransInst.enc QTMTInst.enc :=
  qtmtOfTuple_polyTime.comp (instT_polyTime.comp cohomTuple_polyTime)

end GroupIso.GroupIsoSec.CohomAlg
