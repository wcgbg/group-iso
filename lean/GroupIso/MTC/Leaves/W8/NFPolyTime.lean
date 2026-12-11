import GroupIso.MTC.Leaves.W8.NFAlg
import GroupIso.MTC.Leaves.W8.ListFormPolyTime
import GroupIso.MTC.Alg.Deg1PolyTime

/-!
# Normal forms of `σt`-symmetric matrices: polynomial time of the routines

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`): the list routines of `NFAlg.lean` (the
elementary matrices, the inverse square root by `f - 1` squarings, the Gram matrix, the index
searches and the moves) run in polynomial time.
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA

/-! ### Elementary matrices and vectors -/

theorem swL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ => swL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encUnary)) QTMTInst.encFMat := by
  unfold swL swapN
  polytime

theorem dgL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FElt => dgL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encFElt)) QTMTInst.encFMat := by
  unfold dgL
  polytime

theorem elL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FVec => elL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold elL
  polytime

theorem vecL_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat => vecL z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat))) QTMTInst.encFVec := by
  unfold vecL
  polytime

theorem unitVL_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FElt => unitVL z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encFElt)) QTMTInst.encFVec := by
  unfold unitVL
  polytime

theorem thetaL_polyTime : ComputableInPolyTime thetaL encUnary encFElt := by
  unfold thetaL
  polytime

/-! ### The inverse square root -/

/-- `isqStep` with the field as an argument. -/
def isqStepP (par : ℕ × List ℕ) (st : FElt × FElt) (s : ℕ) : FElt × FElt :=
  isqStep ⟨par.1, par.2⟩ st s

theorem isqStepP_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ) × FElt × FElt) × ℕ => isqStepP q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encList encUnary)) (encPair encFElt encFElt)) encUnary)
    (encPair encFElt encFElt) := by
  unfold isqStepP isqStep
  polytime

theorem isqE_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × FElt => isqE ⟨z.1.1, z.1.2⟩ z.2)
    (encPair (encPair encUnary (encList encUnary)) encFElt) encFElt := by
  let enc := encPair (encPair encUnary (encList encUnary)) encFElt
  have hpar : ComputableInPolyTime (fun z : (ℕ × List ℕ) × FElt => z.1) enc
      (encPair encUnary (encList encUnary)) := ComputableInPolyTime.fst _ _
  have hlist : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × FElt => List.range (FieldPres.deg ⟨z.1.1, z.1.2⟩ - 1)) enc
      (encList encUnary) := by
    unfold FieldPres.deg
    polytime
  have hinit : ComputableInPolyTime
      (fun z : (ℕ × List ℕ) × FElt => (rd ⟨z.1.1, z.1.2⟩ [1], rd ⟨z.1.1, z.1.2⟩ z.2))
      enc (encPair encFElt encFElt) := by
    polytime
  have hgrowth : PolyBounded (fun z : (ℕ × List ℕ) × FElt => (enc z).length)
      (fun z => 3 * ((z.1.2.length - 1) * (2 * z.1.1 + 1)) + 1) := by
    have h1 : ComputableInPolyTime (fun z : (ℕ × List ℕ) × FElt =>
        3 * ((z.1.2.length - 1) * (2 * z.1.1 + 1)) + 1) enc encUnary := by
      polytime
    exact h1.polyBounded
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encFElt encFElt) (encP := encPair encUnary (encList encUnary)) hpar hlist
    hinit isqStepP_polyTime hgrowth fun z state s _ => by
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [length_encPair]
      have h1 := length_encFElt_mulE ⟨z.1.1, z.1.2⟩ state.1 state.2
      have h2 := length_encFElt_mulE ⟨z.1.1, z.1.2⟩ state.2 state.2
      simp only [isqStepP, isqStep]
      dsimp only at h1 h2
      omega
  exact (ComputableInPolyTime.fst _ _).comp hfold

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem swL_polyTime' {r a b : γ → ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => swL (r c) (a c) (b c)) enc QTMTInst.encFMat :=
  swL_polyTime.comp (g := fun c => (r c, a c, b c)) (hr.prod (ha.prod hb))

@[fun_prop]
theorem dgL_polyTime' {r a : γ → ℕ} {e : γ → FElt} (hr : ComputableInPolyTime r enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => dgL (r c) (a c) (e c)) enc QTMTInst.encFMat :=
  dgL_polyTime.comp (g := fun c => (r c, a c, e c)) (hr.prod (ha.prod he))

@[fun_prop]
theorem elL_polyTime' {r a : γ → ℕ} {v : γ → FVec} (hr : ComputableInPolyTime r enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hv : ComputableInPolyTime v enc QTMTInst.encFVec) :
    ComputableInPolyTime (fun c => elL (r c) (a c) (v c)) enc QTMTInst.encFMat :=
  elL_polyTime.comp (g := fun c => (r c, a c, v c)) (hr.prod (ha.prod hv))

@[fun_prop]
theorem vecL_polyTime' {r ri lim : γ → ℕ} {G : γ → FMat} (hr : ComputableInPolyTime r enc encUnary)
    (hri : ComputableInPolyTime ri enc encUnary) (hlim : ComputableInPolyTime lim enc encUnary)
    (hG : ComputableInPolyTime G enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => vecL (r c) (ri c) (lim c) (G c)) enc QTMTInst.encFVec :=
  vecL_polyTime.comp (g := fun c => (r c, ri c, lim c, G c)) (hr.prod (hri.prod (hlim.prod hG)))

@[fun_prop]
theorem unitVL_polyTime' {r b : γ → ℕ} {e : γ → FElt} (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => unitVL (r c) (b c) (e c)) enc QTMTInst.encFVec :=
  unitVL_polyTime.comp (g := fun c => (r c, b c, e c)) (hr.prod (hb.prod he))

@[fun_prop]
theorem thetaL_polyTime' {l : γ → ℕ} (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun c => thetaL (l c)) enc encFElt :=
  thetaL_polyTime.comp hl

@[fun_prop]
theorem isqE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => isqE ⟨p c, poly c⟩ (e c)) enc encFElt :=
  isqE_polyTime.comp (g := fun c => ((p c, poly c), e c)) ((hp.prod hpoly).prod he)

@[fun_prop]
theorem invE_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => invE ⟨p c, poly c⟩ (e c)) enc encFElt := by
  unfold invE
  exact mulE_polyTime' hp hpoly (isqE_polyTime' hp hpoly he) (isqE_polyTime' hp hpoly he)

@[fun_prop]
theorem nzL_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {e : γ → FElt}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc encFElt) :
    ComputableInPolyTime (fun c => nzL ⟨p c, poly c⟩ (e c)) enc encBool := by
  unfold nzL
  exact ComputableInPolyTime.bool_not.comp (eqE_polyTime' hp hpoly he (const []))

end Compositional

/-! ### The Gram matrix and the moves -/

section Moves

variable {γ : Type} {enc : γ ↪ List Bool} {X : γ → HermInst}
  (hX : ComputableInPolyTime X enc HermInst.enc)
include hX

theorem sigN_polyTime : ComputableInPolyTime (fun c => sigN (X c)) enc QTMTInst.encFVec := by
  unfold sigN HermInst.F
  have hz : ComputableInPolyTime (fun w : γ × FElt => w.1) (encPair enc encFElt) enc :=
    ComputableInPolyTime.fst _ _
  exact mapWithInput (hsig_polyTime hX) (rd_polyTime' ((hp_polyTime hX).comp hz)
    ((hpoly_polyTime hX).comp hz) (ComputableInPolyTime.snd _ _))

theorem gramL_polyTime {P : γ → FMat} (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => gramL (X c) (P c)) enc QTMTInst.encFMat := by
  unfold gramL HermInst.F
  have hp := hp_polyTime hX
  have hpoly := hpoly_polyTime hX
  have hr := hr_polyTime hX
  exact matMul_polyTime' hp hpoly hr (matMul_polyTime' hp hpoly hr
    (conjTL_polyTime' hp hpoly hr (sigN_polyTime hX) hP) (hB_polyTime hX)) hP

theorem mvL_polyTime {P E : γ → FMat} (hP : ComputableInPolyTime P enc QTMTInst.encFMat)
    (hE : ComputableInPolyTime E enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => mvL (X c) (P c) (E c)) enc QTMTInst.encFMat := by
  unfold mvL HermInst.F
  exact matMul_polyTime' (hp_polyTime hX) (hpoly_polyTime hX) (hr_polyTime hX) hP hE

theorem swMove_polyTime {a b : γ → ℕ} {P : γ → FMat} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => swMove (X c) (a c) (b c) (P c)) enc QTMTInst.encFMat :=
  mvL_polyTime hX hP (swL_polyTime' (hr_polyTime hX) ha hb)

theorem scMove_polyTime {a : γ → ℕ} {e : γ → FElt} {P : γ → FMat}
    (ha : ComputableInPolyTime a enc encUnary) (he : ComputableInPolyTime e enc encFElt)
    (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => scMove (X c) (a c) (e c) (P c)) enc QTMTInst.encFMat :=
  mvL_polyTime hX hP (dgL_polyTime' (hr_polyTime hX) ha he)

theorem elimL_polyTime {a ri lim : γ → ℕ} {P : γ → FMat}
    (ha : ComputableInPolyTime a enc encUnary) (hri : ComputableInPolyTime ri enc encUnary)
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => elimL (X c) (a c) (ri c) (lim c) (P c)) enc
      QTMTInst.encFMat :=
  mvL_polyTime hX hP (elL_polyTime' (hr_polyTime hX) ha
    (vecL_polyTime' (hr_polyTime hX) hri hlim (gramL_polyTime hX hP)))

theorem tvL_polyTime {a b : γ → ℕ} {e : γ → FElt} {P : γ → FMat}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (he : ComputableInPolyTime e enc encFElt) (hP : ComputableInPolyTime P enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun c => tvL (X c) (a c) (b c) (e c) (P c)) enc QTMTInst.encFMat :=
  mvL_polyTime hX hP (elL_polyTime' (hr_polyTime hX) ha (unitVL_polyTime' (hr_polyTime hX) hb he))

end Moves

end GroupIso.W8MTC
