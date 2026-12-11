import GroupIso.MatrixGroup.W5MG.FormAlg

/-!
# The classical type and form: polynomial time

`formAlg_polyTime`: the algorithm `formAlg` of `FormAlg.lean` runs in polynomial time. The loop
`frobE` keeps its state in normal form (`powE` returns normal forms), so its states are bounded
and `foldlWith_of_bounded_growth` applies; everything else is a composition of certified routines
(`FqLA.kernel`, `FqLA.rank`, `LCLink.sysL`, `detL`).
-/

namespace GroupIso.W5MG

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup GroupIso.MatrixGroup.LC
open GroupIso.MTC.Alg (rd addE mulE entry length_encFElt_rd)
open GroupIso.MatrixGroup.LCLink (transposeL sysL vecToMat subE)
open GroupIso.Classical.Alg (detL symL powE isZeroE eltBound)
open GroupIso.FqLA (encField)

/-! ### The quadratic system -/

theorem qCoef_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × FMat) × ℕ × ℕ =>
      qCoef ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encField (encPair encUnary QTMTInst.encFMat)) (encPair encUnary encUnary))
    (encList encUnary) := by
  unfold qCoef oneIf subE
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem qCoef_polyTime' {a r c : α → ℕ} {G : α → FMat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hG : ComputableInPolyTime G encIn QTMTInst.encFMat)
    (hr : ComputableInPolyTime r encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => qCoef ⟨p x, poly x⟩ (a x) (G x) (r x) (c x)) encIn
      (encList encUnary) :=
  qCoef_polyTime.comp (g := fun x => (((p x, poly x), a x, G x), r x, c x))
    (((hp.prod hpoly).prod (ha.prod hG)).prod (hr.prod hc))

end Compositional

theorem qSys_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => qSys ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary (encList QTMTInst.encFMat))) QTMTInst.encFMat := by
  unfold qSys
  polytime

/-! ### The involution -/

/-- The step of `frobE` with the field as parameter. -/
def frobStepP (par : ℕ × List ℕ) (acc : FElt) (_ : ℕ) : FElt := powE ⟨par.1, par.2⟩ acc par.1

theorem frobStepP_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ) × FElt) × ℕ => frobStepP q.1.1 q.1.2 q.2)
    (encPair (encPair encField (encList encUnary)) encUnary) (encList encUnary) := by
  unfold frobStepP
  polytime

theorem frobE_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × FElt => frobE ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField (encList encUnary)) (encList encUnary) := by
  let enc := encPair encField (encList encUnary)
  have hpar : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => x.1) enc encField := by
    polytime
  have hlist : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × FElt => List.range (FieldPres.deg ⟨x.1.1, x.1.2⟩ / 2)) enc
      (encList encUnary) := by
    unfold FieldPres.deg
    polytime
  have hinit : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => rd ⟨x.1.1, x.1.2⟩ x.2) enc
      (encList encUnary) := by
    polytime
  have hgrowth : PolyBounded (fun x : (ℕ × List ℕ) × FElt => (enc x).length)
      (fun x => eltBound ⟨x.1.1, x.1.2⟩) := by
    have h1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × FElt => eltBound ⟨x.1.1, x.1.2⟩) enc
        encUnary := by
      unfold eltBound
      polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) (encP := encField) hpar hlist hinit frobStepP_polyTime
    hgrowth fun x state s _ => by
      obtain ⟨e, he⟩ := GroupIso.Classical.Alg.powE_eq_rd ⟨x.1.1, x.1.2⟩ state x.1.1
      have h2 := length_encFElt_rd ⟨x.1.1, x.1.2⟩ e
      simp only [frobStepP]
      rw [he]
      exact h2.trans (Nat.le_add_left _ _)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem frobE_polyTime' {e : α → FElt} (he : ComputableInPolyTime e encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => frobE ⟨p x, poly x⟩ (e x)) encIn (encList encUnary) :=
  frobE_polyTime.comp (g := fun x => ((p x, poly x), e x)) ((hp.prod hpoly).prod he)

end Compositional

theorem sigL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => sigL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold sigL
  polytime

theorem hermL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => hermL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold hermL
  polytime

theorem thetaL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => thetaL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold thetaL
  polytime

theorem zeroL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => zeroL ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encUnary) QTMTInst.encFMat := by
  unfold zeroL
  polytime

/-! ### The algorithm -/

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem qSys_polyTime' {a : α → ℕ} {Gs : α → List FMat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hG : ComputableInPolyTime Gs encIn (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => qSys ⟨p x, poly x⟩ (a x) (Gs x)) encIn QTMTInst.encFMat :=
  qSys_polyTime.comp (g := fun x => ((p x, poly x), a x, Gs x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem sigL_polyTime' {a : α → ℕ} {G : α → FMat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hG : ComputableInPolyTime G encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => sigL ⟨p x, poly x⟩ (a x) (G x)) encIn QTMTInst.encFMat :=
  sigL_polyTime.comp (g := fun x => ((p x, poly x), a x, G x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem hermL_polyTime' {a : α → ℕ} {G : α → FMat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hG : ComputableInPolyTime G encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => hermL ⟨p x, poly x⟩ (a x) (G x)) encIn QTMTInst.encFMat :=
  hermL_polyTime.comp (g := fun x => ((p x, poly x), a x, G x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem thetaL_polyTime' {a : α → ℕ} {G : α → FMat}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hG : ComputableInPolyTime G encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => thetaL ⟨p x, poly x⟩ (a x) (G x)) encIn QTMTInst.encFMat :=
  thetaL_polyTime.comp (g := fun x => ((p x, poly x), a x, G x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem zeroL_polyTime' {a : α → ℕ} (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => zeroL ⟨p x, poly x⟩ (a x)) encIn QTMTInst.encFMat :=
  zeroL_polyTime.comp (g := fun x => ((p x, poly x), a x)) ((hp.prod hpoly).prod ha)

@[fun_prop]
theorem sysL_polyTime' {a a' : α → ℕ} {dual : α → Bool} {Hs G's : α → List FMat}
    (ha : ComputableInPolyTime a encIn encUnary) (ha' : ComputableInPolyTime a' encIn encUnary)
    (hd : ComputableInPolyTime dual encIn encBool)
    (hH : ComputableInPolyTime Hs encIn (encList QTMTInst.encFMat))
    (hG : ComputableInPolyTime G's encIn (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => sysL ⟨p x, poly x⟩ (a x) (a' x) (dual x) (Hs x) (G's x)) encIn
      QTMTInst.encFMat :=
  LCLink.sysL_polyTime.comp (g := fun x => ((p x, poly x), a x, a' x, dual x, Hs x, G's x))
    ((hp.prod hpoly).prod (ha.prod (ha'.prod (hd.prod (hH.prod hG)))))

end Compositional

section Compositional2

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem transposeL_polyTime' {a n : α → ℕ} {G : α → FMat}
    (ha : ComputableInPolyTime a encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hG : ComputableInPolyTime G encIn QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => transposeL (a x) (n x) (G x)) encIn QTMTInst.encFMat :=
  LCLink.transposeL_polyTime.comp (g := fun x => (a x, n x, G x)) (ha.prod (hn.prod hG))

@[fun_prop]
theorem vecToMat_polyTime' {a n : α → ℕ} {v : α → FVec}
    (ha : ComputableInPolyTime a encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hv : ComputableInPolyTime v encIn QTMTInst.encFVec) :
    ComputableInPolyTime (fun x => vecToMat (a x) (n x) (v x)) encIn QTMTInst.encFMat :=
  LCLink.vecToMat_polyTime.comp (g := fun x => (a x, n x, v x)) (ha.prod (hn.prod hv))

end Compositional2

/-- The parameters `((p, poly), a, Gs)`. -/
abbrev encCore : (ℕ × List ℕ) × ℕ × List FMat ↪ List Bool :=
  encPair encField (encPair encUnary (encList QTMTInst.encFMat))

theorem qKer_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => qKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    (encList QTMTInst.encFVec) := by
  unfold qKer
  exact LCLink.fqKernel_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime)

theorem bKer_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => bKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    (encList QTMTInst.encFVec) := by
  unfold bKer
  exact LCLink.fqKernel_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime)

theorem hKer_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => hKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    (encList QTMTInst.encFVec) := by
  unfold hKer
  exact LCLink.fqKernel_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime)

theorem suPick_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => suPick ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary QTMTInst.encFMat)) QTMTInst.encFMat := by
  unfold suPick
  have hr : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × FMat =>
      FqLA.rank ⟨x.1.1, x.1.2⟩ x.2.1 x.2.1 (hermL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2))
      (encPair encField (encPair encUnary QTMTInst.encFMat)) encUnary :=
    LCLink.fqRank_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact ite' (encC := encBool) (unary_beq hr (const 0)) (by polytime) (by polytime)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ} {a : α → ℕ}
  {Gs : α → List FMat}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
  (ha : ComputableInPolyTime a encIn encUnary)
  (hG : ComputableInPolyTime Gs encIn (encList QTMTInst.encFMat))
include hp hpoly ha hG

@[fun_prop]
theorem qKer_polyTime' :
    ComputableInPolyTime (fun x => qKer ⟨p x, poly x⟩ (a x) (Gs x)) encIn
      (encList QTMTInst.encFVec) :=
  qKer_polyTime.comp (g := fun x => ((p x, poly x), a x, Gs x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem bKer_polyTime' :
    ComputableInPolyTime (fun x => bKer ⟨p x, poly x⟩ (a x) (Gs x)) encIn
      (encList QTMTInst.encFVec) :=
  bKer_polyTime.comp (g := fun x => ((p x, poly x), a x, Gs x)) ((hp.prod hpoly).prod (ha.prod hG))

@[fun_prop]
theorem hKer_polyTime' :
    ComputableInPolyTime (fun x => hKer ⟨p x, poly x⟩ (a x) (Gs x)) encIn
      (encList QTMTInst.encFVec) :=
  hKer_polyTime.comp (g := fun x => ((p x, poly x), a x, Gs x)) ((hp.prod hpoly).prod (ha.prod hG))

end Compositional

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ} {a : α → ℕ}
  {J : α → FMat}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
  (ha : ComputableInPolyTime a encIn encUnary)
  (hJ : ComputableInPolyTime J encIn QTMTInst.encFMat)
include hp hpoly ha hJ

@[fun_prop]
theorem suPick_polyTime' :
    ComputableInPolyTime (fun x => suPick ⟨p x, poly x⟩ (a x) (J x)) encIn QTMTInst.encFMat :=
  suPick_polyTime.comp (g := fun x => ((p x, poly x), a x, J x)) ((hp.prod hpoly).prod (ha.prod hJ))

end Compositional

theorem omegaTest_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => omegaTest ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    encBool := by
  unfold omegaTest
  polytime

theorem restCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => restCore ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    (encPair (encPair encBool encBool) QTMTInst.encFMat) := by
  have hb : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      (bKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).length) encCore encUnary := by polytime
  have hh : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      (hKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).length) encCore encUnary :=
    (length_list _).comp hKer_polyTime
  have hd : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      (x.1.2.length - 1) % 2) encCore encUnary := by polytime
  have hc2 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      ((x.1.2.length - 1) % 2 == 0) && (hKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).length != 0) encCore
      encBool := by
    have h1 := unary_beq hd (const 0)
    have h2 := unary_beq hh (const 0)
    polytime
  have hf1 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      ((true, false), vecToMat x.2.1 x.2.1 ((bKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).headD [])))
      encCore (encPair (encPair encBool encBool) QTMTInst.encFMat) := by polytime
  have hf2 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      ((false, true), suPick ⟨x.1.1, x.1.2⟩ x.2.1
        (vecToMat x.2.1 x.2.1 ((hKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).headD []))))
      encCore (encPair (encPair encBool encBool) QTMTInst.encFMat) := by polytime
  have hf3 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      ((false, false), zeroL ⟨x.1.1, x.1.2⟩ x.2.1))
      encCore (encPair (encPair encBool encBool) QTMTInst.encFMat) := by polytime
  unfold restCore
  exact ite' (encC := encBool) (unary_lt' (const 0) hb) hf1 (ite' (encC := encBool) hc2 hf2 hf3)

theorem formCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FMat => formCore ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
    (encPair (encPair encBool encBool) QTMTInst.encFMat) := by
  have ho : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      omegaTest ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore encBool := omegaTest_polyTime
  have hr : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      restCore ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2) encCore
      (encPair (encPair encBool encBool) QTMTInst.encFMat) := restCore_polyTime
  have hk : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      (qKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).length) encCore encUnary := by polytime
  have hf : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × List FMat =>
      ((true, true), vecToMat x.2.1 x.2.1 ((qKer ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2).headD [])))
      encCore (encPair (encPair encBool encBool) QTMTInst.encFMat) := by polytime
  unfold formCore
  exact ite' (encC := encBool) (unary_lt' (const 0) hk) (ite' (encC := encBool) ho hf hr) hr

theorem coordGetD_polyTime : ComputableInPolyTime (fun x : ℕ × CoordOut => x.2.getD coordDefault)
    (encPair encUnary encCoordOut) (encPair (encList encUnary) (encPair encUnary
      (encPair QTMTInst.encFMat (encList QTMTInst.encFMat)))) :=
  optionGetDWithInput (encB := encPair (encList encUnary) (encPair encUnary
      (encPair QTMTInst.encFMat (encList QTMTInst.encFMat))))
    (value := fun x : ℕ × CoordOut => x.2) (fallback := fun _ => coordDefault)
    (snd _ _) (const _)

theorem formArgs_polyTime : ComputableInPolyTime (fun x : ℕ × CoordOut =>
      ((x.1, (x.2.getD coordDefault).1), (x.2.getD coordDefault).2.1,
        (x.2.getD coordDefault).2.2.2)) (encPair encUnary encCoordOut) encCore :=
  ((fst _ _).prod ((fst _ _).comp coordGetD_polyTime)).prod
    (((fst _ _).comp ((snd _ _).comp coordGetD_polyTime)).prod
      ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp coordGetD_polyTime))))

theorem formAlg_eq : formAlg = (fun y : (ℕ × List ℕ) × ℕ × List FMat =>
    formCore ⟨y.1.1, y.1.2⟩ y.2.1 y.2.2) ∘ (fun x : ℕ × CoordOut =>
      ((x.1, (x.2.getD coordDefault).1), (x.2.getD coordDefault).2.1,
        (x.2.getD coordDefault).2.2.2)) := by
  funext x
  rfl

theorem formAlg_some (p : ℕ) (poly : List ℕ) (a : ℕ) (ξ : FMat) (nat : List FMat) :
    formAlg (p, some (poly, a, ξ, nat)) = formCore ⟨p, poly⟩ a nat := rfl

/-- **`formAlg` runs in polynomial time.** -/
theorem formAlg_polyTime : ComputableInPolyTime formAlg (encPair encUnary encCoordOut)
    (encPair (encPair encBool encBool) QTMTInst.encFMat) := by
  rw [formAlg_eq]
  exact formCore_polyTime.comp formArgs_polyTime

end GroupIso.W5MG
