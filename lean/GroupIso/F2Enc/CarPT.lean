import GroupIso.F2Enc.Car

/-!
# Encoded group elements with their affine data: polynomial time

Certificates of polynomial time for the operations of `GroupIso/F2Enc/Car.lean`. Every carried
element produced by the operations has length at most `cBound C k par` (the scheme's size bound
`GrpEncScheme.size`), so the loops (straight-line programs, words, powers, products) are
polynomial-time.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable {S : GrpEncScheme}

/-- The bound `cBound` on a parameter that is part of the input. -/
theorem cBound_poly_of_le {α : Type} {encA : α ↪ List Bool} (C k : ℕ) (f : α → CPar S)
    (hf : ∀ x, (encCPar S (f x)).length ≤ (encA x).length) :
    PolyBounded (fun x => (encA x).length) (fun x => cBound C k (f x)) :=
  (cBound_poly C k).comp (PolyBounded.mono PolyBounded.self hf)

/-- **Evaluation along a straight-line program** is polynomial-time. -/
theorem cEval_polyTime : ComputableInPolyTime
    (fun x : (CPar S × List (Car S)) × SLP => cEval x.1.1 x.1.2 x.2)
    (encPair (encPair (encCPar S) (encList (encCar S))) SLP.enc) (encList (encCar S)) := by
  obtain ⟨C, k, hS⟩ := S.size
  exact slpEval_polyTime cOne_polyTime cMul_polyTime cInv_polyTime (bound := cBound C k)
    (cBound_poly C k) (size_cOne hS) (size_cMul hS) (size_cInv hS)

theorem cLetter_polyTime : ComputableInPolyTime
    (fun x : (CPar S × List (Car S)) × (ℕ × Bool) => cLetter x.1.1 x.1.2 x.2)
    (encPair (encPair (encCPar S) (encList (encCar S))) (encPair encUnary encBool))
    (encCar S) := by
  have h1 := cOne_polyTime (S := S)
  have h2 := cMul_polyTime (S := S)
  have h3 := cInv_polyTime (S := S)
  unfold cLetter
  polytime

/-- **Evaluation of a word** is polynomial-time. -/
theorem cWord_polyTime : ComputableInPolyTime
    (fun x : (CPar S × List (Car S)) × List (ℕ × Bool) => cWord x.1.1 x.1.2 x.2)
    (encPair (encPair (encCPar S) (encList (encCar S))) (encList (encPair encUnary encBool)))
    (encCar S) := by
  obtain ⟨C, k, hS⟩ := S.size
  unfold cWord
  have hstep : ComputableInPolyTime
      (fun q : ((CPar S × List (Car S)) × Car S) × (ℕ × Bool) =>
        cMul q.1.1.1 q.1.2 (cLetter q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair (encCPar S) (encList (encCar S))) (encCar S))
        (encPair encUnary encBool)) (encCar S) :=
    cMul_polyTime.comp (g := fun q : ((CPar S × List (Car S)) × Car S) × (ℕ × Bool) =>
      (q.1.1.1, q.1.2, cLetter q.1.1.1 q.1.1.2 q.2))
      ((fst _ _).fst'.fst'.prod ((fst _ _).snd'.prod
        (cLetter_polyTime.comp (g := fun q : ((CPar S × List (Car S)) × Car S) × (ℕ × Bool) =>
          (q.1.1, q.2)) ((fst _ _).fst'.prod (snd _ _)))))
  refine foldlWith (par := fun x : (CPar S × List (Car S)) × List (ℕ × Bool) => x.1)
    (list := fun x => x.2) (init := fun x => cOne x.1.1)
    (step := fun q acc a => cMul q.1 acc (cLetter q.1 q.2 a))
    (B := fun x => cBound C k x.1.1) (fst _ _) (snd _ _) (cOne_polyTime.comp (fst _ _).fst') hstep
    (cBound_poly_of_le C k _ fun x => by simp only [length_encPair]; omega) fun x i _ => ?_
  exact size_foldl_cMul hS x.1.1 (fun _ a => cLetter x.1.1 x.1.2 a) _

/-- **Conjugation** is polynomial-time. -/
theorem cConj_polyTime : ComputableInPolyTime
    (fun x : CPar S × Car S × Car S => cConj x.1 x.2.1 x.2.2)
    (encPair (encCPar S) (encPair (encCar S) (encCar S))) (encCar S) := by
  unfold cConj
  have h1 := cMul_polyTime (S := S)
  have h2 := cInv_polyTime (S := S)
  exact h1.comp (g := fun x : CPar S × Car S × Car S =>
      (x.1, cMul x.1 x.2.1 x.2.2, cInv x.1 x.2.1))
    ((fst _ _).prod ((h1.comp (g := fun x : CPar S × Car S × Car S => (x.1, x.2.1, x.2.2))
      ((fst _ _).prod ((snd _ _).fst'.prod (snd _ _).snd'))).prod
      (h2.comp (g := fun x : CPar S × Car S × Car S => (x.1, x.2.1))
        ((fst _ _).prod (snd _ _).fst'))))

/-- **Powers**, with the exponent in unary, are polynomial-time. -/
theorem cPow_polyTime : ComputableInPolyTime
    (fun x : (CPar S × Car S) × ℕ => cPow x.1.1 x.1.2 x.2)
    (encPair (encPair (encCPar S) (encCar S)) encUnary) (encCar S) := by
  obtain ⟨C, k, hS⟩ := S.size
  unfold cPow
  have hstep : ComputableInPolyTime
      (fun q : ((CPar S × Car S) × Car S) × ℕ => cMul q.1.1.1 q.1.2 q.1.1.2)
      (encPair (encPair (encPair (encCPar S) (encCar S)) (encCar S)) encUnary) (encCar S) :=
    cMul_polyTime.comp (g := fun q : ((CPar S × Car S) × Car S) × ℕ =>
      (q.1.1.1, q.1.2, q.1.1.2)) ((fst _ _).fst'.fst'.prod ((fst _ _).snd'.prod
        (fst _ _).fst'.snd'))
  have hlist : ComputableInPolyTime (fun x : (CPar S × Car S) × ℕ => List.range x.2)
      (encPair (encPair (encCPar S) (encCar S)) encUnary) (encList encUnary) := by
    have := snd (encPair (encCPar S) (encCar S)) encUnary
    polytime
  refine foldlWith (par := fun x : (CPar S × Car S) × ℕ => x.1)
    (list := fun x => List.range x.2) (init := fun x => cOne x.1.1)
    (step := fun q acc _ => cMul q.1 acc q.2)
    (B := fun x => cBound C k x.1.1) (fst _ _) hlist (cOne_polyTime.comp (fst _ _).fst') hstep
    (cBound_poly_of_le C k _ fun x => by simp only [length_encPair]; omega) fun x i _ => ?_
  exact size_foldl_cMul hS x.1.1 (fun _ _ => x.1.2) _

theorem expo_polyTime : ComputableInPolyTime (fun x : (ℕ × FVec) × ℕ => expo x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary QTMTInst.encFVec) encUnary) encUnary := by
  unfold expo
  have h1 : ComputableInPolyTime (fun x : (ℕ × FVec) × ℕ => x.1.2.getD x.2 [])
      (encPair (encPair encUnary QTMTInst.encFVec) encUnary) (encList encUnary) :=
    listGetDWithInput (fst _ _).snd' (snd _ _) []
  have h2 : ComputableInPolyTime (fun x : (ℕ × FVec) × ℕ => (x.1.2.getD x.2 []).headD 0)
      (encPair (encPair encUnary QTMTInst.encFVec) encUnary) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp h1
  have h3 : ComputableInPolyTime (fun x : (ℕ × FVec) × ℕ => x.1.1)
      (encPair (encPair encUnary QTMTInst.encFVec) encUnary) encUnary := (fst _ _).fst'
  polytime

/-- **Products `∏ b_i^{α_i}`** are polynomial-time (the exponents are below `p`, in unary). -/
theorem cComb_polyTime : ComputableInPolyTime
    (fun x : (CPar S × List (Car S)) × FVec => cComb x.1.1 x.1.2 x.2)
    (encPair (encPair (encCPar S) (encList (encCar S))) QTMTInst.encFVec) (encCar S) := by
  obtain ⟨C, k, hS⟩ := S.size
  unfold cComb
  let E := encPair (encPair (encCPar S) (encList (encCar S))) QTMTInst.encFVec
  have hpow := cPow_polyTime (S := S)
  have hex := expo_polyTime
  have hone := cOne_polyTime (S := S)
  have hstep : ComputableInPolyTime
      (fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        cMul q.1.1.1.1 q.1.2 (cPow q.1.1.1.1 (q.1.1.1.2.getD q.2 (cOne q.1.1.1.1))
          (expo q.1.1.1.1.2.1 q.1.1.2 q.2)))
      (encPair (encPair E (encCar S)) encUnary) (encCar S) := by
    have hp : ComputableInPolyTime (fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        q.1.1.1.1) (encPair (encPair E (encCar S)) encUnary) (encCPar S) := (fst _ _).fst'.fst'.fst'
    have hB : ComputableInPolyTime (fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        q.1.1.1.2) (encPair (encPair E (encCar S)) encUnary) (encList (encCar S)) :=
      (fst _ _).fst'.fst'.snd'
    have hget : ComputableInPolyTime (fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        q.1.1.1.2.getD q.2 (cOne q.1.1.1.1)) (encPair (encPair E (encCar S)) encUnary)
        (encCar S) := by
      have := getOr_polyTime (encB := encCar S) hB (snd _ _) (hone.comp hp)
      convert this using 1
      funext q
      exact (getOr_eq _ _ _).symm
    have hx : ComputableInPolyTime (fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        expo q.1.1.1.1.2.1 q.1.1.2 q.2) (encPair (encPair E (encCar S)) encUnary) encUnary :=
      hex.comp (g := fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
        ((q.1.1.1.1.2.1, q.1.1.2), q.2))
        (((fst _ _).fst'.fst'.fst'.snd'.fst'.prod (fst _ _).fst'.snd').prod (snd _ _))
    exact cMul_polyTime.comp (g := fun q : (((CPar S × List (Car S)) × FVec) × Car S) × ℕ =>
      (q.1.1.1.1, q.1.2, cPow q.1.1.1.1 (q.1.1.1.2.getD q.2 (cOne q.1.1.1.1))
          (expo q.1.1.1.1.2.1 q.1.1.2 q.2)))
      (hp.prod ((fst _ _).snd'.prod (hpow.comp (g := fun q : (((CPar S × List (Car S)) × FVec) ×
        Car S) × ℕ => ((q.1.1.1.1, q.1.1.1.2.getD q.2 (cOne q.1.1.1.1)),
          expo q.1.1.1.1.2.1 q.1.1.2 q.2)) ((hp.prod hget).prod hx))))
  have hlist : ComputableInPolyTime (fun x : (CPar S × List (Car S)) × FVec =>
      List.range x.1.2.length) E (encList encUnary) := by
    have := (fst (encPair (encCPar S) (encList (encCar S))) QTMTInst.encFVec).snd'
    polytime
  refine foldlWith (par := fun x : (CPar S × List (Car S)) × FVec => x)
    (list := fun x => List.range x.1.2.length) (init := fun x => cOne x.1.1)
    (step := fun q acc i => cMul q.1.1 acc (cPow q.1.1 (q.1.2.getD i (cOne q.1.1))
      (expo q.1.1.2.1 q.2 i)))
    (B := fun x => cBound C k x.1.1) ComputableInPolyTime.id' hlist
    (hone.comp (fst _ _).fst') hstep
    (cBound_poly_of_le C k _ fun x => by simp only [length_encPair]; omega) fun x i _ => ?_
  exact size_foldl_cMul hS x.1.1 _ _

end GroupIso.F2Enc
