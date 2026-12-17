import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Loop

/-!
# Degree two with trivial coefficients: polynomial time and the theorem

`group:degree-two`, `group:cost` ("Cost"). The loop of `Deg2Triv/Loop.lean` runs at most
`2 |R| + 1` rounds; each round restricts the instance to the current stabilizer with straight-line
programs (`CohomAlg2.cosetInst`), builds one degree-3 instance and solves it with `thm:deg3`, and
keeps a succinct generating set of the returned stabilizer, so the state stays polynomially
bounded (`group:cost`).

* `dStep_polyTime`: one round is polynomial-time.
* `CohomAlg.solvesCohom_two_pGroup_trivialCoeff`: degree two with trivial coefficients over a
  `p`-group, proved from `thm:deg3`, the grade instances `kapInst_exists` and `lamInst_exists`
  (`Deg2Triv/KapInst.lean`, `Deg2Triv/LamInst.lean`), and the cited permutation-group operations
  `sims71_membership` and `sims71_succinctGens`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable GroupIso.Layer

theorem baseQ_polyTime : ComputableInPolyTime (fun I : CohomTransInst => I.base.Q)
    CohomTransInst.enc encTable :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.1) encCohomT
    encTable).comp cohomTuple_polyTime

theorem baseP_polyTime : ComputableInPolyTime (fun I : CohomTransInst => I.base.p)
    CohomTransInst.enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.1) encCohomT
    encUnary).comp cohomTuple_polyTime

section PolyTime

variable {deg3 : QTMTInst → TransOut} {kapI lamI : CohomTransInst × List ℕ → QTMTInst}
  {memb : PermGrp × List ℕ → Option SLP} {succ : PermGrp → List ℕ}

theorem stageInst_polyTime (hkapPT : ComputableInPolyTime kapI encInstM QTMTInst.enc)
    (hlamPT : ComputableInPolyTime lamI encInstM QTMTInst.enc) :
    ComputableInPolyTime (fun x : CohomTransInst × List ℕ × Bool => stageInst kapI lamI x.1 x.2.1 x.2.2)
      (encPair CohomTransInst.enc (encPair encL encBool)) QTMTInst.enc := by
  have h1 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ × Bool => lamI (x.1, x.2.1))
      (encPair CohomTransInst.enc (encPair encL encBool)) QTMTInst.enc :=
    hlamPT.comp (g := fun x : CohomTransInst × List ℕ × Bool => (x.1, x.2.1))
      ((fst _ _).prod (snd _ _).fst')
  have h2 : ComputableInPolyTime (fun x : CohomTransInst × List ℕ × Bool => kapI (x.1, x.2.1))
      (encPair CohomTransInst.enc (encPair encL encBool)) QTMTInst.enc :=
    hkapPT.comp (g := fun x : CohomTransInst × List ℕ × Bool => (x.1, x.2.1))
      ((fst _ _).prod (snd _ _).fst')
  exact ComputableInPolyTime.ite (snd _ _).snd' h1 h2

theorem dStep_polyTime (hdeg3 : ComputableInPolyTime deg3 QTMTInst.enc QTMTInst.encOut)
    (hkapPT : ComputableInPolyTime kapI encInstM QTMTInst.enc)
    (hlamPT : ComputableInPolyTime lamI encInstM QTMTInst.enc)
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hsuccPT : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun p : CohomTransInst × DState => dStep deg3 kapI lamI memb succ p.1 p.2)
      (encPair CohomTransInst.enc encDState) encDState := by
  let E := encPair CohomTransInst.enc encDState
  have hI : ComputableInPolyTime (fun p : CohomTransInst × DState => p.1) E CohomTransInst.enc :=
    fst _ _
  have hJ : ComputableInPolyTime
      (fun p : CohomTransInst × DState => cosetInst memb p.1 p.2.2.2.2.1 p.2.2.2.1) E
      CohomTransInst.enc :=
    (cosetInst_polyTime hmembPT).comp
      (g := fun p : CohomTransInst × DState => (p.1, p.2.2.2.2.1, p.2.2.2.1))
      (hI.prod ((snd _ _).snd'.snd'.snd'.fst'.prod (snd _ _).snd'.snd'.fst'))
  have hQ := (stageInst_polyTime hkapPT hlamPT).comp
    (g := fun p : CohomTransInst × DState =>
      (cosetInst memb p.1 p.2.2.2.2.1 p.2.2.2.1, p.2.1, p.2.2.1))
    (hJ.prod ((snd _ _).fst'.prod (snd _ _).snd'.fst'))
  have hout := hdeg3.comp hQ
  have hfb : ComputableInPolyTime
      (fun p : CohomTransInst × DState => ((p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, false) : DState))
      E encDState := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (CohomTransInst × DState) × (List ℕ × List (List ℕ)) =>
        ((if q.1.2.2.1 then nextL q.1.1.base.Q q.1.1.base.p q.1.2.1 else q.1.2.1, !q.1.2.2.1,
          pmul q.1.1.base.m q.1.2.2.2.1 q.2.1, succGens succ q.1.1.base.m q.2.2, true) : DState))
      (encPair E (encPair encPermL encPermLs)) encDState := by
    let E2 := encPair E (encPair encPermL encPermLs)
    have hI2 : ComputableInPolyTime (fun q : (CohomTransInst × DState) ×
        (List ℕ × List (List ℕ)) => q.1.1) E2 CohomTransInst.enc := (fst _ _).fst'
    have hm := base_m_polyTime.comp hI2
    have hT := baseQ_polyTime.comp hI2
    have hp := baseP_polyTime.comp hI2
    have hM : ComputableInPolyTime (fun q : (CohomTransInst × DState) ×
        (List ℕ × List (List ℕ)) => q.1.2.1) E2 encL := (fst _ _).snd'.fst'
    have hnext := nextL_polyTime.comp
      (g := fun q : (CohomTransInst × DState) × (List ℕ × List (List ℕ)) =>
        (q.1.1.base.Q, q.1.1.base.p, q.1.2.1)) (hT.prod (hp.prod hM))
    have hsg := (succGens_polyTime hsuccPT).comp
      (g := fun q : (CohomTransInst × DState) × (List ℕ × List (List ℕ)) =>
        (q.1.1.base.m, q.2.2)) (hm.prod (snd _ _).snd')
    have hpm : ComputableInPolyTime
        (fun q : (CohomTransInst × DState) × (List ℕ × List (List ℕ)) =>
          pmul q.1.1.base.m q.1.2.2.2.1 q.2.1) E2 encPermL :=
      pmul_polyTime' hm (fst _ _).snd'.snd'.snd'.fst' (snd _ _).fst'
    have hst : ComputableInPolyTime (fun q : (CohomTransInst × DState) ×
        (List ℕ × List (List ℕ)) => q.1.2.2.1) E2 encBool := (fst _ _).snd'.snd'.fst'
    have hif : ComputableInPolyTime
        (fun q : (CohomTransInst × DState) × (List ℕ × List (List ℕ)) =>
          if q.1.2.2.1 then nextL q.1.1.base.Q q.1.1.base.p q.1.2.1 else q.1.2.1) E2 encL :=
      ComputableInPolyTime.ite hst hnext hM
    polytime
  unfold dStep
  exact optionElimWithInput hout hfb hbody

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg4

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable GroupIso.Layer
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg4

/-- **Degree two with trivial coefficients** (`group:degree-two`, in the proof of
`group:h2-transport`). For a `p`-group `R` acting trivially on `D`, complete affine transport on
subquotients of `H^2(R, D)` is polynomial-time.

The algorithm: for `R ≠ 1` put `C = Ω_1(Z(R))`; along the flag
`0 ≤ im(inf) ≤ ker κ ≤ H^2(R, D)` (`h2_central_flag`), compare the top grade in
`D ⊗ V_R^* ⊗ C^*` through `κ` and the middle grade in `D ⊗ C^*` through `λ` by `thm:deg3`, and
recurse once on `R/C` with the bottom grade pulled back through inflation. At `R = 1` the
cohomology is zero.

Proof (`CohomTransport/Deg2Triv/`): the recursion is a loop over the quotients `R/M` along the
characteristic series `M_0 = 1 < M_1 < …` of `Deg2Triv/Next.lean`, processing the levels
`lev0 M ⊇ lev1 M M' ⊇ lev0 M'` of `Deg2Triv/Levels.lean` from the top down by
`transport:successive`; each comparison is one call of `thm:deg3` on the grade instance
`CohomAlg4.kapInst_exists` or `CohomAlg4.lamInst_exists`, on the coset
`a ⟨hs⟩` found so far (`CohomAlg2.cosetInst`, with `Cited.sims71_membership`), and the returned
stabilizers are reduced with `Cited.sims71_succinctGens`. -/
theorem solvesCohom_two_pGroup_trivialCoeff :
    SolvesCohom 2 fun I => I.IsPGroup ∧ I.TrivialCoeff := by
  obtain ⟨deg3, hdeg3PT, hdeg3⟩ := ThreeTensor.thm_deg3
  obtain ⟨kapI, hkapPT, hkap⟩ := kapInst_exists
  obtain ⟨lamI, hlamPT, hlam⟩ := lamInst_exists
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  obtain ⟨succ, hsuccPT, hsucc⟩ := Cited.sims71_succinctGens
  have hlen : ComputableInPolyTime (fun I : CohomTransInst => I.base.Q.length)
      CohomTransInst.enc encUnary := by
    have := baseQ_polyTime
    polytime
  have hfuel : ComputableInPolyTime (fun I : CohomTransInst => 2 * I.base.Q.length + 1)
      CohomTransInst.enc encUnary := by
    polytime
  have hinit : ComputableInPolyTime dInit CohomTransInst.enc encDState := by
    have h1 := baseQ_polyTime
    have h2 := base_m_polyTime
    have h3 := gammaGens_polyTime
    have h4 := initL_polyTime.comp h1
    unfold dInit
    polytime
  have hdone : ComputableInPolyTime (fun p : CohomTransInst × DState => dDone p.1 p.2)
      (encPair CohomTransInst.enc encDState) encBool := by
    have := hlen.comp (fst CohomTransInst.enc encDState)
    unfold dDone
    polytime
  have hsize : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length)
      (fun I => 2 * (I.base.Q.length * (2 * I.base.Q.length + 1)) +
        2 * (I.base.m * (2 * I.base.m + 1)) + 2 * hsBound I + 10) := by
    have h1 := hlen.polyBounded
    have h2 := base_m_polyTime.polyBounded
    have h3 := gammaGens_polyTime.polyBounded_length
    have hnn : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length)
        (fun I => I.base.Q.length * (2 * I.base.Q.length + 1)) :=
      h1.mul (((PolyBounded.const 2).mul h1).add (PolyBounded.const 1))
    have hmm : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length)
        (fun I => I.base.m * (2 * I.base.m + 1)) :=
      h2.mul (((PolyBounded.const 2).mul h2).add (PolyBounded.const 1))
    have hhs : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length) hsBound :=
      h3.add ((h2.mul h2).mul (((PolyBounded.const 2).mul hmm).add (PolyBounded.const 1)))
    exact ((((PolyBounded.const 2).mul hnn).add ((PolyBounded.const 2).mul hmm)).add
      ((PolyBounded.const 2).mul hhs)).add (PolyBounded.const 10)
  have hloop := GroupIso.loopFuelWith_spec (encPar := CohomTransInst.enc) (encState := encDState)
    (par := fun I : CohomTransInst => I) (budget := fun I => 2 * I.base.Q.length + 1)
    (init := dInit) (done := dDone) (step := dStep deg3 kapI lamI memb succ)
    ComputableInPolyTime.id' hfuel hinit hdone
    (dStep_polyTime hdeg3PT hkapPT hlamPT hmembPT hsuccPT)
    (fun I => I.Valid ∧ I.j = 2 ∧ I.IsPGroup ∧ I.TrivialCoeff) (fun I _ s => DInv I s) dMeasure
    (fun I => dInv_init I)
    (fun I _ s _ hs hd => dInv_step hdeg3 hkap hlam hmemb hsucc I s hs hd)
    (fun I _ => by simp only [dMeasure, dInit, ↓reduceIte, Bool.false_eq_true]; omega)
    (fun I _ s ⟨hI, hj, hP, ht⟩ hs hd => dStep_decrease I hI hj hP ht s hs hd) hsize
    (fun I _ s _ hs => by
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hs
      have h0 := isFilt_le_length h1
      simp only [encDState, length_encPair]
      have h4 : (encBool s.2.1).length ≤ 1 := by cases s.2.1 <;> rfl
      have h5 : (encBool s.2.2.2.2).length ≤ 1 := by cases s.2.2.2.2 <;> rfl
      omega)
  refine ⟨dAlg deg3 kapI lamI memb succ, ?_, fun I hI hj hPT => ?_⟩
  · have hfin : ComputableInPolyTime (dFinal deg3 kapI lamI memb succ) CohomTransInst.enc
        encDState := hloop.1
    unfold dAlg
    polytime
  · obtain ⟨⟨i, -, hinv⟩, hd⟩ := hloop.2 I
    exact dAnswer_spec I hI hj hPT.1 hPT.2 _ hinv (hd ⟨hI, hj, hPT.1, hPT.2⟩)

end GroupIso.GroupIsoSec.CohomAlg
