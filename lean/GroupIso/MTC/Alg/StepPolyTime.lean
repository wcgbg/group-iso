import GroupIso.MTC.Alg.Main
import GroupIso.GroupIsoSec.SmallSubset.Table

/-!
# The point affine transporter along a flag: polynomial time

The algorithm of `StepDefs.lean` and `Main.lean` is polynomial-time, given polynomial-time black
boxes `tr` and `sg` (`algT_polyTime`).

* The layer data (`layerOf`), the layer permutations (`lpL`), the target point (`tgtL`) and the
  next state (`postL`) are compositions of the certified routines of `ArithPolyTime.lean`,
  `SLPEval.lean` and `DigitsPolyTime.lean`.
* The loop over the layers is a fold whose state is in normal form after every step: a witness
  and at most `m²` generators, each a listed permutation of `Fin m` and a `(D+1) × (D+1)` matrix in
  normal form (`length_postL_le`). So the state grows by a bounded amount per step, and
  `ComputableInPolyTime.foldlWith_of_bounded_growth` applies.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Encodings -/

/-- Elements: a listed permutation and a matrix. -/
abbrev encElt : Elt ↪ List Bool := encPair encPermL encFMat

/-- States. -/
abbrev encSt : St ↪ List Bool := encOption (encPair encElt (encList encElt))

/-- The parameters of the loop. -/
abbrev encPar : Par ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encUnary (encPair (encList (encList encFVec))
    (encPair encFVec encUnary))))

/-- The layer data. -/
abbrev encLRec : LRec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))

/-- Inputs of the point transporter. -/
abbrev encTrPIn : (ℕ × List (List ℕ)) × ℕ × ℕ ↪ List Bool :=
  encPair (encPair encUnary encPermLs) (encPair encUnary encUnary)

/-- Outputs of the point transporter. -/
noncomputable abbrev encTrPOut : TransOut × SLP ↪ List Bool := encPair QTMTInst.encOut SLP.enc

/-! ### The layer data -/

theorem colsToMat_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsToMat x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsToMat
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem cplL_polyTime' {p : α → ℕ} {poly : α → List ℕ} {n : α → ℕ} {vs ws : α → List FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec))
    (hws : ComputableInPolyTime ws encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => cplL ⟨p x, poly x⟩ (n x) (vs x) (ws x)) encIn
      (encList encFVec) := by
  have h1 := fst encIn encUnary
  have hi := snd encIn encUnary
  have htest : ComputableInPolyTime (fun z : α × ℕ =>
      !memSpan ⟨p z.1, poly z.1⟩ (n z.1) ((vs z.1 ++ ws z.1).drop (z.2 + 1)) ((vs z.1).getD z.2 []))
      (encPair encIn encUnary) encBool :=
    bool_not.comp' (memSpan_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hn.comp' h1)
      (listDropWithInput (listAppend' (hvs.comp' h1) (hws.comp' h1)) (unary_add' hi (const 1)))
      (listGetDWithInput (hvs.comp' h1) hi []))
  exact mapWithInput (f := fun x i => normVec ⟨p x, poly x⟩ (n x) ((vs x).getD i []))
    (filterWithInput (test := fun x i =>
        !memSpan ⟨p x, poly x⟩ (n x) ((vs x ++ ws x).drop (i + 1)) ((vs x).getD i []))
      (range.comp' ((length_list _).comp' hvs)) htest)
    (normVec_polyTime (hp.comp' h1) (hpoly.comp' h1) (hn.comp' h1)
      (listGetDWithInput (hvs.comp' h1) hi []))

@[fun_prop]
theorem colsToMat_polyTime' {D : α → ℕ} {bs : α → List FVec}
    (hD : ComputableInPolyTime D encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => colsToMat (D x) (bs x)) encIn encFMat :=
  colsToMat_polyTime.comp (g := fun x => (D x, bs x)) (hD.prod hbs)

@[fun_prop]
theorem spanBasis_polyTime'' {p : α → ℕ} {poly : α → List ℕ} {n : α → ℕ} {vs : α → List FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => spanBasis ⟨p x, poly x⟩ (n x) (vs x)) encIn
      (encList encFVec) :=
  spanBasis_polyTime' hp hpoly hn hvs

end Compositional

theorem wsOf_polyTime : ComputableInPolyTime (fun x : List (List FVec) × ℕ => wsOf x.1 x.2)
    (encPair (encList (encList encFVec)) encUnary) (encList encFVec) := by
  unfold wsOf
  polytime

theorem layerOf'_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ) × List FVec × List FVec =>
      layerOf' ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encField (encPair encUnary encUnary)) (encPair (encList encFVec)
      (encList encFVec))) encLRec := by
  unfold layerOf'
  dsimp only [FieldPres.deg]
  polytime

theorem layerOf_polyTime : ComputableInPolyTime (fun x : Par × ℕ => layerOf x.1 x.2)
    (encPair encPar encUnary) encLRec := by
  have hg : ComputableInPolyTime (fun x : Par × ℕ => (x.1.2.2.2.1, x.2))
      (encPair encPar encUnary) (encPair (encList (encList encFVec)) encUnary) := by
    polytime
  have hws : ComputableInPolyTime (fun x : Par × ℕ => wsOf x.1.2.2.2.1 x.2)
      (encPair encPar encUnary) (encList encFVec) :=
    wsOf_polyTime.comp (g := fun x : Par × ℕ => (x.1.2.2.2.1, x.2)) hg
  have hcp : ComputableInPolyTime (fun x : Par × ℕ =>
      cplL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 (x.1.2.2.2.1.getD x.2 []) (wsOf x.1.2.2.2.1 x.2))
      (encPair encPar encUnary) (encList encFVec) :=
    cplL_polyTime' (fst _ _).fst'.fst' (fst _ _).fst'.snd' (fst _ _).snd'.snd'.fst'
      (listGetDWithInput (fst _ _).snd'.snd'.snd'.fst' (snd _ _) []) hws
  have hbw : ComputableInPolyTime (fun x : Par × ℕ =>
      spanBasis ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 (wsOf x.1.2.2.2.1 x.2))
      (encPair encPar encUnary) (encList encFVec) :=
    spanBasis_polyTime'' (fst _ _).fst'.fst' (fst _ _).fst'.snd' (fst _ _).snd'.snd'.fst' hws
  have hpar : ComputableInPolyTime (fun x : Par × ℕ => (x.1.1, x.1.2.2.1, x.1.2.2.2.2.2))
      (encPair encPar encUnary) (encPair encField (encPair encUnary encUnary)) := by
    polytime
  exact layerOf'_polyTime.comp (g := fun x : Par × ℕ =>
    ((x.1.1, x.1.2.2.1, x.1.2.2.2.2.2),
      cplL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 (x.1.2.2.2.1.getD x.2 []) (wsOf x.1.2.2.2.1 x.2),
      spanBasis ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 (wsOf x.1.2.2.2.1 x.2)))
    (hpar.prod (hcp.prod hbw))

/-! ### Layer permutations and the target -/

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem lamL_polyTime' {D nb e : α → ℕ} {Mx : α → FMat} {y : α → FVec}
    (hD : ComputableInPolyTime D encIn encUnary) (hnb : ComputableInPolyTime nb encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary) (hMx : ComputableInPolyTime Mx encIn encFMat)
    (hy : ComputableInPolyTime y encIn encFVec) :
    ComputableInPolyTime (fun x => lamL ⟨p x, poly x⟩ (D x) (nb x) (e x) (Mx x) (y x)) encIn
      encFVec :=
  listTakeWithInput (optionGetDWithInput (solve_polyTime'' hp hpoly hD hnb hMx hy) (const [])) he

theorem lpL_polyTime' {D e nb M cap m : α → ℕ} {CpM Mx A : α → FMat}
    (hD : ComputableInPolyTime D encIn encUnary) (he : ComputableInPolyTime e encIn encUnary)
    (hnb : ComputableInPolyTime nb encIn encUnary) (hM : ComputableInPolyTime M encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hCpM : ComputableInPolyTime CpM encIn encFMat) (hMx : ComputableInPolyTime Mx encIn encFMat)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => lpL ⟨p x, poly x⟩ (D x) (e x) (nb x) (M x) (cap x) (m x)
      (CpM x) (Mx x) (A x)) encIn (encList encUnary) := by
  have h1 := fst encIn encUnary
  have hi := snd encIn encUnary
  have hp1 := hp.comp' h1
  have hpoly1 := hpoly.comp' h1
  have hD1 := hD.comp' h1
  have hD1' : ComputableInPolyTime (fun z : α × ℕ => D z.1 + 1) (encPair encIn encUnary)
      encUnary := unary_add' hD1 (const 1)
  have hpt := ptL_polyTime' hp1 hpoly1 (he.comp' h1) hi
  have hv1 := mulVecR_polyTime' hp1 hpoly1 hD1 (he.comp' h1) (hCpM.comp' h1) hpt
  have hv2 := mulVecR_polyTime' hp1 hpoly1 hD1' hD1' (hA.comp' h1) (extL_polyTime' hD1 hv1)
  have hlam := lamL_polyTime' hp1 hpoly1 hD1 (hnb.comp' h1) (he.comp' h1) (hMx.comp' h1)
    (listTakeWithInput hv2 hD1)
  exact mapWithInput (range.comp' hM)
    (unary_add' (hm.comp' h1) (idxL_polyTime' hp1 (hcap.comp' h1) hlam))

theorem tgtL_polyTime' {D e nb cap : α → ℕ} {Mx Aa : α → FMat} {t : α → FVec}
    (hD : ComputableInPolyTime D encIn encUnary) (he : ComputableInPolyTime e encIn encUnary)
    (hnb : ComputableInPolyTime nb encIn encUnary) (hcap : ComputableInPolyTime cap encIn encUnary)
    (hMx : ComputableInPolyTime Mx encIn encFMat) (hAa : ComputableInPolyTime Aa encIn encFMat)
    (ht : ComputableInPolyTime t encIn encFVec) :
    ComputableInPolyTime (fun x => tgtL ⟨p x, poly x⟩ (D x) (e x) (nb x) (cap x) (Mx x) (Aa x)
      (t x)) encIn encUnary := by
  have hD' : ComputableInPolyTime (fun x => D x + 1) encIn encUnary := unary_add' hD (const 1)
  exact idxL_polyTime' hp hcap (lamL_polyTime' hp hpoly hD hnb he hMx (listTakeWithInput
    (mulVecR_polyTime' hp hpoly hD' hD' (invMat_polyTime' hp hpoly hD' hAa) (extL_polyTime' hD ht))
    hD))

end Compositional

theorem combL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ × ℕ × LRec) × Elt =>
      combL ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encField (encPair encUnary (encPair encUnary (encPair encUnary encLRec))))
      encElt) encPermL := by
  have h1 := fst (encPair encField (encPair encUnary (encPair encUnary (encPair encUnary encLRec))))
    encElt
  have h2 := snd (encPair encField (encPair encUnary (encPair encUnary (encPair encUnary encLRec))))
    encElt
  have hL := h1.snd'.snd'.snd'.snd'
  exact listAppend' h2.fst' (lpL_polyTime' h1.fst'.fst' h1.fst'.snd' h1.snd'.fst' hL.fst'
    hL.snd'.fst' hL.snd'.snd'.fst' h1.snd'.snd'.fst' h1.snd'.snd'.snd'.fst' hL.snd'.snd'.snd'.fst'
    hL.snd'.snd'.snd'.snd' h2.snd')

/-! ### The next state -/

section Post

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))

include hp hpoly in
theorem evalL_polyTime' {n : α → ℕ} {gens : α → List FMat} {P : α → SLP}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hgens : ComputableInPolyTime gens encIn (encList encFMat))
    (hP : ComputableInPolyTime P encIn SLP.enc) :
    ComputableInPolyTime (fun x => evalL ⟨p x, poly x⟩ (n x) (gens x) (P x)) encIn
      (encList encFMat) :=
  evalL_polyTime.comp (g := fun x => (((p x, poly x), n x, gens x), P x))
    (((hp.prod hpoly).prod (hn.prod hgens)).prod hP)

variable {sg : SgPAlg} (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs)
  (encList encUnary))

include hp hpoly hsg in
theorem postL_polyTime' {D m : α → ℕ} {s : α → Elt × List Elt} {r : α → TransOut × SLP}
    (hD : ComputableInPolyTime D encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encPair encElt (encList encElt)))
    (hr : ComputableInPolyTime r encIn encTrPOut) :
    ComputableInPolyTime (fun x => postL ⟨p x, poly x⟩ sg (D x) (m x) (s x) (r x)) encIn encSt := by
  have hD' : ComputableInPolyTime (fun x => D x + 1) encIn encUnary := unary_add' hD (const 1)
  have hvals : ComputableInPolyTime (fun x => evalL ⟨p x, poly x⟩ (D x + 1)
      ((s x).2.map Prod.snd) (r x).2) encIn (encList encFMat) :=
    evalL_polyTime' hp hpoly hD' (mapWithInput (f := fun _ e => e.2) hs.snd' (snd _ _).snd')
      hr.snd'
  -- the body, on `(x, (w, ss))`
  have h1 := fst encIn (encPair encPermL encPermLs)
  have h2 := snd encIn (encPair encPermL encPermLs)
  have hss : ComputableInPolyTime (fun z : α × (List ℕ × List (List ℕ)) =>
      z.2.2.map (List.take (m z.1))) (encPair encIn (encPair encPermL encPermLs)) encPermLs :=
    mapWithInput (f := fun z l => l.take (m z.1)) h2.snd'
      (listTakeWithInput (snd _ _) ((hm.comp' h1).comp' (fst _ _)))
  have hidx : ComputableInPolyTime (fun z : α × (List ℕ × List (List ℕ)) =>
      (sg (m z.1, z.2.2.map (List.take (m z.1)))).take (m z.1 * m z.1))
      (encPair encIn (encPair encPermL encPermLs)) (encList encUnary) :=
    listTakeWithInput (hsg.comp (g := fun z : α × (List ℕ × List (List ℕ)) =>
      (m z.1, z.2.2.map (List.take (m z.1)))) ((hm.comp' h1).prod hss))
      (unary_mul' (hm.comp' h1) (hm.comp' h1))
  have g1 := fst (encPair encIn (encPair encPermL encPermLs)) encUnary
  have gi := snd (encPair encIn (encPair encPermL encPermLs)) encUnary
  have hgen : ComputableInPolyTime (fun q : (α × (List ℕ × List (List ℕ))) × ℕ =>
      (normL (m q.1.1) ((q.1.2.2.map (List.take (m q.1.1))).getD q.2 []),
        normMat ⟨p q.1.1, poly q.1.1⟩ (D q.1.1 + 1)
          (getM ⟨p q.1.1, poly q.1.1⟩ (D q.1.1 + 1)
            (evalL ⟨p q.1.1, poly q.1.1⟩ (D q.1.1 + 1) ((s q.1.1).2.map Prod.snd) (r q.1.1).2)
            (q.2 + 1))))
      (encPair (encPair encIn (encPair encPermL encPermLs)) encUnary) encElt :=
    (normL_polyTime' ((hm.comp' h1).comp' g1) (listGetDWithInput (hss.comp' g1) gi [])).prod
      (normMat_polyTime' ((hp.comp' h1).comp' g1) ((hpoly.comp' h1).comp' g1)
        ((hD'.comp' h1).comp' g1)
        (getM_polyTime' ((hp.comp' h1).comp' g1) ((hpoly.comp' h1).comp' g1)
          ((hD'.comp' h1).comp' g1) ((hvals.comp' h1).comp' g1) (unary_add' gi (const 1))))
  have hwit : ComputableInPolyTime (fun z : α × (List ℕ × List (List ℕ)) =>
      ((normL (m z.1) (mulL (m z.1) (s z.1).1.1 (z.2.1.take (m z.1))),
        matMul ⟨p z.1, poly z.1⟩ (D z.1 + 1) (s z.1).1.2
          (getM ⟨p z.1, poly z.1⟩ (D z.1 + 1)
            (evalL ⟨p z.1, poly z.1⟩ (D z.1 + 1) ((s z.1).2.map Prod.snd) (r z.1).2) 0)) : Elt))
      (encPair encIn (encPair encPermL encPermLs)) encElt :=
    (normL_polyTime' (hm.comp' h1) (mulL_polyTime' (hm.comp' h1) (hs.comp' h1).fst'.fst'
      (listTakeWithInput h2.fst' (hm.comp' h1)))).prod
      (matMul_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hD'.comp' h1) (hs.comp' h1).fst'.snd'
        (getM_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hD'.comp' h1) (hvals.comp' h1)
          (const 0)))
  have hbody := (optionSome _).comp (hwit.prod (mapWithInput (f := fun (z : α × (List ℕ × List (List ℕ))) (i : ℕ) =>
      ((normL (m z.1) ((z.2.2.map (List.take (m z.1))).getD i []),
        normMat ⟨p z.1, poly z.1⟩ (D z.1 + 1)
          (getM ⟨p z.1, poly z.1⟩ (D z.1 + 1)
            (evalL ⟨p z.1, poly z.1⟩ (D z.1 + 1) ((s z.1).2.map Prod.snd) (r z.1).2)
            (i + 1))) : Elt)) hidx hgen))
  unfold postL
  exact optionElimWithInput hr.fst' (const none) hbody

end Post

/-! ### Sizes -/

/-- A bound on the encoded size of an element in normal form. -/
def eltBound (F : FieldPres) (D m : ℕ) : ℕ := 2 * (m * (2 * m + 1)) + 1 + matBound F (D + 1)

/-- A bound on the encoded size of a state after a step. -/
def stBound (F : FieldPres) (D m : ℕ) : ℕ :=
  1 + (2 * eltBound F D m + 1 + m * m * (2 * eltBound F D m + 1))

theorem length_postL_le (F : FieldPres) (sg : SgPAlg) (D m : ℕ) (s : Elt × List Elt)
    (r : TransOut × SLP) : (encSt (postL F sg D m s r)).length ≤ stBound F D m := by
  unfold postL
  rcases r with ⟨_ | ⟨w, ss⟩, P⟩
  · simp [encSt, stBound]
  · simp only [Option.elim]
    rw [encOption_some, List.length_cons, length_encPair, length_encPair]
    have he : (encFMat (matMul F (D + 1) s.1.2 (getM F (D + 1)
        (evalL F (D + 1) (s.2.map Prod.snd) P) 0))).length ≤ matBound F (D + 1) :=
      length_encFMat_matMul F _ _ _
    have hn := length_normL_le m (mulL m s.1.1 (w.take m))
    have hl := length_encList_le encElt (((sg (m, ss.map (List.take m))).take (m * m)).map
      fun i => (normL m ((ss.map (List.take m)).getD i []), normMat F (D + 1) (getM F (D + 1)
        (evalL F (D + 1) (s.2.map Prod.snd) P) (i + 1))))
      (b := eltBound F D m) (fun e he' => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 he'
        rw [length_encPair]
        dsimp only
        have := length_normL_le m ((ss.map (List.take m)).getD i [])
        have := length_encFMat_normMat F (D + 1) (getM F (D + 1)
          (evalL F (D + 1) (s.2.map Prod.snd) P) (i + 1))
        unfold eltBound matBound
        omega)
    have hlen : (((sg (m, ss.map (List.take m))).take (m * m)).map
      fun i => (normL m ((ss.map (List.take m)).getD i []), normMat F (D + 1) (getM F (D + 1)
        (evalL F (D + 1) (s.2.map Prod.snd) P) (i + 1)))).length ≤ m * m := by
      simp
    have hmul := Nat.mul_le_mul_right (2 * eltBound F D m + 1) hlen
    dsimp only
    unfold stBound
    unfold eltBound at hl hmul ⊢
    unfold matBound at he hl hmul ⊢
    omega

/-! ### The step and the loop -/

theorem matBound_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ => matBound ⟨x.1.1, x.1.2⟩ x.2)
    (encPair encField encUnary) encUnary := by
  unfold matBound
  dsimp only
  polytime

theorem eltBound_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ => eltBound ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encUnary)) encUnary := by
  have hmb : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ =>
      matBound ⟨x.1.1, x.1.2⟩ (x.2.1 + 1)) (encPair encField (encPair encUnary encUnary)) encUnary :=
    matBound_polyTime.comp (g := fun x : (ℕ × List ℕ) × ℕ × ℕ => (x.1, x.2.1 + 1))
      ((fst _ _).prod (unary_add' (snd _ _).fst' (const 1)))
  have h2 : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ × ℕ => 2 * (x.2.2 * (2 * x.2.2 + 1)) + 1)
      (encPair encField (encPair encUnary encUnary)) encUnary := by
    polytime
  exact unary_add' h2 hmb

theorem stBound_polyTime : ComputableInPolyTime
    (fun x : Par × St => stBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.1)
    (encPair encPar encSt) encUnary := by
  have he : ComputableInPolyTime (fun x : Par × St => eltBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.1)
      (encPair encPar encSt) encUnary :=
    eltBound_polyTime.comp (g := fun x : Par × St => (x.1.1, x.1.2.2.1, x.1.2.1))
      ((fst _ _).fst'.prod ((fst _ _).snd'.snd'.fst'.prod (fst _ _).snd'.fst'))
  have hm := (fst encPar encSt).snd'.fst'
  have h1 : ComputableInPolyTime (fun x : Par × St =>
      2 * eltBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.1 + 1) (encPair encPar encSt) encUnary :=
    unary_add' (unary_mul' (const 2) he) (const 1)
  exact unary_add' (const 1) (unary_add' h1 (unary_mul' (unary_mul' hm hm) h1))

theorem rangeRev_polyTime : ComputableInPolyTime
    (fun x : Par × St => (List.range x.1.2.2.2.1.length).reverse)
    (encPair encPar encSt) (encList encUnary) := by
  polytime

section Loop

variable {tr : TrPAlg} {sg : SgPAlg} (htr : ComputableInPolyTime tr encTrPIn encTrPOut)
  (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary))

/-- The input of a layer step from a nonempty state. -/
abbrev encRIn : (Par × LRec) × (Elt × List Elt) ↪ List Bool :=
  encPair (encPair encPar encLRec) (encPair encElt (encList encElt))

include htr hsg in
theorem stepR_polyTime : ComputableInPolyTime
    (fun x : (Par × LRec) × (Elt × List Elt) => stepR tr sg x.1.1 x.1.2 x.2) encRIn encSt := by
  have h1 := fst (encPair encPar encLRec) (encPair encElt (encList encElt))
  have h2 := snd (encPair encPar encLRec) (encPair encElt (encList encElt))
  have hpar := h1.fst'
  have hL := h1.snd'
  have hp := hpar.fst'.fst'
  have hpoly := hpar.fst'.snd'
  have hm := hpar.snd'.fst'
  have hD := hpar.snd'.snd'.fst'
  have ht := hpar.snd'.snd'.snd'.snd'.fst'
  have hcap := hpar.snd'.snd'.snd'.snd'.snd'
  have hcomb : ComputableInPolyTime (fun x : (Par × LRec) × (Elt × List Elt) =>
      x.2.2.map (combL ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.2.1 x.1.1.2.2.2.2.2 x.1.1.2.1 x.1.2))
      encRIn encPermLs :=
    mapWithInput (f := fun (x : (Par × LRec) × (Elt × List Elt)) (g : Elt) =>
      combL ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.2.1 x.1.1.2.2.2.2.2 x.1.1.2.1 x.1.2 g) h2.snd'
      (combL_polyTime.comp (g := fun z : ((Par × LRec) × (Elt × List Elt)) × Elt =>
        ((z.1.1.1.1, z.1.1.1.2.2.1, z.1.1.1.2.2.2.2.2, z.1.1.1.2.1, z.1.1.2), z.2))
        ((((hp.prod hpoly).comp' (fst _ _)).prod ((hD.comp' (fst _ _)).prod
          ((hcap.comp' (fst _ _)).prod ((hm.comp' (fst _ _)).prod (hL.comp' (fst _ _)))))).prod
          (snd _ _)))
  have htgt : ComputableInPolyTime (fun x : (Par × LRec) × (Elt × List Elt) =>
      tgtL ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.2.1 x.1.2.1 x.1.2.2.1 x.1.1.2.2.2.2.2 x.1.2.2.2.2.2
        x.2.1.2 x.1.1.2.2.2.2.1) encRIn encUnary :=
    tgtL_polyTime' hp hpoly hD hL.fst' hL.snd'.fst' hcap hL.snd'.snd'.snd'.snd' h2.fst'.snd' ht
  have htrIn : ComputableInPolyTime (fun x : (Par × LRec) × (Elt × List Elt) =>
      ((x.1.1.2.1 + x.1.2.2.2.1,
        x.2.2.map (combL ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.2.1 x.1.1.2.2.2.2.2 x.1.1.2.1 x.1.2)),
        x.1.1.2.1,
        x.1.1.2.1 + tgtL ⟨x.1.1.1.1, x.1.1.1.2⟩ x.1.1.2.2.1 x.1.2.1 x.1.2.2.1 x.1.1.2.2.2.2.2
          x.1.2.2.2.2.2 x.2.1.2 x.1.1.2.2.2.2.1)) encRIn encTrPIn :=
    ((unary_add' hm hL.snd'.snd'.fst').prod hcomb).prod (hm.prod (unary_add' hm htgt))
  unfold stepR
  exact postL_polyTime' hp hpoly hsg hD hm h2 (htr.comp htrIn)

include htr hsg in
theorem stepL_polyTime : ComputableInPolyTime
    (fun q : (Par × St) × ℕ => stepL tr sg q.1.1 q.1.2 q.2)
    (encPair (encPair encPar encSt) encUnary) encSt := by
  have hR := stepR_polyTime htr hsg
  have hlay : ComputableInPolyTime (fun z : ((Par × St) × ℕ) × (Elt × List Elt) =>
      layerOf z.1.1.1 z.1.2)
      (encPair (encPair (encPair encPar encSt) encUnary) (encPair encElt (encList encElt)))
      encLRec :=
    layerOf_polyTime.comp (g := fun z : ((Par × St) × ℕ) × (Elt × List Elt) =>
      (z.1.1.1, z.1.2)) ((fst _ _).fst'.fst'.prod (fst _ _).snd')
  have hbody : ComputableInPolyTime (fun z : ((Par × St) × ℕ) × (Elt × List Elt) =>
      stepR tr sg z.1.1.1 (layerOf z.1.1.1 z.1.2) z.2)
      (encPair (encPair (encPair encPar encSt) encUnary) (encPair encElt (encList encElt)))
      encSt :=
    hR.comp (g := fun z : ((Par × St) × ℕ) × (Elt × List Elt) =>
      ((z.1.1.1, layerOf z.1.1.1 z.1.2), z.2)) (((fst _ _).fst'.fst'.prod hlay).prod (snd _ _))
  unfold stepL
  exact optionElimWithInput (fst _ _).snd' (const none) hbody

theorem length_stepL_le (tr : TrPAlg) (sg : SgPAlg) (par : Par) (st : St) (j : ℕ) :
    (encSt (stepL tr sg par st j)).length ≤ stBound ⟨par.1.1, par.1.2⟩ par.2.2.1 par.2.1 := by
  unfold stepL
  rcases st with _ | s
  · simp [encSt, stBound]
  · exact length_postL_le _ _ _ _ _ _

include htr hsg in
theorem loopL_polyTime : ComputableInPolyTime (fun x : Par × St => loopL tr sg x.1 x.2)
    (encPair encPar encSt) encSt := by
  have hgrowth : PolyBounded (fun x : Par × St => (encPair encPar encSt x).length)
      (fun x => stBound ⟨x.1.1.1, x.1.1.2⟩ x.1.2.2.1 x.1.2.1) := stBound_polyTime.polyBounded
  have hlist := rangeRev_polyTime
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encSt)
    (encP := encPar) (fst _ _) hlist (snd _ _) (stepL_polyTime htr hsg) hgrowth
    fun x st j _ => (length_stepL_le tr sg x.1 st j).trans (Nat.le_add_left _ _)

end Loop

/-! ### The whole algorithm -/

/-- The tuple encoding of the instances (that of `ATInst.enc`). -/
abbrev encATTup : ATTup ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair (encList (encList encUnary))
    (encPair encUnary (encPair (encList encFMat) (encPair (encList encFVec)
      (encPair (encList (encList encFVec)) (encPair encFVec (encPair encFVec
        (encPair encUnary encUnary)))))))))

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

theorem transL_polyTime' {D : α → ℕ} {u : α → FVec} (hD : ComputableInPolyTime D encIn encUnary)
    (hu : ComputableInPolyTime u encIn encFVec) :
    ComputableInPolyTime (fun x => transL ⟨p x, poly x⟩ (D x) (u x)) encIn encFMat :=
  affL_polyTime' hp hpoly hD (idMat_polyTime' hp hpoly hD) hu

theorem genMatL_polyTime' {D k : α → ℕ} {Lmat : α → List FMat} {c : α → List FVec}
    {u : α → FVec} (hD : ComputableInPolyTime D encIn encUnary)
    (hLmat : ComputableInPolyTime Lmat encIn (encList encFMat))
    (hc : ComputableInPolyTime c encIn (encList encFVec)) (hu : ComputableInPolyTime u encIn encFVec)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => genMatL ⟨p x, poly x⟩ (D x) (Lmat x) (c x) (u x) (k x)) encIn
      encFMat := by
  have hD' : ComputableInPolyTime (fun x => D x + 1) encIn encUnary := unary_add' hD (const 1)
  have hT := transL_polyTime' hp hpoly hD hu
  exact matMul_polyTime' hp hpoly hD' (matMul_polyTime' hp hpoly hD'
    (invMat_polyTime' hp hpoly hD' hT) (affL_polyTime' hp hpoly hD (listGetDWithInput hLmat hk [])
      (listGetDWithInput hc hk []))) hT

theorem initL_polyTime' {m D : α → ℕ} {gens : α → List (List ℕ)} {Lmat : α → List FMat}
    {c : α → List FVec} {u : α → FVec} (hm : ComputableInPolyTime m encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary) (hgens : ComputableInPolyTime gens encIn encPermLs)
    (hLmat : ComputableInPolyTime Lmat encIn (encList encFMat))
    (hc : ComputableInPolyTime c encIn (encList encFVec)) (hu : ComputableInPolyTime u encIn encFVec) :
    ComputableInPolyTime (fun x => initL ⟨p x, poly x⟩ (m x) (D x) (gens x) (Lmat x) (c x) (u x))
      encIn encSt := by
  have h1 := fst encIn encUnary
  have hi := snd encIn encUnary
  have hD' : ComputableInPolyTime (fun x => D x + 1) encIn encUnary := unary_add' hD (const 1)
  have hgen : ComputableInPolyTime (fun z : α × ℕ => ((gens z.1).getD z.2 [],
      genMatL ⟨p z.1, poly z.1⟩ (D z.1) (Lmat z.1) (c z.1) (u z.1) z.2))
      (encPair encIn encUnary) encElt :=
    (listGetDWithInput (hgens.comp' h1) hi []).prod (genMatL_polyTime' (hp.comp' h1)
      (hpoly.comp' h1) (hD.comp' h1) (hLmat.comp' h1) (hc.comp' h1) (hu.comp' h1) hi)
  unfold initL
  exact (optionSome _).comp (((range.comp' hm).prod (idMat_polyTime' hp hpoly hD')).prod
    (mapWithInput (f := fun x k => ((gens x).getD k [],
      genMatL ⟨p x, poly x⟩ (D x) (Lmat x) (c x) (u x) k))
      (range.comp' ((length_list _).comp' hgens)) hgen))

theorem targetL_polyTime' {D : α → ℕ} {u v : α → FVec}
    (hD : ComputableInPolyTime D encIn encUnary) (hu : ComputableInPolyTime u encIn encFVec)
    (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => targetL ⟨p x, poly x⟩ (D x) (u x) (v x)) encIn encFVec := by
  have hD' : ComputableInPolyTime (fun x => D x + 1) encIn encUnary := unary_add' hD (const 1)
  exact listTakeWithInput (mulVecR_polyTime' hp hpoly hD' hD'
    (invMat_polyTime' hp hpoly hD' (transL_polyTime' hp hpoly hD hu)) (extL_polyTime' hD hv)) hD

end Compositional

theorem outL_polyTime : ComputableInPolyTime outL encSt QTMTInst.encOut := by
  have h2 := snd encSt (encPair encElt (encList encElt))
  have hmap : ComputableInPolyTime (fun z : St × (Elt × List Elt) => z.2.2.map Prod.fst)
      (encPair encSt (encPair encElt (encList encElt))) encPermLs :=
    mapWithInput (f := fun (_ : St × (Elt × List Elt)) (e : Elt) => e.1) h2.snd'
      (snd (encPair encSt (encPair encElt (encList encElt))) encElt).fst'
  unfold outL
  exact optionMapWithInput (f := fun (_ : St) (s : Elt × List Elt) => (s.1.1, s.2.map Prod.fst))
    id' (h2.fst'.fst'.prod hmap)

theorem algT_polyTime {tr : TrPAlg} {sg : SgPAlg}
    (htr : ComputableInPolyTime tr encTrPIn encTrPOut)
    (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary)) :
    ComputableInPolyTime (algT tr sg) encATTup QTMTInst.encOut := by
  have h := fst (encPair encUnary (encList encUnary)) (encPair encUnary (encPair
    (encList (encList encUnary)) (encPair encUnary (encPair (encList encFMat) (encPair
      (encList encFVec) (encPair (encList (encList encFVec)) (encPair encFVec (encPair encFVec
        (encPair encUnary encUnary)))))))))
  have r := snd (encPair encUnary (encList encUnary)) (encPair encUnary (encPair
    (encList (encList encUnary)) (encPair encUnary (encPair (encList encFMat) (encPair
      (encList encFVec) (encPair (encList (encList encFVec)) (encPair encFVec (encPair encFVec
        (encPair encUnary encUnary)))))))))
  have hp := h.fst'
  have hpoly := h.snd'
  have hm := r.fst'
  have hgens := r.snd'.fst'
  have hD := r.snd'.snd'.fst'
  have hLmat := r.snd'.snd'.snd'.fst'
  have hc := r.snd'.snd'.snd'.snd'.fst'
  have hflag := r.snd'.snd'.snd'.snd'.snd'.fst'
  have hu := r.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hv := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hcap := r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hpar : ComputableInPolyTime (fun x : ATTup => ((x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.2.2.1,
      targetL ⟨x.1.1, x.1.2⟩ x.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2) : Par)) encATTup encPar :=
    h.prod (hm.prod (hD.prod (hflag.prod ((targetL_polyTime' hp hpoly hD hu hv).prod hcap))))
  have hinit := initL_polyTime' hp hpoly hm hD hgens hLmat hc hu
  exact outL_polyTime.comp ((loopL_polyTime htr hsg).comp (g := fun x : ATTup =>
    ((x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.2.2.1,
      targetL ⟨x.1.1, x.1.2⟩ x.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2),
    initL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1))
    (hpar.prod hinit))

end GroupIso.MTC.Alg
