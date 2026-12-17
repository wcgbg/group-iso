import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.PolyGreedy

/-!
# The compatible field-value systems of Step T3: polynomial time

`fsAlg_polyTime`: the list algorithm `W18FMaps.fsAlg` runs in polynomial time, composed from the
certificates of its field arithmetic (`PolyArith.lean`), of its call-level pieces
(`PolyCall.lean`), of the fold constructing the field `𝕂` (`PolyFold.lean`) and of the embeddings,
tests and greedy fold (`PolyGreedy.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)

/-- **The list algorithm runs in polynomial time** (the polynomial time of the
construction of `tensor:compatible-field-quotients`: `tensor:compatible-field-quotients`, "the field and
embeddings can be constructed in `p^{O(d)}` times a polynomial in the explicit operator data", and
the construction paragraph `tensor:compatible-field-quotients`). Every step of
`fsAlg C` is linear algebra over `F_p` on spaces of polynomial dimension (`FpLA`, `envBasis`), a
call of `struct:algebra` (`Cited.ron90_quotient`, whose certificate is part of the axiom), field
arithmetic in a presented field of degree at most `cap = budget⁸` (`PolyArith.lean`), or a search
over at most `deg 𝕂` Frobenius conjugates; the two folds have bounded states: `kField` keeps a
defining polynomial of degree at most `cap` and one root in normal form per adjoined field, and
`greedy` appends one value in normal form per unit vector (`kField_polyTime`,
`greedy_polyTime`). -/
theorem fsAlg_polyTime (C : ℕ) (hC : GroupIso.W9Deep.lcC1 ≤ C) : ComputableInPolyTime (fsAlg C)
    encCallSt (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have hx := GroupIso.W9Deep.qx_polyTime.comp hI
  have hy := qy_polyTime.comp hI
  have hk := (kPoly_polyTime hC).comp hI
  have hbF := (bF_polyTime hC).comp hI
  simp only [Function.comp_def] at hp h0 hx hy hk hbF
  have hdeg : ComputableInPolyTime (fun g : CallSt => (kPres C g.1).deg) encCallSt encUnary := by
    unfold kPres FieldPres.deg
    clear hbF
    polytime
  have heps : ComputableInPolyTime (fun g : CallSt =>
      (List.range (W17FMaps.bF C g.1).length).map (fun i => regL (kPres C g.1) (epsE C g.1 i)))
      encCallSt (encList QTMTInst.encFMat) := by
    refine mapWithInput (f := fun (g : CallSt) i => regL (kPres C g.1) (epsE C g.1 i))
      (show ComputableInPolyTime (fun g : CallSt => List.range (W17FMaps.bF C g.1).length)
        encCallSt (encList encUnary) by polytime) ?_
    have he := (epsE_polyTime hC).comp (g := fun q : CallSt × ℕ => (q.1.1, q.2))
      (show ComputableInPolyTime _ (encPair encCallSt encUnary) (encPair QTMTInst.enc encUnary) by
        clear hdeg hp h0 hx hy hk hbF; polytime)
    have hp' := hp.comp (fst encCallSt encUnary)
    have hk' := hk.comp (fst encCallSt encUnary)
    simp only [Function.comp_def] at he hp' hk'
    unfold kPres
    exact regL_polyTime' hp' hk' he
  have hgr : ∀ (X : CallSt → FVec) (o1 o2 : CallSt → ℕ),
      ComputableInPolyTime X encCallSt QTMTInst.encFVec →
      ComputableInPolyTime o1 encCallSt encUnary → ComputableInPolyTime o2 encCallSt encUnary →
      ComputableInPolyTime (fun g : CallSt => (greedy C g.1 (X g) (o1 g) (o2 g)).map
        (regL (kPres C g.1))) encCallSt (encList QTMTInst.encFMat) := by
    intro X o1 o2 hX ho1 ho2
    have hG := (greedy_polyTime hC).comp (g := fun g : CallSt => (g.1, X g, o1 g, o2 g))
      (hI.prod (hX.prod (ho1.prod ho2)))
    simp only [Function.comp_def] at hG
    refine mapWithInput (f := fun (g : CallSt) e => regL (kPres C g.1) e) hG ?_
    have hp' := hp.comp (fst encCallSt encFElt)
    have hk' := hk.comp (fst encCallSt encFElt)
    simp only [Function.comp_def] at hp' hk'
    unfold kPres
    exact regL_polyTime' hp' hk' (snd _ _)
  have h1 := hgr (fun g => g.1.x) (fun _ => 1) (fun g => 1 + 2 * g.1.d 0) hx (const 1)
    (by clear hgr heps hdeg; polytime)
  have h2 := hgr (fun g => g.1.y) (fun g => 1 + g.1.d 0)
    (fun g => 1 + 2 * g.1.d 0 + g.1.d 0 * g.1.d 0) hy (by clear hgr heps hdeg h1; polytime)
    (by clear hgr heps hdeg h1; polytime)
  unfold fsAlg
  exact hdeg.prod (heps.prod (h1.prod h2))

end GroupIso.W18FMaps
