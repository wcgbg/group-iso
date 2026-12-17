import GroupIso.ThreeTensor.TTI2.Deep.G2.Defs
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.MatrixGroup.LC.CoordsPolyTime
import GroupIso.MTC.Alg.Deg1PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Step G2 for a bounded argument: polynomial time

Not a section of the paper: the presentation part of Step G2 for a bounded argument
(`g2pWith ord β`, `TTI2/Deep/G2/Defs.lean`) is computed in polynomial time when the order
algorithm `ord` is (`Cited.sims71_order`): the test builds the permutation group of the generator
matrices on the `p^{dim V_k} ≤ budget` vectors (`W3Coords.permOf_polyTime`), and the presentation
is a list-level edit of the call in tuple form.
-/

namespace GroupIso.W10DeepG2

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime)
open GroupIso.Deg2 (EvalQTMTInst CataloguePres)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.W9Deep (qp_polyTime qdims_polyTime qreps_polyTime qgens_polyTime qbudget_polyTime
  qdk_polyTime)
open GroupIso.MatrixGroup.W3Coords (permOf permOf_polyTime)
open GroupIso.MTC.Alg (sumL sumL_eq sumL_polyTime)

/-! ### The test -/

theorem genMats_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => genMats I k)
    QTMTInst.enc (encList QTMTInst.encFMat) := by
  have h := qreps_polyTime
  unfold genMats
  polytime

theorem bndB_polyTime {ord : PermGrp → ℕ} (hord : ComputableInPolyTime ord PermGrp.enc encNat)
    (β k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => bndB ord β I k) QTMTInst.enc encBool := by
  have hp := qp_polyTime
  have hdk := qdk_polyTime k
  have hb := qbudget_polyTime
  have hg := genMats_polyTime k
  have hperm := permOf_polyTime.comp (g := fun I : QTMTInst =>
    (I.field.p, I.d k, I.budget, genMats I k)) (hp.prod (hdk.prod (hb.prod hg)))
  have hl : ComputableInPolyTime (fun I : QTMTInst => ord (permOf I.field.p (I.d k) I.budget
      (genMats I k))) QTMTInst.enc encNat := hord.comp hperm
  have hsum : ComputableInPolyTime (fun I : QTMTInst => I.dims.sum) QTMTInst.enc encUnary := by
    have e : (fun I : QTMTInst => I.dims.sum) = fun I => sumL I.dims :=
      funext fun I => (sumL_eq _).symm
    rw [e]
    exact sumL_polyTime.comp qdims_polyTime
  have hr : ComputableInPolyTime (fun I : QTMTInst => I.field.p ^ (β * I.dims.sum)) QTMTInst.enc
      encNat := binary_pow' (unary_to_binary.comp hp) (unary_mul' (const β) hsum)
  unfold bndB
  exact binary_le' hl hr

/-! ### The presentation -/

/-- The underlying instance of the presentation, in tuple form. -/
def presT (t : QTMTInst.Tuple) (k : ℕ) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1 ++ [t.2.2.2.1.getD k 0], t.2.2.2.2.1.map (repK k),
    presShapeT t.2.2.2.1.length k, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2 * t.2.2.2.2.2.2.2.2.2.2.2)

theorem presBase_eq_presT (I : QTMTInst) (k : ℕ) :
    presBase I k = QTMTInst.equivTuple.symm (presT (QTMTInst.equivTuple I) k) := by
  rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [presT, presBase, QTMTInst.equivTuple, presShape, presShapeT, QTMTInst.d]

theorem sub_polyTime (i : ℕ) : ComputableInPolyTime (fun q : ℕ × ℕ => sub q.1 q.2 i)
    (encPair encUnary encUnary) encUnary := by
  have e : (fun q : ℕ × ℕ => sub q.1 q.2 i) =
      fun q => if decide (i = q.2) then q.1 else i := by
    funext q
    unfold sub
    by_cases h : i = q.2 <;> simp [h]
  rw [e]
  exact ite' (unary_eq' (const i) (snd _ _)) (fst _ _) (const i)

theorem presShapeT_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ => presShapeT q.1 q.2)
    (encPair encUnary encUnary)
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  have h0 := sub_polyTime 0
  have h1 := sub_polyTime 1
  have h2 := sub_polyTime 2
  unfold presShapeT
  polytime

theorem presT_polyTime (k : ℕ) : ComputableInPolyTime (fun t : QTMTInst.Tuple => presT t k)
    encQT encQT := by
  have hs : ComputableInPolyTime (fun t : QTMTInst.Tuple => presShapeT t.2.2.2.1.length k) encQT
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
    presShapeT_polyTime.comp (g := fun t : QTMTInst.Tuple => (t.2.2.2.1.length, k)) (by polytime)
  unfold presT repK
  polytime

theorem presBase_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => presBase I k)
    QTMTInst.enc QTMTInst.enc := by
  have e : (fun I : QTMTInst => presBase I k) =
      fun I => QTMTInst.equivTuple.symm (presT (QTMTInst.equivTuple I) k) :=
    funext fun I => presBase_eq_presT I k
  rw [e]
  exact qtmtOfTuple_polyTime.comp ((presT_polyTime k).comp tuple_polyTime)

theorem catOfTuple_polyTime : ComputableInPolyTime CataloguePres.equivTuple.symm
    (encPair encUnary (encPair (encList (encList (encList QTMTInst.encFVec)))
      (encPair (encList (encList (encList encUnary)))
        (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary)))))))
    CataloguePres.enc :=
  of_eq fun t => by simp only [CataloguePres.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem evalOfTuple_polyTime : ComputableInPolyTime EvalQTMTInst.equivTuple.symm
    (encPair QTMTInst.enc (encPair encUnary CataloguePres.enc)) EvalQTMTInst.enc :=
  of_eq fun t => by simp only [EvalQTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem unitRows_polyTime : ComputableInPolyTime unitRows encUnary (encList QTMTInst.encFVec) := by
  unfold unitRows
  have hr : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
    polytime
  exact mapWithInput (f := fun (n : ℕ) i => unitV n i) hr
    (GroupIso.Deg2.Alg2.FpA.unitV_polyTime' (fst _ _) (snd _ _))

theorem catK_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ => catK q.1 q.2)
    (encPair encUnary encUnary) CataloguePres.enc := by
  have e : (fun q : ℕ × ℕ => catK q.1 q.2) = fun q => CataloguePres.equivTuple.symm
      (1, [[unitRows q.1]], (List.range q.2).map (fun _ => [[0]]), []) := rfl
  rw [e]
  have hu : ComputableInPolyTime (fun q : ℕ × ℕ => unitRows q.1) (encPair encUnary encUnary)
      (encList QTMTInst.encFVec) := unitRows_polyTime.comp (fst _ _)
  refine catOfTuple_polyTime.comp ?_
  polytime

theorem presInst_polyTime (k : ℕ) : ComputableInPolyTime (fun I : QTMTInst => presInst I k)
    QTMTInst.enc EvalQTMTInst.enc := by
  have e : (fun I : QTMTInst => presInst I k) = fun I => EvalQTMTInst.equivTuple.symm
      (presBase I k, I.dims.length, catK (I.d k) I.gens.length) := rfl
  rw [e]
  have hb := presBase_polyTime k
  have hd := qdims_polyTime
  have hg := qgens_polyTime
  have hdk := qdk_polyTime k
  have hc : ComputableInPolyTime (fun I : QTMTInst => catK (I.d k) I.gens.length) QTMTInst.enc
      CataloguePres.enc :=
    catK_polyTime.comp (g := fun I : QTMTInst => (I.d k, I.gens.length)) (by polytime)
  have hl : ComputableInPolyTime (fun I : QTMTInst => I.dims.length) QTMTInst.enc encUnary := by
    polytime
  exact evalOfTuple_polyTime.comp (hb.prod (hl.prod hc))

/-- **The presentation part of Step G2 is computed in polynomial time.** -/
theorem g2pWith_polyTime {ord : PermGrp → ℕ} (hord : ComputableInPolyTime ord PermGrp.enc encNat)
    (β : ℕ) : ComputableInPolyTime (g2pWith ord β) encCallSt
      (encOption EvalQTMTInst.enc) := by
  have h1 : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hb : ∀ k, ComputableInPolyTime (fun f : CallSt => bndB ord β f.1 k) encCallSt encBool :=
    fun k => (bndB_polyTime hord β k).comp h1
  have hp : ∀ k, ComputableInPolyTime (fun f : CallSt => some (presInst f.1 k)) encCallSt
      (encOption EvalQTMTInst.enc) :=
    fun k => (optionSome _).comp ((presInst_polyTime k).comp h1)
  unfold g2pWith
  exact ite' (hb 0) (hp 0) (ite' (hb 1) (hp 1) (ite' (hb 2) (hp 2) (const none)))

end GroupIso.W10DeepG2
