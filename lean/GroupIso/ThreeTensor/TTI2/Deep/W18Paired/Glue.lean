import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Main
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Poly

/-!
# The patterns with at least two pairs: the dispatch

The algorithm of the patterns with at least two paired pairs of `tensor:affine-reduction`
(`tensor:affine-reduction`) from an algorithm `algR` for the inputs whose source and target both lie
outside the explicitly tested domain of `TTI2/Deep/W18Paired/Main.lean`:

* `pairedWith C algR`: the output of the explicitly tested domain when the source lies in it
  (`W18Paired.extM_ok`), emptiness when only the target lies in it (`W18Paired.emptyM_ok`), and
  `algR` otherwise;
* `pairedWith_ok`: `pairedWith C algR` meets `W16Pair.ExtOK` when `algR` does on the inputs
  outside the domain;
* `pairedWith_polyTime`: it is computed in polynomial time when `algR` is.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (lcC1 tCall zDim qp_polyTime qdk_polyTime qx_polyTime)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Pair (ExtOut encExtOut ExtOK pairB)
open GroupIso.W17Bal (emptyExt encIT pairBal_polyTime)
open GroupIso.Deg2.Alg2.FpA (vel md)

/-- **The patterns with at least two pairs from `algR`** (`tensor:affine-reduction`). -/
noncomputable def pairedWith (C : ℕ) (algR : CallSt → ExtOut) (g : CallSt) : ExtOut :=
  if inOmM C g.1 g.1.x then extM C g else if inOmM C g.1 g.1.y then emptyExt else algR g

/-- **The patterns with at least two pairs are correct** when `algR` is correct on the inputs
whose source and target lie outside the explicitly tested domain. -/
theorem pairedWith_ok {C : ℕ} (hC : lcC1 ≤ C) {algR : CallSt → ExtOut} {R : TRoot} {f : CallSt}
    (hf : G7Hyp R C f)
    (hR : inOmM C (tCall C f).1 (tCall C f).1.x = false →
      inOmM C (tCall C f).1 (tCall C f).1.y = false → ExtOK R C f (algR (tCall C f))) :
    ExtOK R C f (pairedWith C algR (tCall C f)) := by
  unfold pairedWith
  by_cases hx : inOmM C (tCall C f).1 (tCall C f).1.x = true
  · rw [ite_eq_left hx]
    exact extM_ok hC hf hx
  · rw [ite_eq_right hx]
    by_cases hy : inOmM C (tCall C f).1 (tCall C f).1.y = true
    · rw [ite_eq_left hy]
      exact emptyM_ok hC hf (by simpa using hx) hy
    · rw [ite_eq_right hy]
      exact hR (by simpa using hx) (by simpa using hy)

variable {C : ℕ} (hC : lcC1 ≤ C)
include hC

theorem inOmM_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => inOmM C z.1 z.2) encIT encBool := by
  have hp : ∀ i, ComputableInPolyTime (fun z : QTMTInst × FVec => pairB C z.1 i) encIT encBool :=
    fun i => (pairBal_polyTime hC i).comp (fst _ _)
  have hin := inOmP_polyTime hC
  have hb : ComputableInPolyTime (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
      (!q.1 || q.2.1) && (!q.2.2.1 || q.2.2.2.1) && (!q.2.2.2.2.1 || q.2.2.2.2.2))
      (encPair encBool (encPair encBool (encPair encBool (encPair encBool
        (encPair encBool encBool))))) encBool := by polytime
  unfold inOmM
  exact hb.comp (g := fun z : QTMTInst × FVec => (pairB C z.1 0, inOmP C z.1 0 z.2,
      pairB C z.1 1, inOmP C z.1 1 z.2, pairB C z.1 2, inOmP C z.1 2 z.2))
    ((hp 0).prod ((hin 0).prod ((hp 1).prod ((hin 1).prod ((hp 2).prod (hin 2))))))

theorem piEnt_polyTime (i : ℕ) : ComputableInPolyTime
    (fun y : (QTMTInst × FVec) × ℕ => piEnt C y.1.1 i y.1.2 y.2) (encPair encIT encUnary)
    encUnary := by
  have hp : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => pairB C y.1.1 i)
      (encPair encIT encUnary) encBool := (pairBal_polyTime hC i).comp ((fst _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => vel (piLP C y.1.1 i y.1.2) y.2)
      (encPair encIT encUnary) encUnary :=
    GroupIso.Deg2.Alg2.FpA.vel_polyTime' ((piLP_polyTime hC i).comp (fst _ _)) (snd _ _)
  unfold piEnt
  exact ComputableInPolyTime.ite hp hv (const _)

theorem piLM_polyTime :
    ComputableInPolyTime (fun z : QTMTInst × FVec => piLM C z.1 z.2) encIT encFVec := by
  have hI : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ => y.1.1)
      (encPair encIT encUnary) QTMTInst.enc := (fst _ _).comp (fst _ _)
  have h3 : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by polytime
  have hs : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      piEnt C y.1.1 0 y.1.2 y.2 + piEnt C y.1.1 1 y.1.2 y.2 + piEnt C y.1.1 2 y.1.2 y.2)
      (encPair encIT encUnary) encUnary :=
    h3.comp (g := fun y : (QTMTInst × FVec) × ℕ =>
      (piEnt C y.1.1 0 y.1.2 y.2, piEnt C y.1.1 1 y.1.2 y.2, piEnt C y.1.1 2 y.1.2 y.2))
      ((piEnt_polyTime hC 0).prod ((piEnt_polyTime hC 1).prod (piEnt_polyTime hC 2)))
  have he : ComputableInPolyTime (fun y : (QTMTInst × FVec) × ℕ =>
      md y.1.1.field.p (piEnt C y.1.1 0 y.1.2 y.2 + piEnt C y.1.1 1 y.1.2 y.2 +
        piEnt C y.1.1 2 y.1.2 y.2)) (encPair encIT encUnary) encUnary :=
    GroupIso.Deg2.Alg2.FpA.md_polyTime' (qp_polyTime.comp hI) hs
  have hD : ComputableInPolyTime (fun z : QTMTInst × FVec => zDim z.1) encIT encUnary := by
    have h0 := (qdk_polyTime 0).comp (fst QTMTInst.enc encFVec)
    have h1 := (qdk_polyTime 1).comp (fst QTMTInst.enc encFVec)
    have h2 := (qdk_polyTime 2).comp (fst QTMTInst.enc encFVec)
    exact GroupIso.MatrixGroup.LCLinks.mulU_polyTime'
      (GroupIso.MatrixGroup.LCLinks.mulU_polyTime' h0 h1) h2
  unfold piLM
  exact mapWithInput (f := fun (z : QTMTInst × FVec) w =>
      [md z.1.field.p (piEnt C z.1 0 z.2 w + piEnt C z.1 1 z.2 w + piEnt C z.1 2 z.2 w)])
    ((by polytime : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary
      (encList encUnary)).comp hD)
    ((by polytime : ComputableInPolyTime (fun n : ℕ => [n]) encUnary (encList encUnary)).comp he)

/-- **The patterns with at least two pairs are computed in polynomial time** when `algR` is. -/
theorem pairedWith_polyTime {algR : CallSt → ExtOut}
    (hR : ComputableInPolyTime algR encCallSt encExtOut) :
    ComputableInPolyTime (pairedWith C algR) encCallSt encExtOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hxI : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.x)) encCallSt encIT :=
    hI.prod (qx_polyTime.comp hI)
  have hyI : ComputableInPolyTime (fun g : CallSt => (g.1, g.1.y)) encCallSt encIT :=
    hI.prod (GroupIso.W15Alt.qy_polyTime.comp hI)
  have hin := inOmM_polyTime hC
  have hpi := piLM_polyTime hC
  have hx := hin.comp hxI
  have hy := hin.comp hyI
  have hE : ComputableInPolyTime (extM C) encCallSt encExtOut := by
    have h0 : ComputableInPolyTime (fun _ : CallSt => (none : Option GroupIso.W14G7P.AltOut))
        encCallSt (encOption GroupIso.W14G7P.encAlt) := const _
    exact h0.prod (hy.prod ((hpi.comp hxI).prod (hpi.comp hyI)))
  have h0 : ComputableInPolyTime (fun _ : CallSt => emptyExt) encCallSt encExtOut := const _
  unfold pairedWith
  exact ComputableInPolyTime.ite hx hE (ComputableInPolyTime.ite hy h0 hR)

end GroupIso.W18Paired
