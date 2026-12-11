import GroupIso.ThreeTensor.TTI2.Deep.T.RotTransfer
import GroupIso.ThreeTensor.TTI2.Deep.T.PolyT1

/-!
# Step T0: the permutation of the positions in polynomial time

Not a section of the paper: the rotated call `rotC` of `TTI2/Deep/T/Rot.lean` (`tensor:T0`) is a list-level edit of the call (`rotC_polyTime`), so the permutation of the positions
`reord core` is polynomial-time when `core` is (`reord_polyTime`).
-/

namespace GroupIso.W13T

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt encQT tuple_polyTime)
open GroupIso.Deg2.Alg2 (qtmtOfTuple_polyTime)
open GroupIso.W10DeepG2 (unitRows unitRows_polyTime)
open GroupIso.ThreeTensor.TTI2 (natAt natAt_polyTime)
open GroupIso.W11DeepT (TCore encTCore)

theorem rotL_polyTime {α : Type} {encα : α ↪ List Bool} (e : α) :
    ComputableInPolyTime (rotL e) (encList encα) (encList encα) := by
  unfold rotL
  polytime

theorem rotIdx_polyTime : ComputableInPolyTime
    (fun z : (ℕ × ℕ × ℕ × FVec) × ℕ => rotIdx z.1.1 z.1.2.1 z.1.2.2.1 z.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec))) encUnary)
    encUnary := by
  unfold rotIdx
  polytime

theorem rotV_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FVec => rotV z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  have hr : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × FVec => List.range (z.1 * z.2.1 * z.2.2.1))
      (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFVec)))
      (encList encUnary) := by polytime
  unfold rotV
  refine mapWithInput (f := fun (z : ℕ × ℕ × ℕ × FVec) (t : ℕ) =>
    z.2.2.2.getD (rotIdx z.1 z.2.1 z.2.2.1 t) []) hr ?_
  have hi := rotIdx_polyTime
  polytime

/-- The rotated instance in tuple form. -/
def rotIT (t : QTMTInst.Tuple) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, rotL 0 t.2.2.2.1, t.2.2.2.2.1.map (rotL []),
    [[(0, false, 0), (1, false, 0), (2, false, 0)]], [],
    unitRows (natAt t.2.2.2.1 0 * natAt t.2.2.2.1 1 * natAt t.2.2.2.1 2), [],
    rotV (natAt t.2.2.2.1 0) (natAt t.2.2.2.1 1) (natAt t.2.2.2.1 2) t.2.2.2.2.2.2.2.2.2.1,
    rotV (natAt t.2.2.2.1 0) (natAt t.2.2.2.1 1) (natAt t.2.2.2.1 2) t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2)

theorem rotI_eq (J : QTMTInst) : rotI J = QTMTInst.equivTuple.symm (rotIT (QTMTInst.equivTuple J)) := by
  rcases J with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
  simp [rotIT, rotI, QTMTInst.equivTuple, QTMTInst.d, natAt, GroupIso.ThreeTensor.TTI.rootShape]

theorem rotIT_polyTime : ComputableInPolyTime rotIT encQT encQT := by
  have hl0 := rotL_polyTime (encα := encUnary) 0
  have hl1 := rotL_polyTime (encα := QTMTInst.encFMat) []
  have hn := natAt_polyTime
  have hu := unitRows_polyTime
  have hv := rotV_polyTime
  unfold rotIT
  polytime

theorem rotI_polyTime : ComputableInPolyTime rotI QTMTInst.enc QTMTInst.enc := by
  rw [show rotI = fun J => QTMTInst.equivTuple.symm (rotIT (QTMTInst.equivTuple J)) from
    funext rotI_eq]
  exact qtmtOfTuple_polyTime.comp (g := fun J => rotIT (QTMTInst.equivTuple J))
    (rotIT_polyTime.comp tuple_polyTime)

/-- **The rotated call is computed in polynomial time.** -/
theorem rotC_polyTime : ComputableInPolyTime rotC encCallSt encCallSt := by
  have hI : ComputableInPolyTime (fun f : CallSt => rotI f.1) encCallSt QTMTInst.enc :=
    rotI_polyTime.comp (fst _ _)
  have hb : ComputableInPolyTime (fun f : CallSt => (rotL 0 f.2.1, f.2.2)) encCallSt
      GroupIso.Deg2.Alg.encBook := by
    have hl0 := rotL_polyTime (encα := encUnary) 0
    polytime
  exact hI.prod hb

/-- **The permutation of the positions of Step T0 is polynomial-time** when the algorithm of the
remaining steps is. -/
theorem reord_polyTime {core : CallSt → TCore} (hc : ComputableInPolyTime core encCallSt encTCore) :
    ComputableInPolyTime (reord core) encCallSt encTCore := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have h0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have h1 := (GroupIso.W9Deep.qdk_polyTime 1).comp hI
  have h2 := (GroupIso.W9Deep.qdk_polyTime 2).comp hI
  have hr := rotC_polyTime
  have hc1 := hc.comp hr
  have hc2 := hc.comp (hr.comp hr)
  unfold reord
  clear hr
  polytime

end GroupIso.W13T
