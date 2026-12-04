import GroupIso.ThreeTensor.TTI2.Deep.T.SubTr
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyFind
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Step T4: subspace transport in an argument is polynomial-time

Not a section of the paper: `subTr fr I k Y Y'` (`TTI2/Deep/T/SubTr.lean`) is computed in
polynomial time when the algorithm `fr` of `transport:frames` is (`subTr_polyTime`, for a fixed
module `k`): the instance `frI` is a list-level edit of the call.
-/

namespace GroupIso.W12T

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (FramesInst CataloguePres)
open GroupIso.W11DeepT (cat0)

/-- The instance of `transport:frames` in tuple form. -/
def frT (I : QTMTInst) (k : ℕ) (B B' : List FVec) : FramesInst.Tuple :=
  (I.field.p, I.m, I.gens, I.dims, I.reps, I.dims.length, cat0, k, [[]], u0, [], B.length,
    colsR (I.d k) B, colsR (I.d k) B', I.budget)

theorem framesOfTuple_polyTime : ComputableInPolyTime FramesInst.equivTuple.symm
    (encPair encUnary (encPair encUnary (encPair (encList (encList encUnary))
      (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
        (encPair encUnary (encPair CataloguePres.enc (encPair encUnary
          (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
            (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
              (encPair encUnary (encPair QTMTInst.encFMat
                (encPair QTMTInst.encFMat encUnary))))))))))))))
    FramesInst.enc :=
  of_eq fun t => by simp only [FramesInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem colsR_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec => colsR z.1 z.2)
    (encPair encUnary (encList QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold colsR
  have h := GroupIso.Deg2.Alg2.FpA.vel_polyTime
  polytime

/-- The encoding of the inputs `(I, Y, Y')`. -/
noncomputable abbrev encSub : QTMTInst × List FVec × List FVec ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec))

theorem frI_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => frI z.1 k z.2.1 z.2.2) encSub FramesInst.enc := by
  have e : (fun z : QTMTInst × List FVec × List FVec => frI z.1 k z.2.1 z.2.2) =
      fun z => FramesInst.equivTuple.symm (frT z.1 k z.2.1 z.2.2) := rfl
  rw [e]
  refine framesOfTuple_polyTime.comp ?_
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec × List FVec => z.1) encSub
      QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hg := GroupIso.W9Deep.qgens_polyTime.comp hI
  have hd := GroupIso.W9Deep.qdims_polyTime.comp hI
  have hr := GroupIso.W9Deep.qreps_polyTime.comp hI
  have hb := GroupIso.W9Deep.qbudget_polyTime.comp hI
  have hk := (GroupIso.W9Deep.qdk_polyTime k).comp hI
  have hc := colsR_polyTime
  unfold frT
  clear hI
  polytime

section Fr

variable {fr : FramesInst → TransOut} (hfr : ComputableInPolyTime fr FramesInst.enc QTMTInst.encOut)
include hfr

/-- **Subspace transport in the module `k` is polynomial-time** when the algorithm of
`transport:frames` is. -/
theorem subTr_polyTime (k : ℕ) : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × List FVec => subTr fr z.1 k z.2.1 z.2.2) encSub
    QTMTInst.encOut := by
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec × List FVec => z.1) encSub
      QTMTInst.enc := fst _ _
  have hp := GroupIso.W9Deep.qp_polyTime.comp hI
  have hk := (GroupIso.W9Deep.qdk_polyTime k).comp hI
  have hsb := FpLA.spanBasis_polyTime
  have hB := hsb.comp (g := fun z : QTMTInst × List FVec × List FVec =>
    (z.1.field.p, z.1.d k, z.2.1)) (hp.prod (hk.prod ((fst _ _).comp (snd _ _))))
  have hB' := hsb.comp (g := fun z : QTMTInst × List FVec × List FVec =>
    (z.1.field.p, z.1.d k, z.2.2)) (hp.prod (hk.prod ((snd _ _).comp (snd _ _))))
  have hf := hfr.comp ((frI_polyTime k).comp (g := fun z : QTMTInst × List FVec × List FVec =>
    (z.1, FpLA.spanBasis z.1.field.p (z.1.d k) z.2.1, FpLA.spanBasis z.1.field.p (z.1.d k) z.2.2))
    (hI.prod (hB.prod hB')))
  have hl1 := (length_list _).comp hB
  have hl2 := (length_list _).comp hB'
  unfold subTr
  exact ite' (unary_beq hl1 hl2) hf (const _)

end Fr

end GroupIso.W12T
