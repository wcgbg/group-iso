import GroupIso.ThreeTensor.TTI2.Deep.T.Plan
import GroupIso.ThreeTensor.TTI2.Deep.G1.PolyG1

/-!
# Steps T0–T4: polynomial time of the restricted comparisons

Not a section of the paper: the local output of a family of candidate cosets (`locT`) and the
trivial fibre (`fibT`) are polynomial-time (`locT_polyTime`, `fibT_polyTime`), from the fibre
instance (`Deg2.Alg2.fibInst_polyTime`, with the cited membership algorithm) and the layer
comparisons of Step G1 (`W4Deep.childInst_polyTime`).
-/

namespace GroupIso.W11DeepT

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.Deg2.Alg2 (fibInst encFibI fibInst_polyTime)
open GroupIso.ThreeTensor.TTI (TLoc encTLoc FibIn encFibIn TPlan encTPlan)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_polyTime f1_polyTime qN_polyTime childInst childInst_polyTime
  qd_polyTime CPar encCPar)
open GroupIso.GroupIsoSec.ModAlg (idMatL idMatL_polyTime')

/-- The encoding of a family of candidate cosets with the call. -/
noncomputable abbrev encCos : CallSt × List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encCallSt (encPair encPermLs encPermLs)

theorem augI_polyTime : ComputableInPolyTime augI QTMTInst.enc QTMTInst.enc := by
  have hd := qd_polyTime 0
  have hB := idMatL_polyTime' hd
  have hc : ComputableInPolyTime (fun J : QTMTInst =>
      ((J, 0, J.d 0, idMatL (J.d 0), idMatL (J.d 0)) : CPar)) QTMTInst.enc encCPar :=
    ComputableInPolyTime.id'.prod ((const _).prod (hd.prod (hB.prod hB)))
  exact (childInst_polyTime 0).comp (g := fun J : QTMTInst =>
    ((J, 0, J.d 0, idMatL (J.d 0), idMatL (J.d 0)) : CPar)) hc

/-- The restricted comparison with the original spaces listed, as a function of the call, the
generators and the representative. -/
theorem qT_polyTime : ComputableInPolyTime
    (fun z : (CallSt × List (List ℕ)) × List ℕ => qT z.1.1 z.1.2 z.2)
    (encPair (encPair encCallSt encPermLs) encPermL) encCallSt := by
  have hf : ComputableInPolyTime (fun z : (CallSt × List (List ℕ)) × List ℕ => z.1.1.1)
      (encPair (encPair encCallSt encPermLs) encPermL) QTMTInst.enc :=
    f1_polyTime.comp ((fst _ _).comp (fst _ _))
  have hJ : ComputableInPolyTime (fun z : (CallSt × List (List ℕ)) × List ℕ =>
      fibInst membA z.1.1.1 z.1.1.1.N z.2 z.1.2)
      (encPair (encPair encCallSt encPermLs) encPermL) QTMTInst.enc :=
    (fibInst_polyTime membA_polyTime).comp (g := fun z : (CallSt × List (List ℕ)) × List ℕ =>
      (z.1.1.1, z.1.1.1.N, z.2, z.1.2))
      (hf.prod ((qN_polyTime.comp hf).prod ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
  have hb : ComputableInPolyTime (fun z : (CallSt × List (List ℕ)) × List ℕ => z.1.1.2)
      (encPair (encPair encCallSt encPermLs) encPermL) GroupIso.Deg2.Alg.encBook :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  exact (augI_polyTime.comp hJ).prod hb

theorem planT_polyTime : ComputableInPolyTime (fun z : CallSt × List (List ℕ) × List (List ℕ) =>
    planT z.1 z.2.1 z.2.2) encCos encTPlan := by
  have hus : ComputableInPolyTime (fun z : CallSt × List (List ℕ) × List (List ℕ) => z.2.1)
      encCos encPermLs := (fst _ _).comp (snd _ _)
  have hq := mapWithInput (f := fun (z : CallSt × List (List ℕ) × List (List ℕ)) (u : List ℕ) =>
    qT z.1 z.2.2 u) hus
    (qT_polyTime.comp (g := fun p : (CallSt × List (List ℕ) × List (List ℕ)) × List ℕ =>
      ((p.1.1, p.1.2.2), p.2))
      ((((fst _ _).comp (fst _ _)).prod ((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod
        (snd _ _)))
  exact hus.prod hq

theorem locT_eq (z : CallSt × List (List ℕ) × List (List ℕ)) :
    locT z.1 z.2.1 z.2.2 =
      if 0 < z.2.1.length then (some (planT z.1 z.2.1 z.2.2), none) else (none, none) := by
  unfold locT
  by_cases h : z.2.1.length = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

/-- **The local output of a family of candidate cosets is polynomial-time.** -/
theorem locT_polyTime : ComputableInPolyTime (fun z : CallSt × List (List ℕ) × List (List ℕ) =>
    locT z.1 z.2.1 z.2.2) encCos encTLoc := by
  have hp := planT_polyTime
  have h : ComputableInPolyTime (fun z : CallSt × List (List ℕ) × List (List ℕ) =>
      if 0 < z.2.1.length then ((some (planT z.1 z.2.1 z.2.2), none) : TLoc)
      else ((none, none) : TLoc)) encCos encTLoc := by
    polytime
  rw [show (fun z : CallSt × List (List ℕ) × List (List ℕ) => locT z.1 z.2.1 z.2.2) = _ from
    funext locT_eq]
  exact h

/-- **The trivial fibre of a candidate coset is polynomial-time.** -/
theorem fibT_polyTime : ComputableInPolyTime fibT encFibIn encCallSt := by
  have h1 := (fst _ _).comp trivFib_polyTime
  have h2 : ComputableInPolyTime (fun x : FibIn => x.1.2) encFibIn GroupIso.Deg2.Alg.encBook :=
    (snd _ _).comp (fst _ _)
  exact h1.prod h2

end GroupIso.W11DeepT
