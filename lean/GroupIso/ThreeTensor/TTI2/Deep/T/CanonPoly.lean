import GroupIso.ThreeTensor.TTI2.Deep.T.Canon
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.Algo.FpLinAlg.PolyTime
import GroupIso.GroupIsoSec.ModuleTransport.SocleAlg

/-!
# Step T4: the computation of the canonical common zero block is polynomial-time

Not a section of the paper: the algorithm `canon iqs` of `TTI2/Deep/T/Canon.lean` is
polynomial-time when the cited maximum-deficiency algorithm `iqs` is (`canon_polyTime`). It makes
at most `budget + 1` calls of `iqs` (one per listed functional, `GroupIsoSec.ModAlg.allVecs`), each
on an instance built by list operations, and rank and kernel computations over `F_p`.
-/

namespace GroupIso.W12T

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (elt vel matMulP matVecP elt_polyTime' vel_polyTime' matMulP_polyTime'
  matVecP_polyTime')
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_polyTime')

/-- The encoding of the inputs `(p, n, budget, Ms)`. -/
abbrev encCanIn : ℕ × ℕ × ℕ × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))

theorem flatM_polyTime : ComputableInPolyTime (fun z : ℕ × FMat => flatM z.1 z.2)
    (encPair encUnary encFMat) encFVec := by
  unfold flatM
  have h := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  polytime

theorem unflatM_polyTime : ComputableInPolyTime (fun z : ℕ × FVec => unflatM z.1 z.2)
    (encPair encUnary encFVec) encFMat := by
  unfold unflatM
  have h := GroupIso.Deg2.Alg2.FpA.vel_polyTime
  polytime

theorem basisM_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × List FMat => basisM z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary (encList encFMat))) (encList encFMat) := by
  unfold basisM
  have h1 := flatM_polyTime
  have h2 := unflatM_polyTime
  have h3 := FpLA.spanBasis_polyTime
  polytime

theorem msInst_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat => msInst z.1 z.2.1 z.2.2.1 z.2.2.2) encCanIn MatSpaceInst.enc := by
  have e : (fun z : ℕ × ℕ × ℕ × List FMat => msInst z.1 z.2.1 z.2.2.1 z.2.2.2) =
      fun z => MatSpaceInst.equivTuple.symm ((z.1, [0, 1]), z.2.1, z.2.2.2, z.2.2.1 + z.1) := rfl
  rw [e]
  have hs : ComputableInPolyTime MatSpaceInst.equivTuple.symm
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary))) MatSpaceInst.enc :=
    of_eq fun t => by simp only [MatSpaceInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  refine hs.comp (g := fun z : ℕ × ℕ × ℕ × List FMat => ((z.1, [0, 1]), z.2.1, z.2.2.2, z.2.2.1 + z.1))
    ?_
  polytime

theorem rkV_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × List FVec => rkV z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encUnary := by
  unfold rkV
  have h := FpLA.rank_polyTime
  polytime

theorem imsV_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × List FMat × List FVec => imsV z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encList encFVec))))
    (encList encFVec) := by
  unfold imsV
  have h := GroupIso.Deg2.Alg2.FpA.matVecP_polyTime
  polytime

theorem colsM_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec => colsM z.1 z.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsM
  have h := GroupIso.Deg2.Alg2.FpA.vel_polyTime
  polytime

theorem kerB_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FVec => kerB z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary encFVec)) (encList encFVec) := by
  unfold kerB
  have h := FpLA.kernel_polyTime
  polytime

section Iqs

variable {iqs : MatSpaceInst → List FVec}
  (hiqs : ComputableInPolyTime iqs MatSpaceInst.enc MatSpaceInst.encOut)
include hiqs

theorem mbn_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat => mbn iqs z.1 z.2.1 z.2.2.1 z.2.2.2) encCanIn encUnary := by
  have hp : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat => z.1) encCanIn encUnary := fst _ _
  have hn : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat => z.2.1) encCanIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hbu : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat => z.2.2.1) encCanIn encUnary :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hM : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat => z.2.2.2) encCanIn
      (encList encFMat) := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hb := basisM_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat => (z.1, z.2.1, z.2.2.2))
    (hp.prod (hn.prod hM))
  have hi := msInst_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat =>
    (z.1, z.2.1, z.2.2.1, basisM z.1 z.2.1 z.2.2.2)) (hp.prod (hn.prod (hbu.prod hb)))
  have ho := hiqs.comp hi
  have hr1 := rkV_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat =>
    (z.1, z.2.1, iqs (msInst z.1 z.2.1 z.2.2.1 (basisM z.1 z.2.1 z.2.2.2)))) (hp.prod (hn.prod ho))
  have hm := imsV_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat =>
    (z.1, z.2.1, basisM z.1 z.2.1 z.2.2.2, iqs (msInst z.1 z.2.1 z.2.2.1 (basisM z.1 z.2.1 z.2.2.2))))
    (hp.prod (hn.prod (hb.prod ho)))
  have hr2 := rkV_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat =>
    (z.1, z.2.1, imsV z.1 z.2.1 (basisM z.1 z.2.1 z.2.2.2)
      (iqs (msInst z.1 z.2.1 z.2.2.1 (basisM z.1 z.2.1 z.2.2.2))))) (hp.prod (hn.prod hm))
  exact unary_sub' (unary_add' hn hr2) hr1

/-- The parameters and a functional. -/
abbrev encPA : (ℕ × ℕ × ℕ × List FMat) × FVec ↪ List Bool := encPair encCanIn encFVec

theorem passB_polyTime : ComputableInPolyTime
    (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec =>
      passB iqs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (mbn iqs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) q.2)
    encPA encBool := by
  have hz : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.1) encPA encCanIn :=
    fst _ _
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.1.1) encPA
      encUnary := (fst _ _).comp hz
  have hn : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.1.2.1) encPA
      encUnary := (fst _ _).comp ((snd _ _).comp hz)
  have hbu : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.1.2.2.1) encPA
      encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hz))
  have hM : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.1.2.2.2) encPA
      (encList encFMat) := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hz))
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec => q.2) encPA encFVec :=
    snd _ _
  have hk := kerB_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × List FMat) × FVec =>
    (q.1.1, q.1.2.1, q.2)) (hp.prod (hn.prod ha))
  have hQ := colsM_polyTime.comp (g := fun q : (ℕ × ℕ × ℕ × List FMat) × FVec =>
    (q.1.2.1, kerB q.1.1 q.1.2.1 q.2)) (hn.prod hk)
  have hMs : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × List FMat) × FVec =>
      q.1.2.2.2.map fun B => matMulP q.1.1 q.1.2.1 B (colsM q.1.2.1 (kerB q.1.1 q.1.2.1 q.2)))
      encPA (encList encFMat) := by
    refine mapWithInput (f := fun (q : (ℕ × ℕ × ℕ × List FMat) × FVec) (B : FMat) =>
      matMulP q.1.1 q.1.2.1 B (colsM q.1.2.1 (kerB q.1.1 q.1.2.1 q.2))) hM ?_
    exact matMulP_polyTime' (hp.comp (fst _ _)) (hn.comp (fst _ _)) (snd _ _) (hQ.comp (fst _ _))
  have hm1 := (mbn_polyTime hiqs).comp (g := fun q : (ℕ × ℕ × ℕ × List FMat) × FVec =>
    (q.1.1, q.1.2.1, q.1.2.2.1,
      q.1.2.2.2.map fun B => matMulP q.1.1 q.1.2.1 B (colsM q.1.2.1 (kerB q.1.1 q.1.2.1 q.2))))
    (hp.prod (hn.prod (hbu.prod hMs)))
  have hm0 := (mbn_polyTime hiqs).comp hz
  have hl := (length_list _).comp hk
  have hs := unary_add' hm1 (unary_sub' hn hl)
  unfold passB
  exact unary_beq hs hm0

theorem goodV_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat => goodV iqs z.1 z.2.1 z.2.2.1 z.2.2.2) encCanIn
    (encList encFVec) := by
  unfold goodV
  have hl := allVecs_polyTime' (fst _ _) ((fst _ _).comp (snd _ _))
    ((fst _ _).comp ((snd _ _).comp (snd _ _))) (enc := encCanIn)
  exact filterWithInput hl (passB_polyTime hiqs)

/-- **The canonical subspace is computed in polynomial time** when the cited maximum-deficiency
algorithm is. -/
theorem canon_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat => canon iqs z.1 z.2.1 z.2.2.1 z.2.2.2) encCanIn
    (encList encFVec) := by
  have hg := goodV_polyTime hiqs
  unfold canon
  have h := FpLA.kernel_polyTime
  clear hiqs
  polytime

end Iqs

end GroupIso.W12T
