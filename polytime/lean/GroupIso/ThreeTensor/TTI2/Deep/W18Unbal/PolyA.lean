import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Alg
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Poly
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# The high-rank marked family: polynomial time of the projection

Certificates for the lists of the projection `P_{v,w}` and of the compressed contraction
(`TTI2/Deep/W18Unbal/Alg.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (dotP colL matInvP md vel vel_polyTime' dotP_polyTime' colL_polyTime'
  md_polyTime' matInvP_polyTime')

theorem nRow_polyTime : ComputableInPolyTime (fun z : ℕ × FVec × ℕ => nRow z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair QTMTInst.encFVec encUnary)) QTMTInst.encFVec := by
  unfold nRow
  polytime

theorem nVec_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FVec × FVec => nVec z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
      QTMTInst.encFVec)))) QTMTInst.encFVec := by
  have h := nRow_polyTime
  unfold nVec
  polytime

theorem nMat_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FVec => nMat z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFMat := by
  have h := nRow_polyTime
  unfold nMat
  polytime

theorem xV_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FVec × FVec × FVec => xV z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec
      (encPair QTMTInst.encFVec QTMTInst.encFVec))))) QTMTInst.encFVec := by
  have hs := GroupIso.W16Jz.solN_polyTime
  have hm := nMat_polyTime
  have hv := nVec_polyTime
  unfold xV
  polytime

theorem xVs_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FVec × FVec => xVs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec)
      QTMTInst.encFVec)))) (encList QTMTInst.encFVec) := by
  have hx := xV_polyTime
  unfold xVs
  polytime

theorem wRow_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec × ℕ => wRow z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList QTMTInst.encFVec) encUnary)) QTMTInst.encFVec := by
  unfold wRow
  polytime

theorem aMat_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × List FVec => aMat z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      (encList QTMTInst.encFVec))))) QTMTInst.encFMat := by
  unfold aMat
  polytime

theorem zMat_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × FMat => zMat z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFMat)))) QTMTInst.encFMat := by
  unfold zMat
  polytime

/-- `pMat` in a form suited to the certificates. -/
def pMat' (p dl n : ℕ) (xs : List FVec) (Z : FMat) : FMat :=
  (List.range dl).map fun t => (List.range dl).map fun c =>
    [md p ((if (t == c) = true then 1 else 0) + (p - md p (dotP p n (wRow n xs t) (colL n c Z))))]

theorem pMat_eq (p dl n : ℕ) (xs : List FVec) (Z : FMat) : pMat p dl n xs Z = pMat' p dl n xs Z := by
  simp only [pMat, pMat', beq_iff_eq]

theorem pMat_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FVec × FMat => pMat z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFVec)
      QTMTInst.encFMat)))) QTMTInst.encFMat := by
  have hw := wRow_polyTime
  simp only [pMat_eq]
  unfold pMat'
  polytime

theorem projL_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × List FVec => projL z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      (encList QTMTInst.encFVec))))) QTMTInst.encFMat := by
  have ha := aMat_polyTime
  have hz := zMat_polyTime
  have hp := pMat_polyTime
  have hi := GroupIso.Deg2.Alg2.FpA.matInvP_polyTime
  unfold projL
  polytime

theorem oVec_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × FMat × FMat => oVec z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFMat)))) QTMTInst.encFVec := by
  unfold oVec
  polytime

end GroupIso.W18Unbal
