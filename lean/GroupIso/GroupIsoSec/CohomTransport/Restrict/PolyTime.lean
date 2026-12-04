import GroupIso.GroupIsoSec.CohomTransport.Restrict.Size
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Instance
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.PolyTime

/-!
# The action data: polynomial time

Certificates for the operations on action data (`Restrict/Data.lean`) and for the evaluation of
the action data along straight-line programs (`evalData_polyTime`), from the generic
`slpEval_polyTime` and the size bounds of `Restrict/Size.lean`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

theorem reidx_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × ℕ => reidx x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encUnary := by
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × ℕ => x.2.2.1.getD (x.2.2.2 / x.1) 0 * x.1)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encUnary := by
    polytime
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × ℕ => x.2.2.1.getD (x.2.2.2 % x.1) 0)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encUnary := by
    polytime
  have h0 : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × ℕ => x.2.2.1.getD x.2.2.2 0)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encUnary := by
    polytime
  have hc : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × ℕ => x.2.1 == 1)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encBool := by
    polytime
  exact ite hc h0 (unary_add' h1 h2)

@[fun_prop]
theorem reidx_polyTime' {n j t : γ → ℕ} {binv : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime binv enc (encList encUnary))
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => reidx (n a) (j a) (binv a) (t a)) enc encUnary :=
  reidx_polyTime.comp (g := fun a => (n a, j a, binv a, t a)) (hn.prod (hj.prod (hb.prod ht)))

/-- The encoding of the arguments of `actC`. -/
abbrev encActIn : EPar × List ℕ × List FMat × List FMat × List FVec ↪ List Bool :=
  encPair encEPar (encPair (encList encUnary) (encPair (encList encFMat)
    (encPair (encList encFMat) (encList encFVec))))

theorem actC_polyTime : ComputableInPolyTime
    (fun x : EPar × List ℕ × List FMat × List FMat × List FVec =>
      actC x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2 x.1.2.2.2.2.1
        x.1.2.2.2.2.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encActIn (encList encFVec) := by
  unfold actC
  polytime

@[fun_prop]
theorem actC_polyTime' {par : γ → EPar} {b : γ → List ℕ} {as ais : γ → List FMat}
    {f : γ → List FVec} (hpar : ComputableInPolyTime par enc encEPar)
    (hb : ComputableInPolyTime b enc (encList encUnary))
    (has : ComputableInPolyTime as enc (encList encFMat))
    (hais : ComputableInPolyTime ais enc (encList encFMat))
    (hf : ComputableInPolyTime f enc (encList encFVec)) :
    ComputableInPolyTime (fun a => actC (par a).1 (par a).2.2.1 (par a).2.2.2.1
      (par a).2.2.2.2.2.2.1 (par a).2.2.2.2.2.2.2 (par a).2.2.2.2.1 (par a).2.2.2.2.2.1 (b a)
      (as a) (ais a) (f a)) enc (encList encFVec) :=
  actC_polyTime.comp (g := fun a => (par a, b a, as a, ais a, f a))
    (hpar.prod (hb.prod (has.prod (hais.prod hf))))

end Compositional

/-! ### The operations -/

theorem edOne_polyTime : ComputableInPolyTime edOne encEPar encEData := by
  unfold edOne
  polytime

theorem edMul_polyTime : ComputableInPolyTime (fun x : EPar × EData × EData => edMul x.1 x.2.1 x.2.2)
    (encPair encEPar (encPair encEData encEData)) encEData := by
  unfold edMul
  polytime

theorem edInv_polyTime : ComputableInPolyTime (fun x : EPar × EData => edInv x.1 x.2)
    (encPair encEPar encEData) encEData := by
  unfold edInv
  polytime

/-- **Evaluation of the action data along a straight-line program** is polynomial-time. -/
theorem slpEvalData_polyTime : ComputableInPolyTime
    (fun x : (EPar × List EData) × SLP => slpEval edOne edMul edInv x.1.1 x.1.2 x.2)
    (encPair (encPair encEPar (encList encEData)) SLP.enc) (encList encEData) := by
  refine slpEval_polyTime edOne_polyTime edMul_polyTime edInv_polyTime
    (bound := fun par => 200 * ((encEPar par).length + 1) ^ 5)
    (PolyBounded.of_forall_le 200 5 fun _ => le_rfl) (fun par => size_BE (BE_edOne par))
    (fun par a b => size_BE (BE_edMul par a b)) (fun par a => size_BE (BE_edInv par a))

end GroupIso.GroupIsoSec.CohomAlg2
