import GroupIso.Classical.F2ClCoh.InsAlg
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# Polynomial time of the list algorithms of `tensor:insertion-support` (iii): building blocks

Certificates for `subE`, `kronQ`, `invQ`, `homQ` (`InsAlg.lean`), each with a composed form.
The field is encoded as `(p, poly)` (`FqLA.encField`) and all numbers in unary.

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem subE_polyTime' {p : α → ℕ} {poly : α → List ℕ} {a b : α → FElt}
    (hp : ComputableInPolyTime p encIn encUnary)
    (_hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn encFElt) (hb : ComputableInPolyTime b encIn encFElt) :
    ComputableInPolyTime (fun x => subE ⟨p x, poly x⟩ (a x) (b x)) encIn encFElt := by
  unfold subE negE
  have hp1 : ComputableInPolyTime (fun x => p x - 1) encIn encUnary := by
    clear ha hb _hpoly
    polytime
  exact addE_polyTime' ha (scaleE_polyTime' hp1 hb)

end Compositional

theorem kronQ_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FMat × FMat =>
      kronQ ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))) encFMat := by
  unfold kronQ
  polytime

theorem invRows_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FMat => invRows ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair encField (encPair encUnary (encList encFMat))) encFMat := by
  unfold invRows
  polytime

theorem hRows_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × List (FMat × FMat) => hRows ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair encField (encPair encUnary (encPair encUnary (encList (encPair encFMat encFMat)))))
    encFMat := by
  unfold hRows hRow
  polytime

theorem jCols_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FVec × List FVec × List FVec =>
      jCols z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
      (encPair (encList encFVec) (encList encFVec)))))) (encList encFVec) := by
  unfold jCols col1 col2 col3
  polytime

theorem colMat_polyTime : ComputableInPolyTime (fun z : ℕ × List FVec => colMat z.1 z.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colMat
  polytime

/-- `v.getD i []`, opaque to `simp` (for the `polytime` tactic). -/
def vget (v : FVec) (i : ℕ) : FElt := v.getD i []

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem vget_polyTime' {v : α → FVec} {i : α → ℕ} (hv : ComputableInPolyTime v encIn encFVec)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => vget (v x) (i x)) encIn encFElt :=
  listGetDWithInput hv hi []

end Compositional

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem kronQ_polyTime' {p a b : α → ℕ} {poly : α → List ℕ} {A B : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hB : ComputableInPolyTime B encIn encFMat) :
    ComputableInPolyTime (fun x => kronQ ⟨p x, poly x⟩ (a x) (b x) (A x) (B x)) encIn encFMat :=
  kronQ_polyTime.comp (g := fun x => ((p x, poly x), a x, b x, A x, B x))
    ((hp.prod hpoly).prod (ha.prod (hb.prod (hA.prod hB))))

theorem invQ_polyTime' {p c : α → ℕ} {poly : α → List ℕ} {Cs : α → List FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encUnary)
    (hCs : ComputableInPolyTime Cs encIn (encList encFMat)) :
    ComputableInPolyTime (fun x => invQ ⟨p x, poly x⟩ (c x) (Cs x)) encIn (encList encFVec) := by
  have hR := invRows_polyTime.comp (g := fun x => ((p x, poly x), c x, Cs x))
    ((hp.prod hpoly).prod (hc.prod hCs))
  exact kernel_polyTime' hp hpoly ((length_list _).comp hR) hc hR

theorem homQ_polyTime' {p c d : α → ℕ} {poly : α → List ℕ} {ACs : α → List (FMat × FMat)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hACs : ComputableInPolyTime ACs encIn (encList (encPair encFMat encFMat))) :
    ComputableInPolyTime (fun x => homQ ⟨p x, poly x⟩ (c x) (d x) (ACs x)) encIn
      (encList encFVec) := by
  have hR := hRows_polyTime.comp (g := fun x => ((p x, poly x), c x, d x, ACs x))
    ((hp.prod hpoly).prod (hc.prod (hd.prod hACs)))
  exact kernel_polyTime' hp hpoly ((length_list _).comp hR) (unary_mul' hc hd) hR

end Compositional

end GroupIso.F2ClCoh
