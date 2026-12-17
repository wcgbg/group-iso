import GroupIso.MTC.Leaves.W8.ListForm
import GroupIso.MTC.Leaves.CoordsPolyTime
import GroupIso.MTC.Alg.ArithPolyTime

/-!
# `A^{σt}` in coordinates: polynomial time

`conjTL_polyTime`. Moved unchanged from `SQFixedPolyTime.lean`.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Leaves GroupIso.FqLA GroupIso.MTC.Alg Turing.MultiTapeTM

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem conjTL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FVec × FMat => conjTL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encFVec encFMat)))
    encFMat := by
  unfold conjTL FieldPres.deg
  polytime

@[fun_prop]
theorem conjTL_polyTime' {p n : γ → ℕ} {poly : γ → List ℕ} {sig : γ → FVec} {A : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hs : ComputableInPolyTime sig enc encFVec)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun c => conjTL ⟨p c, poly c⟩ (n c) (sig c) (A c)) enc encFMat :=
  conjTL_polyTime.comp (g := fun c => ((p c, poly c), n c, sig c, A c))
    ((hp.prod hpoly).prod (hn.prod (hs.prod hA)))

end PolyTime

end GroupIso.W8MTC
