import GroupIso.Deg2.Alg.PolyTime

/-!
# The budget of a call

The unary budget field of a call state of `rewrite:common-algorithm` (the `budget` of its
`QTMTInst`), read in polynomial time. The bounds `p^{O(d)}` of §7 are polynomial in the input
because `p^d` is at most this budget (`Pre.budget`, `RootPar.Bounds`). It is used by step R2(a)
(`Deg2/R2/Joint.lean`, the budget of the joint matrix group) and by step R4(a)
(`Deg2/R4/JointAlg.lean`, the bound on the number of cosets). This light module holds it so that
step R2 does not import the algorithms of step R4.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- The budget of a call. -/
def cbudOf (f : CallSt) : ℕ := f.1.budget

theorem cbudOf_polyTime : ComputableInPolyTime cbudOf encCallSt encUnary := by
  have h := tupleC_polyTime
  exact (show ComputableInPolyTime
    (fun f : CallSt => (QTMTInst.equivTuple f.1).2.2.2.2.2.2.2.2.2.2.2) encCallSt encUnary by
      polytime)

end GroupIso.Deg2.R4
