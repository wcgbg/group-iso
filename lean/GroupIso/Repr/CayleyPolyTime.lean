import GroupIso.Repr.Cayley
import CslibFrontier.Tactic.PolyTime

/-!
# Encodings of Cayley tables and polynomial-time validity checking

Tables are encoded as framed lists of framed lists of unary numbers. A table of order `n` has
encoded length `Θ(n³)`, so time polynomial in the encoded length is time polynomial in `n`.
-/

namespace GroupIso.CayleyTable
open Turing.MultiTapeTM

/-- The encoding of a Cayley table. -/
abbrev encTable : CayleyTable ↪ List Bool := encList (encList encUnary)

/-- The encoding of a pair of Cayley tables, the input of `thm:headline`. -/
abbrev encTablePair : CayleyTable × CayleyTable ↪ List Bool := encPair encTable encTable

theorem mulD_polyTime : ComputableInPolyTime
    (fun p : CayleyTable × ℕ × ℕ => p.1.mulD p.2.1 p.2.2)
    (encPair encTable (encPair encUnary encUnary)) encUnary := by
  unfold mulD
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []) (by polytime) 0

@[fun_prop]
theorem mulD_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable} {a b : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => (T x).mulD (a x) (b x)) enc encUnary :=
  mulD_polyTime.comp (hT.prod (ha.prod hb))

theorem rowsOKB_polyTime : ComputableInPolyTime rowsOKB encTable encBool := by
  polytime [rowsOKB]

theorem assocB_polyTime : ComputableInPolyTime assocB encTable encBool := by
  polytime [assocB]

theorem identityInverseB_polyTime : ComputableInPolyTime identityInverseB encTable encBool := by
  polytime [identityInverseB]

theorem isGroupTableB_polyTime : ComputableInPolyTime isGroupTableB encTable encBool := by
  have := rowsOKB_polyTime; have := assocB_polyTime; have := identityInverseB_polyTime
  polytime [isGroupTableB]

end GroupIso.CayleyTable
