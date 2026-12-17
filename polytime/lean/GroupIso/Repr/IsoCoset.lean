import GroupIso.Repr.CayleyPolyTime
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Isomorphism cosets of table groups

The output format of `group:main` (with the coset convention of `prelim:group-notions`): the
coset `Iso(G, H)` is empty, or it is given by one isomorphism together with generators of
`Aut(G)`, all listed by their values on `0, …, n - 1`.
-/

namespace GroupIso.CayleyTable
open Turing.MultiTapeTM

/-- An isomorphism coset: `none`, or a witness and generators of the source automorphism group,
each listed by its values. -/
abbrev IsoCosetOut := Option (List ℕ × List (List ℕ))

/-- The encoding of an isomorphism coset. -/
abbrev encIsoCosetOut : IsoCosetOut ↪ List Bool :=
  encOption (encPair (encList encUnary) (encList (encList encUnary)))

/-- The output specification of `group:main`: the output describes the full coset
`Iso(G, H) = ψ · Aut(G)`. -/
def IsoCosetSpec {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S) :
    IsoCosetOut → Prop
  | none => IsEmpty (TableIso hT hS)
  | some (φ, gens) =>
    letI := hT.group
    (∃ ψ : TableIso hT hS, Represents (n := T.length) (m := S.length) φ ψ) ∧
      ∃ auts : List (TableAut hT),
        List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT) =>
          Represents (n := T.length) (m := T.length) l σ) gens auts ∧
        Subgroup.closure {σ | σ ∈ auts} = ⊤

theorem IsoCosetSpec.isSome_iff {T S : CayleyTable} {hT : IsGroupTable T}
    {hS : IsGroupTable S} {out : IsoCosetOut} (h : IsoCosetSpec hT hS out) :
    out.isSome = true ↔ Nonempty (TableIso hT hS) := by
  match out, h with
  | none, h => simpa [IsoCosetSpec] using h
  | some _, h => simpa using ⟨h.1.choose⟩

end GroupIso.CayleyTable
