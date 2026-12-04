import GroupIso.GroupIsoSec.Main
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-!
# `thm:headline`: group isomorphism in time polynomial in the group order

`thm:headline`: given two finite groups by their Cayley tables, one can decide whether they
are isomorphic in time polynomial in the group order.

The decision problem is `groupIsoDecision`, specified classically: it is `true` exactly when
both inputs are valid group tables and the groups are isomorphic. The theorem `headline`
provides a Mathlib `Turing.TM2ComputableInPolyTime` certificate for it, with respect to the
binary encoding `encTablePair`, whose length is polynomial in the group order.
-/

namespace GroupIso
open Turing.MultiTapeTM CayleyTable

/-- The Cayley-table group isomorphism problem: both tables are valid group tables, and the
groups they define are isomorphic. -/
noncomputable def groupIsoDecision (p : CayleyTable × CayleyTable) : Bool := by
  classical
  exact decide (∃ (hT : IsGroupTable p.1) (hS : IsGroupTable p.2), Nonempty (TableIso hT hS))

/-- The algorithm: validate both tables, then test whether the coset of `group:main` is
nonempty. -/
theorem groupIsoDecision_polyTime :
    ComputableInPolyTime groupIsoDecision encTablePair encBool := by
  obtain ⟨alg, halg, hspec⟩ := group_main
  have hvalid := isGroupTableB_polyTime
  have hdec : ComputableInPolyTime
      (fun p : CayleyTable × CayleyTable =>
        isGroupTableB p.1 && isGroupTableB p.2 && (alg p).isSome) encTablePair encBool := by
    polytime
  convert hdec using 1
  funext ⟨T, S⟩
  simp only [groupIsoDecision]
  have hB : ∀ U : CayleyTable, ¬IsGroupTable U → isGroupTableB U = false := fun U hU => by
    simpa [← isGroupTableB_iff] using hU
  by_cases hT : IsGroupTable T
  · by_cases hS : IsGroupTable S
    · rw [(isGroupTableB_iff T).2 hT, (isGroupTableB_iff S).2 hS, Bool.true_and, Bool.true_and]
      apply Bool.eq_iff_iff.2
      rw [(hspec T S hT hS).isSome_iff]
      classical
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hT, hS, h⟩⟩
    · simp [hB S hS, hS]
  · simp [hB T hT, hT]

/-- **`thm:headline`**. Cayley-table group isomorphism is decided by a Mathlib
Turing machine with a fixed finite set of stacks in time polynomial in the input length. -/
theorem headline :
    Nonempty (Turing.TM2ComputableInPolyTime encTablePair encBool groupIsoDecision) :=
  let ⟨h, _⟩ := groupIsoDecision_polyTime.exists_tm2ComputableInPolyTime
  ⟨h⟩

end GroupIso
