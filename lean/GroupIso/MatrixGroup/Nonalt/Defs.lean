import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Nonalternating groups

The predicate `GroupIso.Deg2.IsNonalternating` (not isomorphic to any alternating group), moved
unchanged from `GroupIso.Deg2.Basic` so that the proof that the classical groups in the stable
range are not alternating (`transport:structural-guarantees-recursive-data`, `thm:large-component`; the modules
`GroupIso.MatrixGroup.Nonalt.*`, moved from `GroupIso/Deg2/R2b/`) can be used by
`GroupIso.MatrixGroup` (`thm:large-component`, item 3) without importing `GroupIso.Deg2`.
`GroupIso.Deg2.Basic` imports this module, so the name is unchanged.
-/

namespace GroupIso.Deg2

universe v

/-- A group is nonalternating if it is not isomorphic to an alternating group. -/
def IsNonalternating (S : Type v) [Group S] : Prop :=
  ∀ n : ℕ, IsEmpty (S ≃* alternatingGroup (Fin n))

end GroupIso.Deg2
