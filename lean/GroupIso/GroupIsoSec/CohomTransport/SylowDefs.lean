import GroupIso.GroupIsoSec.Problems
import Mathlib.GroupTheory.Sylow

/-!
# Sylow subgroups of the table group of an instance

`group:restriction-sylow-subgroup` (in the proof of `group:h1-transport` and `group:h2-transport`). The predicates
on a listed subset `S` of the table group `Q` of an instance of `group:cohomology-problem` used by
the split along a Sylow subgroup (`CohomTransport/SylowSplit.lean`): `S` is a Sylow `p`-subgroup
(`IsSylowList`), and an automorphism maps `S` onto itself (`StabList`). Moved here from
`SylowSplit.lean`, unchanged, so that the algorithms of `CohomTransport/SylowAlg/` can use them.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open GroupIso.CayleyTable

/-- The listed elements of `Q` form a Sylow `p`-subgroup. -/
def IsSylowList (I : CohomTransInst) (hQ : IsGroupTable I.base.Q) (S : List ℕ) : Prop :=
  letI := hQ.group
  ∃ P : Sylow I.base.p (TableGroup I.base.Q), ∀ q : TableGroup I.base.Q, q ∈ P ↔ q.1 ∈ S

/-- The automorphism `e` of `Q` maps the listed subset `S` onto itself. -/
def StabList (I : CohomTransInst) (hQ : IsGroupTable I.base.Q) (S : List ℕ) (e : TableAut hQ) :
    Prop :=
  ∀ q : TableGroup I.base.Q, q.1 ∈ S ↔ (e q).1 ∈ S

end GroupIso.GroupIsoSec.CohomAlg2
