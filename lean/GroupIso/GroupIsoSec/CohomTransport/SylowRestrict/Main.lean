import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Valid
import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.PolyTime

/-!
# Restriction from `Q` to a Sylow subgroup

`group:restriction-sylow-subgroup` (in the proof of `group:h1-transport` and
`group:h2-transport`). `sylowRestrict_exists'` is `CohomAlg2.sylowRestrict_exists` in the standard
form: the algorithm `sylowRes` with the straight-line programs of `Cited.sims71_membership`
restricts a valid instance whose group `Γ` maps the Sylow subgroup `S` onto itself to the table of
`S`. The result is valid (`sylowResI_valid`), of the same degree, over a `p`-group
(`sylowResI_isPGroup`), and its complete answers are complete answers of the input
(`sylowResI_spec`, by `group:restriction-average`); the algorithm is polynomial-time
(`sylowRes_polyTime`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open Turing.MultiTapeTM GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2

/-- **Restriction from `Q` to a Sylow subgroup** (`group:restriction-sylow-subgroup`), in the standard
form. -/
theorem sylowRestrict_exists' : ∃ res : CohomTransInst × List ℕ → CohomTransInst,
    ComputableInPolyTime res (encPair CohomTransInst.enc (encList encUnary)) CohomTransInst.enc ∧
    ∀ (J : CohomTransInst) (S : List ℕ), J.Valid →
      (∀ hQ : IsGroupTable J.base.Q, IsSylowList J hQ S) →
      (∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β → ∀ g, StabList J hQ S (β g)) →
      (res (J, S)).Valid ∧ (res (J, S)).j = J.j ∧ (res (J, S)).IsPGroup ∧
      ∀ out, (res (J, S)).Spec out → J.Spec out := by
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  refine ⟨sylowRes memb, sylowRes_polyTime hmembPT, fun J S hJ hSyl hstab => ?_⟩
  have hrho : ∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β →
      RhoOK J S (rhoL memb J S) hQ ρ := fun _ _ _ _ hA => rhoL_ok hmemb hJ S hA
  exact ⟨sylowResI_valid hJ hSyl hstab hrho, rfl,
    sylowResI_isPGroup hSyl hJ.base.prime hJ.base.table, sylowResI_spec hJ hSyl hstab hrho⟩

end GroupIso.GroupIsoSec.CohomAlg5
