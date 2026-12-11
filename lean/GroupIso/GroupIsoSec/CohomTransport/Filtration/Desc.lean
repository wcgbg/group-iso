import GroupIso.GroupIsoSec.CohomTransport.Filtration.Levels
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Main

/-!
# Descriptions of the transporter modulo a level

`group:reduction-to-trivial-coefficients`, `prelim:successive-equations` (`transport:successive`). The state of the top-down loop of the
reduction to trivial coefficients (`Filtration/Loop.lean`) and the input of one grade
(`CohomAlg2.gradeInst_exists`): a level `i`, an element `a` and generators `hs` describing the
transporter `T_i` modulo `W_i` (`Desc`). Moved here from `Filtration/Loop.lean`, unchanged, so
that the construction of the grade instances (`CohomTransport/Grade/`) can use it.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

/-- `(a, hs)` describes the transporter `T_i` modulo `W_i`: `hs` lists permutations generating a
subgroup of `Γ`, and for all action data and lifts of the translations, `a` lists an element
`a' ∈ T_i` with `⟨hs⟩ = {h ∈ Γ : a' h ∈ T_i}`. -/
def Desc (I : CohomTransInst) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)) : Prop :=
  PermsOK I.base.m hs ∧ genGroup I.base.m hs ≤ I.base.Γ ∧
    ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch →
      ∃ a', PermRep I.base.m a a' ∧ a' ∈ Filt.TransLevel I hQ ρ α β ch i ∧
        ∀ h ∈ I.base.Γ, (h ∈ genGroup I.base.m hs ↔ a' * h ∈ Filt.TransLevel I hQ ρ α β ch i)

/-- The encoding of the inputs `(I, i, a, hs)` of a grade. -/
noncomputable abbrev encGradeIn : CohomTransInst × ℕ × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair CohomTransInst.enc (encPair encUnary (encPair encPermL encPermLs))

end GroupIso.GroupIsoSec.CohomAlg2
