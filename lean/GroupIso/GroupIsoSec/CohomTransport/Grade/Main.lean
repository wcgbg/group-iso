import GroupIso.GroupIsoSec.CohomTransport.Grade.PolyTime

/-!
# The grade instances of the reduction to trivial coefficients

`group:reduction-to-trivial-coefficients` (in the proof of `group:h1-transport` and `group:h2-transport`). The algorithm
`gradeAlg` builds, from an instance `I` over a `p`-group, a level `i > 0` and a description
`(a, hs)` of the transporter modulo `W_i` (`CohomAlg2.Desc`), the instance of the grade
`W_i / W_{i-1}`: `gradeOne` for `j = 1` (inside `Z_B`), `gradeTwo` for `j = 2` (in coordinates of
`D_i`). `gradeInst_exists'` is `CohomAlg2.gradeInst_exists` in the standard form, with the
straight-line programs of `Cited.sims71_membership`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable

/-- **The grade instance**, by the degree. -/
def gradeAlg (memb : PermGrp × List ℕ → Option SLP) (x : GIn) : CohomTransInst :=
  if x.1.j == 1 then gradeOne memb x.1 x.2.1 x.2.2.1 x.2.2.2
  else gradeTwo memb x.1 x.2.1 x.2.2.1 x.2.2.2

theorem gradeAlg_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (gradeAlg memb) encGradeIn CohomTransInst.enc := by
  have hj : ComputableInPolyTime (fun x : GIn => x.1.j == 1) encGradeIn encBool := by
    have := fj_polyTime gIn_I
    polytime
  exact ite hj (gradeOne_polyTime hmembPT) (gradeTwo_polyTime hmembPT)

theorem gradeAlg_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (I : CohomTransInst) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)) (hI : I.Valid)
    (hP : I.IsPGroup) (hi : 0 < i) (hD : Desc I i a hs) :
    (gradeAlg memb (I, i, a, hs)).Valid ∧ (gradeAlg memb (I, i, a, hs)).j = I.j ∧
      (gradeAlg memb (I, i, a, hs)).IsPGroup ∧ (gradeAlg memb (I, i, a, hs)).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out,
          (gradeAlg memb (I, i, a, hs)).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)} out := by
  rcases hI.degree_mem with hj | hj
  · have e : gradeAlg memb (I, i, a, hs) = gradeOne memb I i a hs := by
      simp [gradeAlg, hj]
    rw [e]
    obtain ⟨h1, h2, h3, h4, h5⟩ := gradeOne_spec hmemb hI hi hD hj
    exact ⟨h1, h2, h3.2 hP, h4, h5⟩
  · have e : gradeAlg memb (I, i, a, hs) = gradeTwo memb I i a hs := by
      simp [gradeAlg, hj]
    rw [e]
    obtain ⟨h1, h2, h3, h4, h5⟩ := gradeTwo_spec hmemb hI hi hD hj
    exact ⟨h1, h2, h3.2 hP, h4, h5⟩

/-- **The grade instances** (`group:reduction-to-trivial-coefficients`), in the standard form: the statement of
`CohomAlg2.gradeInst_exists`. -/
theorem gradeInst_exists' : ∃ grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst,
    ComputableInPolyTime grade encGradeIn CohomTransInst.enc ∧
    ∀ (I : CohomTransInst) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)), I.Valid → I.IsPGroup →
      0 < i → Desc I i a hs →
      (grade (I, i, a, hs)).Valid ∧ (grade (I, i, a, hs)).j = I.j ∧
      (grade (I, i, a, hs)).IsPGroup ∧ (grade (I, i, a, hs)).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out,
          (grade (I, i, a, hs)).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)} out := by
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  exact ⟨gradeAlg memb, gradeAlg_polyTime hmembPT, gradeAlg_spec hmemb⟩

end GroupIso.GroupIsoSec.CohomAlg3
