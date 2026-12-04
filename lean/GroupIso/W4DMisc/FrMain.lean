import GroupIso.W4DMisc.FrCat
import GroupIso.W4DMisc.FrPT
import GroupIso.Deg2.Ctrl.Main

/-!
# `transport:frames` from `transport:degree-two-evaluation`

`transport:frames` (proof of `transport:alternating-dominance-inherited-control`). The algorithm builds the instance `frInst` of
`quadratic:evaluation-problem` for `H × GL(E)` acting on `Hom(E, V ⊗ C₀)`, runs the algorithm of
`transport:degree-two-evaluation`, and projects the answer to `H` (`frOut`). Validity of the
instance is `frBase_valid`, `frShape_active` and `frCat_ok`; the projected answer is the complete
`H`-transporter by `frOut_spec`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 Turing.MultiTapeTM

/-- **The instance satisfies the hypotheses of `transport:degree-two-evaluation`.** -/
theorem frInst_valid {r κ β c C : ℕ} {I : FramesInst} (hv : I.Valid r κ β c C) :
    (frInst r c I).Valid r κ β C where
  base := frBase_valid r c I hv
  active := frShape_active r c I (frHyp_of_valid hv)
  catalogue := fun ρ' hρ' => frCat_ok r c I hv ρ' hρ'

/-- **`transport:frames`** (proof of `transport:alternating-dominance-inherited-control`), from
`transport:degree-two-evaluation`. -/
theorem frames_alg (r κ β c : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : FramesInst → TransOut,
      ComputableInPolyTime alg FramesInst.enc QTMTInst.encOut ∧
        ∀ I : FramesInst, I.Valid r κ β c C → I.Spec (alg I) := by
  obtain ⟨C₀, hC⟩ := transport_degree_two_evaluation r κ β
  refine ⟨C₀, fun C hCC => ?_⟩
  obtain ⟨ev, hpt, hspec⟩ := hC C hCC
  refine ⟨fun I => frOut c I (ev (frInst r c I)), ?_, fun I hv => ?_⟩
  · exact (frOut_polyTime c).comp (g := fun I : FramesInst => (I, ev (frInst r c I)))
      ((ComputableInPolyTime.id' (encIn := FramesInst.enc)).prod
        (hpt.comp (frInst_polyTime r c)))
  · have hH := frHyp_of_valid hv
    have := Fact.mk hH.prime
    intro ρ hρ
    exact frOut_spec r c I hH ρ hρ hv.inj_f _ (hspec _ (frInst_valid hv)
      (rhoN r c I hH.nb hH.perms hH.s_le ρ)
      (rhoN_repOK r c I hH.nb hH.perms hH.s_le ρ hH.reps_len hH.reps_row hρ) _
      (frBase_zero_cocycle r c I _))

end GroupIso.W4DMisc
