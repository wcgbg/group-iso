import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.Classical.Alg.Cogen.W8.TwoSpec
import GroupIso.Classical.Alg.Cogen.W8.TwoPolyTime
import GroupIso.Classical.Alg.Cogen.W8.TwoTarget

/-!
# Step 1 of `family:representation-reduction` in characteristic two: the remaining sub-step

The characteristic-two construction of the proof of `family:representation-reduction`
(`family:representation-reduction`) has four parts: the embedding into the injective cogenerator
`I = I_lin ⊕ I_rem` (`family:representation-reduction`), the projection `π = 0 ⊕ π_rem : I → E` with `H^1(D, E) = 0`
(`family:representation-reduction`), the target coordinates of `E` (`family:representation-reduction`), and the kernel presentation
(`family:representation-reduction`). The last part, the computation of the decomposition `ker π ≅ ⊕_λ U_λ ⊗ F_p^{m_λ}`
once `ker π` is known to be a direct sum of natural, dual and trivial modules, is proved
(`W7Cogen.kerPres_alg`, `Classical/Alg/Cogen/W7/`). The first three parts, together with the
identification of `ker π` as a direct sum of natural, dual and trivial modules (`family:representation-reduction`), are
`twoModel_core` below.

`twoModel_core` is proved (wave 8, `Classical/Alg/Cogen/W8/`) from the algorithmic sub-step
`W8Cogen.twoTarget_alg`, the computation of the target model `E` with its explicit coordinates and
the kernel property. The Lean statement asks for cogeneration of `Q = N/P`, not for an injective
`I`, so the proof takes `I = Q` and for `π` the stack of a basis of all admissible maps `Q → E`
(`W8Cogen.twoOut`), as in `family:cogenerator`.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical Turing.MultiTapeTM

/-- **The characteristic-two construction apart from the kernel presentation** (`family:representation-reduction`). For `p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`), compute
`I = I_lin ⊕ I_rem` containing a copy of every indecomposable injective of the joint enveloping
algebra of `M` (`family:representation-reduction`: `family:binary-images` with the explicit models of
`family:gl-square`, `family:sp-injectives`, `family:su-square`, `family:orthogonal-image` and
`family:binary-adjoint`, and `family:cogenerator`), so that `I` cogenerates `Q = N/P`
(`ReprRedInst.Cogenerates`); the projection `π = 0 ⊕ π_rem : I → E` onto characteristic-two
target models (`family:representation-reduction`: the identity on the nonorthogonal injectives, the maps of
`family:orthogonal-projection` on the orthogonal ones, the trace relation `R₀`, with
`H^1(D, E) = 0` by `family:binary-acyclic`, `family:orthogonal-h1` and
`family:product-cocycles`); and the explicit coordinates of `E` (`family:representation-reduction`,
`ReprRedInst.ModelOK`). The answer satisfies the specification apart from `ι` for some kernel
presentation: `ker π = I_lin ⊕ ker π_rem` is a direct sum of natural, dual, Frobenius-twisted
natural (over `F_p`, isomorphic to natural) and trivial modules (`family:representation-reduction`: "The
preceding explicit maps identify `ker π = I_lin ⊕ ker π_rem` as a subquotient of a sum of natural,
dual, Frobenius-twisted natural, and trivial modules. [...] The ambient degree-one module is
semisimple, so `ker π` is a direct sum of the same simple types"). The kernel presentation listed
in the answer is not used; it is computed afterwards (`kerPres_alg`, `family:representation-reduction`).

Proof (deviation from the paper, recorded): the answer is `W8Cogen.twoOut I E₀` for the target
model `E₀` of the algorithmic sub-step `W8Cogen.twoTarget_alg` (a characteristic-two target model
in explicit coordinates with `H^1(D, E₀) = 0` whose admissible maps detect `Q` modulo a direct sum
of natural, dual and trivial modules). Its module is `I = Q` itself, which cogenerates `Q`
(`W8Cogen.cogenerates_twoOut`); `E = E₀^s` and `π` is the stack of a basis of the `s` admissible
maps `Q → E₀`, computed by the linear algebra of `family:cogenerator` (`Alg.embAlg`). The target
clauses are those of the power `E₀^s` (`W3Cogen.specCore_powOut`), `π` is equivariant, and
`ker π` is the joint kernel of all admissible maps (`W8Cogen.specCore_twoOut`). The paper's `I`
is injective; the Lean specification does not ask for it. -/
theorem twoModel_core :
    ∃ cog : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime cog (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            (∃ ker, I.SpecCore { cog (I, fd) with ker := ker }) ∧ I.Cogenerates (cog (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := W8Cogen.twoTarget_alg
  refine ⟨fun x => W8Cogen.twoOut x.1 (tgt x), ?_, fun I fd hI => ?_⟩
  · exact W8Cogen.twoOut_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
      (x.1, tgt x)) ((ComputableInPolyTime.fst _ _).prod ht)
  · have := Fact.mk hI.prime
    intro hfd hp
    obtain ⟨hT, hk⟩ := hS I fd hI hfd hp
    exact ⟨W8Cogen.specCore_twoOut I hI hp _ hT hk, W8Cogen.cogenerates_twoOut I hI _⟩

end GroupIso.W7Cogen
