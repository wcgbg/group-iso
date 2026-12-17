import GroupIso.Classical.Alg.Cogen.W8.TwoDefs
import GroupIso.Classical.Alg.Cogen.W9.EnvAlg

/-!
# Step 1 of `family:representation-reduction` in characteristic two: the target model

A sub-step of `W7Cogen.twoModel_core` (`family:representation-reduction`), namespace `GroupIso.W8Cogen`:
`twoTarget_alg`, the computation of a characteristic-two target model `E₀` in explicit coordinates
with `H^1(D, E₀) = 0` such that the admissible maps `Q → E₀` detect `Q` modulo a direct sum of
natural, dual and trivial modules. The rest of `twoModel_core` (the module `I = Q`, the map `π`
into a power of `E₀`, cogeneration, polynomial time) is proved (`TwoSpec.lean`,
`TwoPolyTime.lean`).

`twoTarget_alg` is proved (wave 9) from the algorithmic sub-step `W9Cogen.twoEnvCover_alg`
(`Classical/Alg/Cogen/W9/EnvAlg.lean`: the target model together with maps from the dual `D(A_ρ)`
of the enveloping algebra of `M` to it whose kernel lies in a sum of natural, dual and trivial
modules; this depends only on `M`), the embedding `Q ↪ D(A_ρ)^{dim M}` of `family:representation-reduction`
(`W9Cogen.twoCover_of_envCover`, `W9/Env.lean`) and the semisimplicity argument of `family:representation-reduction` (`W9Cogen.jointKerSpanned_of_cover`, `W9/Cover.lean`).
-/

namespace GroupIso.W8Cogen

open GroupIso.Classical Turing.MultiTapeTM

/-- **The characteristic-two target model** (`family:representation-reduction`). For `p = 2`, given the field
data of the factors (`W4Cogen.FieldDataOK`), compute an answer `E₀` that is a characteristic-two
target model in explicit coordinates with vanishing first cohomology (`TwoTargetFacts`: `E = I`,
`π = id`, no kernel, and the specification apart from `ι`, which contains `H^1(D, E₀) = 0`, the
`BinaryTargetModel` of every classical witness and the coordinates `ReprRedInst.ModelOK`), such
that the joint kernel of all admissible maps `Q → E₀` (`jointKer`) is, modulo `P`, a sum of
natural, dual and trivial modules: it is spanned by the images of the equivariant maps into it from
the trivial line, the natural modules of the factors and their duals (`JointKerSpanned`).

Proof (the paper's construction, `family:representation-reduction`): the target model `E₀` and maps
`π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra (an injective cogenerator) with kernel
in a sum of natural, dual and trivial modules are the algorithmic sub-step
`W9Cogen.twoEnvCover_alg`. "Lemma `family:cogenerator` then gives an `A_ρ`-linear injection
`ι : Q ↪ I`" (`family:representation-reduction`): here `ι : Q ↪ D(A_ρ)^{dim M}` explicitly
(`W9Cogen.twoCover_of_envCover`). Every `π_k ∘ pr_b ∘ ι` is an admissible map `Q → E₀`, so `ι`
carries the joint kernel into the common kernel of these maps; "the ambient degree-one module is semisimple, so
`ker π` is a direct sum of the same simple types" (`family:representation-reduction`), hence so is the image of
the joint kernel, which is therefore spanned by the images of maps from these types
(`W9Cogen.jointKerSpanned_of_cover`). -/
theorem twoTarget_alg :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            TwoTargetFacts I (tgt (I, fd)) ∧ JointKerSpanned I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := GroupIso.W9Cogen.twoEnvCover_alg
  refine ⟨tgt, ht, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp
  obtain ⟨hT, hc⟩ := hS I fd hI hfd hp
  exact ⟨hT, GroupIso.W9Cogen.jointKerSpanned_of_cover I hI _ hT
    (GroupIso.W9Cogen.twoCover_of_envCover I hI _ hc)⟩

end GroupIso.W8Cogen
