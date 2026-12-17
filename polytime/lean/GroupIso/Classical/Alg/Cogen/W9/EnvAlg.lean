import GroupIso.Classical.Alg.Cogen.W9.Env
import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.Classical.Alg.Cogen.W10.LinAlg
import GroupIso.Classical.Alg.Cogen.W11.Same

/-!
# Step 1 of `family:representation-reduction` in characteristic two: the target model

The algorithm for `W8Cogen.twoTarget_alg` (`family:representation-reduction`), namespace
`GroupIso.W9Cogen`: `twoEnvCover_alg`, the computation of a characteristic-two target model `E₀`
in explicit coordinates with `H^1(D, E₀) = 0` (`W8Cogen.TwoTargetFacts`) to which the dual
`D(A_ρ)` of the enveloping algebra of `M` maps with a kernel of natural, dual and trivial types
(`EnvCover`). The rest of `twoTarget_alg` is proved: the embedding `Q ↪ D(A_ρ)^{dim M}`
(`twoCover_of_envCover`, `family:representation-reduction`) and the semisimplicity argument for the kernel
(`jointKerSpanned_of_cover`, `family:representation-reduction`).

`twoEnvCover_alg` is proved (wave 10) from the degree-one case, where `E₀ = 0` (`family:representation-reduction`, `Classical/Alg/Cogen/W10/Lin*.lean`), and `twoEnvCover_alg_sq`, the same computation
for an ambient module of degree two. `twoEnvCover_alg_sq` is proved (wave 11) for the semisimple
shapes, whose components have at most one factor or two factors of distinct indices (the products
of distinct factors with their identity maps, `family:representation-reduction`, and the degree-one modules
mapped to zero, `Classical/Alg/Cogen/W11/`), and from `W11Cogen.twoEnvCover_alg_same`, the shapes
with a component of two factors of one index, which is proved (wave 13) from the remaining
algorithmic sub-step `W13Cogen.blockEnvCover_alg`, the single-factor components
(`Classical/Alg/Cogen/W13/`).
-/

namespace GroupIso.W9Cogen

open GroupIso.Classical Turing.MultiTapeTM

/-- **The characteristic-two target model for a module of degree two** (`family:representation-reduction`):
`twoEnvCover_alg` for inputs whose shape has a component with two factors. For `p = 2`, given
the field data of the factors (`W4Cogen.FieldDataOK`) and an ambient module `M` of degree two,
compute an answer `E₀` that is a characteristic-two target model in explicit coordinates with
vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together with finitely many maps
`π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`, compatible with `D`, whose
common kernel lies in the span of the images of the trivial line, the natural modules of the
factors and their duals (`EnvCover`).

Proof: if the shape is semisimple (every component has at most one factor or two factors of
distinct indices, the test `W11Cogen.semiB`), the answer is the part `M₂` of `M` formed by the
products of distinct factors, in explicit coordinates (`W11Cogen.shapeOut (W11Cogen.crossInst I)`):
it is a target model with `H^1 = 0` by `family:product-cocycles` (`family:representation-reduction`,
`W11Cogen.twoTargetFacts_semisimple`), and since `M` is semisimple (`family:binary-images`)
`D(A_ρ)` is a direct summand of `M^{dim M}`, so the projections onto the copies of `M₂` give maps
whose common kernel lies in the image of the degree-one part (`family:representation-reduction`,
`W11Cogen.envCover_semisimple`). Otherwise the shape has a component of two factors of one index,
and `W11Cogen.twoEnvCover_alg_same` applies (the paper's construction with the explicit models of
`family:binary-images`, `family:combined-characteristic-two-action`, `family:representation-reduction`; proved from the algorithmic sub-step
`W13Cogen.blockEnvCover_alg` for the single-factor components). -/
theorem twoEnvCover_alg_sq :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → I.shape.degree = 2 →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ EnvCover I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := W11Cogen.twoEnvCover_alg_same
  refine ⟨fun x => if W11Cogen.semiB x.1 then W11Cogen.shapeOut (W11Cogen.crossInst x.1)
      else tgt x,
    ComputableInPolyTime.ite W11Cogen.semiB_polyTime W11Cogen.crossOut_polyTime ht,
    fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp hdeg
  by_cases hs : W11Cogen.semiB I = true
  · simp only [hs, ite_true]
    have hZ := (W11Cogen.semiB_iff I).1 hs
    exact ⟨W11Cogen.twoTargetFacts_semisimple I hI hp, W11Cogen.envCover_semisimple I hI hZ
      (W11Cogen.two_le_t_of_semi I hI hdeg hZ)⟩
  · rw [Bool.not_eq_true] at hs
    simp only [hs]
    exact hS I fd hI hfd hp (W11Cogen.exists_same_of_not_semi I hI hs)

/-- **The characteristic-two target model** (`family:representation-reduction`). For `p = 2`, given the field
data of the factors (`W4Cogen.FieldDataOK`), compute an answer `E₀` that is a characteristic-two
target model in explicit coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`:
`E = I`, `π = id`, no kernel, and the specification apart from `ι`, which contains
`H^1(D, E₀) = 0`, the `BinaryTargetModel` of every classical witness and the coordinates
`ReprRedInst.ModelOK`), together with finitely many maps `π_k : D(A_ρ) → E₀` from the dual of the
enveloping algebra `A_ρ = Span_{F_p} ρ(D)` of `M` (with `(a f)(b) = f(b a)`), compatible with `D`,
whose common kernel lies in the span of the images of the trivial line, the natural modules of the
factors and their duals (`EnvCover`). The condition depends only on `M`, not on `N` and `P`.

Proof: if every component of the shape has at most one factor (the test `W10Cogen.linB`), the
whole cogenerator is the paper's `I_lin`, the semisimple factors whose simple modules occur in
degree at most one, with `π_lin = 0` (`family:representation-reduction`): the empty answer is a target model
(`W10Cogen.twoTargetFacts_emptyOut`) and `D(A_ρ)`, a quotient of `M^{dim M}`, is spanned by
images of trivial, natural and dual modules (`W10Cogen.envCover_emptyOut`). Otherwise the shape
has degree two and `twoEnvCover_alg_sq` applies (proved for semisimple shapes, and otherwise from
`W11Cogen.twoEnvCover_alg_same`, which uses
`W13Cogen.blockEnvCover_alg`). -/
theorem twoEnvCover_alg :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ EnvCover I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := twoEnvCover_alg_sq
  refine ⟨fun x => if W10Cogen.linB x.1 then W10Cogen.emptyOut else tgt x,
    ComputableInPolyTime.ite W10Cogen.linB_polyTime (ComputableInPolyTime.const _) ht,
    fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp
  by_cases hl : W10Cogen.linB I = true
  · simp only [hl, ite_true]
    have hl' := (W10Cogen.linB_iff I).1 hl
    exact ⟨W10Cogen.twoTargetFacts_emptyOut I hp, W10Cogen.envCover_emptyOut I fun c hc =>
      ⟨hl' c hc, fun f hf => hI.factors c hc f hf⟩⟩
  · rw [Bool.not_eq_true] at hl
    simp only [hl]
    exact hS I fd hI hfd hp (W10Cogen.degree_eq_two_of_not_linB I hI hl)

end GroupIso.W9Cogen
