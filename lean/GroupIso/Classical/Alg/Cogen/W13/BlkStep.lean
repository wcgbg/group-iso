import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W14.FacGlue

/-!
# The characteristic-two target model for single-factor components

The single-factor step of `W11Cogen.twoEnvCover_alg_same` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace `GroupIso.W13Cogen`: `blockEnvCover_alg`, the computation of the target
model and of the maps from `D(A_ρ)` when every component of the shape is single-factor (`blkB`:
nonempty, all factors of one index), with at least one component of degree two (a same-factor
square or adjoint, possibly with Frobenius twists). The trivial line and the products of two
distinct factors are handled in `BlkRest.lean`, and the two parts are glued there
(`twoEnvCover_of_block`). It is proved (wave 14, `Classical/Alg/Cogen/W14/`) by splitting the shape
into the blocks of the factors, which the augmentation ideal separates (`family:binary-images`), and
summing the answers for the blocks (`W14Cogen.blockEnvCover_of_factor`); it rests on the remaining
algorithmic sub-step `W14Cogen.factorEnvCover_alg`, the components of one factor.
-/

namespace GroupIso.W13Cogen

open GroupIso.Classical GroupIso.W9Cogen Turing.MultiTapeTM

/-- **The characteristic-two target model for single-factor components** (`family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`), and an
ambient module `M` of degree two all of whose components are single-factor (nonempty, with all
factors of one index: natural, dual or Frobenius-twisted modules of one factor, and same-factor
squares and adjoints), compute an answer `E₀` that is a characteristic-two target model in explicit
coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together with finitely
many maps `π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`, compatible with `D`,
that send the fixed vectors of `D(A_ρ)` into the denominator and whose common kernel lies in the
span of the images of the trivial line, the natural modules of the factors and their duals
(`W12Cogen.EnvCover0`).

Proof (the paper's construction, `family:binary-images`, `family:representation-reduction`): every component lies in the
block of one factor `a < t` (`W12Cogen.blockB a`). The answer is the direct sum over the factors
(`W14Cogen.allAns`, a repeated `sumOut` whose encoding length stays polynomial,
`W14Cogen.sumFold_polyTime`) of the answers for their blocks: the empty answer for a block of degree
at most one (`W10Cogen.linB`), and otherwise the answer of the algorithmic sub-step
`W14Cogen.factorEnvCover_alg` for the components of one factor (the explicit models of
`family:binary-images`). "Disjoint composition types separate by the two-sided Chinese remainder
argument. For blocks sharing only the trivial type, apply the annihilator-product construction
[...] even for blocks of the same group" (`family:binary-images`): the block of `a` is separated from
the other blocks by the augmentation ideal (`W12Cogen.matSep_block`), and the maps for the blocks,
which kill the fixed vectors (`family:representation-reduction`), glue (`W12Cogen.envCover0_glue`,
`W14Cogen.blockEnvCover_of_factor`). The hypothesis that some component has degree two is not
used. -/
theorem blockEnvCover_alg :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            (∀ c ∈ I.shape, blkB c = true) → (∃ c ∈ I.shape, c.length = 2) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := W14Cogen.factorEnvCover_alg
  obtain ⟨tgt', ht', hS'⟩ := W14Cogen.blockEnvCover_of_factor ht hS
  exact ⟨tgt', ht', fun I fd hI hfd hp hblk _ => hS' I fd hI hfd hp hblk⟩

end GroupIso.W13Cogen
