import GroupIso.Classical.Alg.Cogen.W12.Glue
import GroupIso.Classical.Alg.Cogen.W12.SepBlock
import GroupIso.Classical.Alg.Cogen.W15.SLSquare
import GroupIso.Classical.Alg.Cogen.W15.FieldSplit
import GroupIso.Classical.Alg.Cogen.W15.SqDual
import GroupIso.Classical.Alg.Cogen.W16.Typed
import GroupIso.Classical.Alg.Cogen.W16.TypeAlg

/-!
# The characteristic-two target model for the components of one factor

The sub-step `W14Cogen.factorEnvCover_alg` of `W13Cogen.blockEnvCover_alg` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace `GroupIso.W14Cogen`: the computation of the target model and of the maps
from `D(A_ρ)` when every component of the shape belongs to the block of one factor `a`
(`W12Cogen.blockB a`: nonempty, all factors of index `a`), with at least one component of degree
two (a same-factor square or adjoint, possibly with Frobenius twists). The blocks of distinct
factors are separated by the augmentation ideal and glued in `W14/FacGlue.lean`
(`W14Cogen.blockEnvCover_of_factor`).

Proved using `W16Cogen.factorEnvCover_typed`
(`Classical/Alg/Cogen/W16/Typed.lean`), the same computation with the classical types of the
factors as an additional input, and the type computation `W16Cogen.typesAlg`
(`W16/TypeAlg.lean`, `W16/TypeNat.lean`, `W16/TypeCore.lean`: the type test of
`LC.classical_form` on the natural matrices of the factors, `matrix:local-structural-input-its-construction`, in polynomial
time, correct for every classical witness). The target models depend on the type (the table of
`family:binary-target-models`). `factorEnvCover_typed` is proved (wave 17) by a dispatch on the type: for a
special linear factor from `W17Cogen.fqOut` (the degree-two part modulo its fixed vectors) and the
maps of `W17Cogen.envCover0_fqOut_linear` and, for the other types, from
`W17Cogen.factorEnvCover_type`.

Ingredients for `factorEnvCover_typed` proved in wave 15 (`Classical/Alg/Cogen/W15/`, namespace
`GroupIso.W15Cogen`):

* `W15Cogen.fieldData_twistSplit` (`FieldSplit.lean`, from `ResScal.lean`): in the coordinates of
  the field data, a same-factor product `V_a^{δ₁} ⊗_{F_p} V_a^{δ₂}` of the input is
  `⊕_{j < f} V^{δ₁} ⊗_L (V^{δ₂})^{[j]}` over the field `L` of the factor, equivariantly (the
  restriction-of-scalars decomposition behind `family:binary-images`);
* `W15Cogen.family_sl_square` (`SLSquare.lean`): the square models `T`, `T/A` for `SL_n(K)` (the
  enveloping algebra `End_{K[x]}(T)`, injectivity, indecomposability, socles), with
  `H^1(SL_n(K), T) = H^1(SL_n(K), T/A) = 0` and `H^1(SL_n(K), V^{[a], δ₁} ⊗ V^{[b], δ₂}) = 0`
  (`family:representation-reduction`);
* `W15Cogen.sqDual_jointKer`, `piT_equivariant`, `piS_equivariant` (`SqDual.lean`): the dual of
  `End_{K[x]}(T)` (the enveloping algebra of `GL_n`, `SL_n` and `SU_n` on `T`) embeds equivariantly
  in `T^{n²} ⊕ (T/A)^n` by explicit maps (`family:cogenerators`, `family:general-linear-symplectic-unitary-tensor-squares`).
-/

namespace GroupIso.W14Cogen

open GroupIso.Classical GroupIso.W9Cogen Turing.MultiTapeTM

/-- **The characteristic-two target model for the components of one factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, given the field data of the factors
(`W4Cogen.FieldDataOK`), and an ambient module `M` of degree two all of whose components belong to
the block of one factor `a` (nonempty, with all factors of index `a`: natural, dual or
Frobenius-twisted modules of the factor `a`, and same-factor squares and adjoints of it, at least
one of them), compute an answer `E₀` that is a characteristic-two target model in explicit
coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together with finitely
many maps `π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`, compatible with `D`,
that send the fixed vectors of `D(A_ρ)` into the denominator and whose common kernel lies in the
span of the images of the trivial line, the natural modules of the factors and their duals
(`W12Cogen.EnvCover0`).

Why it holds (the paper's construction, restricted to the components of one classical factor):
`family:binary-images` (`family:combined-characteristic-two-action`, with the explicit models of `family:gl-square`,
`family:sp-injectives`, `family:su-square`, `family:orthogonal-image` and `family:binary-adjoint`)
gives the injective cogenerator `C` of `A_ρ`-modules; natural types already occurring in a square
are not independent algebra factors (`family:binary-images`), and the trivial-type injective is
`I_0/R_0` for the single summand `I_0` of the factor (`family:binary-images`). `family:representation-reduction` give the projection
`π = 0 ⊕ π_rem : C → E_C` onto target models with `H^1(D, E_C) = 0` (`family:binary-acyclic`,
`family:orthogonal-h1`), with the explicit coordinates of `family:representation-reduction` and a kernel of
natural, dual, Frobenius-twisted natural and trivial modules (`family:representation-reduction`); on `I_0` the
maps kill the scalar socle and hence the fixed vectors (`family:representation-reduction`: "first quotient by
its entire scalar socle"; the orthogonal projections "also kill this scalar socle"), and the other
indecomposable injectives have nontrivial simple socles, hence no fixed vectors; the
indecomposable summands of `D(A_ρ)` (`family:cogenerators`) are summands of `C`.

Proof (wave 16): compute the classical types of the factors (`W16Cogen.typesAlg`, `matrix:local-structural-input-its-construction`; correct for every classical witness by `W16Cogen.typesAlg_spec`) and run the algorithm
of the sub-step `W16Cogen.factorEnvCover_typed` on the instance, the field data and the types. -/
theorem factorEnvCover_alg :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := W16Cogen.factorEnvCover_typed
  refine ⟨fun x => tgt (x, W16Cogen.typesAlg x),
    ht.comp (g := fun x => (x, W16Cogen.typesAlg x))
      (ComputableInPolyTime.id'.prod W16Cogen.typesAlg_polyTime), fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp a hZ h2
  exact hS I fd (W16Cogen.typesAlg (I, fd)) hI hfd
    (fun Fs Φ hw i hi => W16Cogen.typesAlg_spec I fd hI hw hi) hp a hZ h2

end GroupIso.W14Cogen
