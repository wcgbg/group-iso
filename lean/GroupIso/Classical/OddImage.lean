import GroupIso.Classical.W4OddR.Assemble

/-!
# `family:odd-image` (odd characteristic)

`family:matrix-enveloping-algebras-injective-quotients`. Moved from `GroupIso/Classical/OddCharBase.lean` in wave 4 (statements
unchanged, docstrings updated), so that the proof of `odd_image_sameFactor` can use the helpers of
`Classical/W4OddR/`, which import `OddCharBase`. `OddChainInj.lean` imports this module, so
`OddChar.lean` still re-exports it.

* **`family:odd-image`**: `family_odd_image`. Reduced: the cited inputs enter through
  `oddFactorFacts`. Every step is proved: the chain of one factor (`odd_image_chainProps`,
  `family:odd-image`, P6), the single-chain algebra (`odd_image_singleChain`, `family:odd-image`, P6), the joint
  algebra over distinct factors (`jointChainAlgebra_of_single`, `family:odd-image`), all in
  `OddCharBase.lean`, and the same-factor products `odd_image_sameFactor` (`family:odd-image`,
  wave 4, `W4OddR.sameFactorDecomp_of`).

Mixed families (only some factors with `p ∣ n_i`): `family_odd_image_mixed` in `OddChainInj.lean`
(wave F1). The separate semisimple factors of the remaining simple types (`family:odd-image`):
`family_odd_image_separate`, and the full statement `family_odd_image_full`, both in
`OddChainInj.lean` (wave F2).
-/

namespace GroupIso.Classical

open Matrix

/-- **Step of `family:odd-image`: same-factor products** (`family:odd-image`). Proved
(wave 4, `W4OddR.sameFactorDecomp_of`, helpers in `Classical/W4OddR/`) from the cited facts `hf`
and the chain `hc`:

* a basic module of another factor that is trivial on the kernel of `D → D_i` is trivial
  (`W4OddR.trivial_of_basic_ne`); a product of trivial modules is semisimple;
* a basic module times a trivial one is a sum of copies of the natural module `V_d^{[r]}`, which
  is irreducible (`W4OddR.clForm_twistDual_irr_cent`, root elements, no citation); irreducible
  `K_i`-modules are semisimple over `F_p` (`W4OddR.sumSimple_of_irred`: the multiples `c X₀` of a
  simple `F_p`-submodule);
* for two basic modules, the two embeddings `L → K_i` differ by a Frobenius power
  (`W4OddR.exists_frob_eq`), and restriction of scalars (`K_i ⊗_L K_i ≅ ∏_ψ K_i`, Dedekind's
  independence of characters, `W4OddR.exists_restrict`) splits `X|_L ⊗_L Y|_L` into `[K_i : L]`
  products `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` over `K_i` (`W4OddR.comp_decomp`): exponents distinct
  modulo the twist period give an absolutely irreducible product (`hf.twist`); equal exponents
  reduce by the entrywise Frobenius to `r₁ = 0`, `r₂ ∈ {0, f}` (`f` only for `SU`, where
  `V^{[f]} ≅ V^*` by the Hermitian form) and give a square `S² ⊕ Λ²`, both absolutely irreducible
  for `SL` and `SU` (`hf.square`), or `End_K(V)` under conjugation (for `Sp` and `O` every
  equal-twist product, via `V ≅ V^*`), which is `M` for `SL`, `M ⊕ θ M` for `SU` (`θ^σ = -θ`)
  and `M ⊕ Sk` for `Sp` and `O` (`Sk` absolutely irreducible, `hf.formAdjoint`). `ChainProps`
  (`hc`) gives the semisimplicity of `M` when `p ∤ n`. -/
theorem odd_image_sameFactor {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) (i : Fin t) (hf : OddFactorFacts p (Fs i).form)
    (hc : ChainProps (Fs i).form (p ∣ (Fs i).n)) : SameFactorDecomp Fs i :=
  W4OddR.sameFactorDecomp_of Fs hp hF i hf hc

/-- **`family:odd-image`**, `p` odd, stable range. For each stable derived
classical factor (`SL`, `SU`, `O`, `Sp`) with the matrix module `M` of the table:

1. `ChainProps` with `div = (p ∣ n)`: the nonsplit chain `K_i I < M₀ < M` with simple `H` when
   `p ∣ n`, and the splitting when `p ∤ n`;
2. `SameFactorDecomp`: every same-factor tensor product of two basic modules (in its tensor
   basis) is the direct sum of a semisimple submodule and finitely many submodules isomorphic to
   `M`, none unless `p ∣ n`: these `M` are the only nonsemisimple same-factor components;
3. after identifying isomorphic occurrences, for distinct factors all with `p ∣ n_i`, the
   prime-field joint enveloping algebra on `⊕_i M_i` is `F_p I + ⊕_i R_i` (`JointChainAlgebra`).

The remaining clauses (mixed families; the separate semisimple factors of the remaining simple
types, `family:odd-image`) are in `family_odd_image_full` (`OddChainInj.lean`).

Proved modulo the cited inputs, which enter through `oddFactorFacts` ([SteinbergLectures, Thms 41,
43], [GuralnickTiep2005, §3.2], [Lubeck01], [SteinbergCoveringsII]): the chain
`odd_image_chainProps` and the single-chain algebra `odd_image_singleChain` (P6), the same-factor
products `odd_image_sameFactor` (wave 4), and the passage to the joint algebra
(`jointChainAlgebra_of_single`). -/
theorem family_odd_image {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) :
    (∀ i : Fin t, ChainProps (Fs i).form (p ∣ (Fs i).n) ∧ SameFactorDecomp Fs i) ∧
    ((∀ i, p ∣ (Fs i).n) → JointChainAlgebra Fs) := by
  have hf : ∀ i, OddFactorFacts p (Fs i).form := fun i =>
    oddFactorFacts hp (Fs i).form (hF i).1 (hF i).2
  have hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n) := fun i =>
    odd_image_chainProps hp (Fs i) (hF i).1 (hF i).2 (hf i)
  exact ⟨fun i => ⟨hc i, odd_image_sameFactor hp Fs hF i (hf i) (hc i)⟩, fun hdiv =>
    jointChainAlgebra_of_single Fs fun i =>
      odd_image_singleChain hp (Fs i) (hF i).1 (hF i).2 (hf i) (hdiv i) (hc i)⟩

end GroupIso.Classical
