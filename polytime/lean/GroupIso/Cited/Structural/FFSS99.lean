import GroupIso.Classical.GLTensor

/-!
# [FFSS99] Cohomology of finite general linear groups via functor cohomology (derived form)

Vincent Franjou, Eric M. Friedlander, Alexander Scorichenko and Andrei Suslin, *General linear and
functor cohomology over finite fields*, Ann. of Math. 150(2) (1999) 663–728 (arXiv:math/9909194);
the Appendix is by A. Suslin. Cited at `family:general-linear-cohomology-intertwining-maps`, `family:finite-gl`, `family:vanishing-full-matrix-spaces-their-quotients`,
`family:first-cohomology-characteristic-two`, `tensor:gl-cohomology` and `tensor:gl-cohomology`, each time together with the stable range of
[PutmanTwisted, Thm B / Thm 12.1].

**Status: cited (derived form).** The cited results live in the category `𝓕(K)` of ordinary
functors from finite-dimensional `K`-spaces to `K`-spaces:

* [FFSS99, Thm A.1] (Suslin): for a finite field `K` and finite functors `P, Q ∈ 𝓕(K)`, the natural
  map `Ext^*_𝓕(P, Q) → Ext^*_{GL(K)}(P, Q)` to the stable value of
  `Ext^*_{GL_n(K)}(P(K^n), Q(K^n)) = H^*(GL_n(K), P(K^n)^# ⊗ Q(K^n))` is an isomorphism;
  [FFSS99, Cor A.19] adds the explicit range: for `P, Q` of degree `≤ d`,
  `Ext^m_𝓕(P, Q) ≅ Ext^m_{GL_n(K)}(P(K^n), Q(K^n))` whenever `n ≥ 2m + 2d`. The manuscript takes the
  range from Putman's general-linear stability theorem instead ([PutmanTwisted, Thm B]:
  `n ≥ 2i + 2e + 2` for a coefficient system of degree `e`, `family:finite-gl`, `tensor:gl-cohomology`).
* [FFSS99, Thm 1.7, Cor 1.8]: for an exponential functor `A^*`,
  `Ext_𝓕(A^n, B ⊗ C) = ⊕_m Ext_𝓕(A^m, B) ⊗ Ext_𝓕(A^{n-m}, C)` and the dual formula; this
  generalizes Pirashvili's vanishing of `Ext_𝓕(A, B ⊗ C)` for additive `A` and reduced `B, C`.

Lean has no functor category `𝓕(K)`, no `Ext` in it and no notion of a finite functor, so neither
statement can be written. The axioms below state the consequences the manuscript draws for the
concrete finite groups `GL(n, K)` and the concrete coefficient modules it uses (tensor products of
natural modules, their duals and Frobenius twists, `glTensorRep`, and symmetric squares,
`symSqRep`), in the project's elementary cohomology predicates `H1Zero`, `H2Zero`. The functor-side
vanishing that the manuscript proves in `𝓕(K)` (`family:finite-gl`, `tensor:gl-cohomology`) is part of the
trusted derivation, because it cannot be carried out without functor categories. The passage from
`GL(n, K)` to the intermediate groups `SL_n(K) ≤ G ≤ GL(n, K)` is **not** in these axioms: it is
`family:determinant-transfer`, proved from [PutmanTwisted, Thm 12.1] (`PutmanTwisted.lean`).

Coefficients are over `F = K`, the only case used (`family:finite-gl`, `tensor:gl-cohomology`).
-/

namespace GroupIso.Cited

open GroupIso.Classical

/-- **[FFSS99, Appendix, Thm A.1]** with the stable range of [PutmanTwisted, Thm B], derived form
(`family:finite-gl`; `family:finite-gl` (i) for `G = GL(n, K)`).

Let `K` be a finite field of characteristic `p` and `n ≥ 8`. Then `H^1(GL(n, K), M) = 0` for

1. every tensor product `M` of one or two factors, each the natural module `K^n`, its dual, or a
   Frobenius twist of either;
2. `M = Sym²(V^{[r]})` and `M = Sym²(V^{[r]})^*` for every `r`.

*Derivation (trusted; `family:finite-gl`).* Write `M = Hom(P(K^n), Q(K^n))` with `P, Q` tensor
products of the additive functors `I_a : U ↦ U^{[a]}` (the dual positions form `P`), or
`(P, Q) = (K, S²∘I_r)` and `(S²∘I_r, K)` for the symmetric squares. All are finite functors of
degree `≤ 2`. [FFSS99, Thm A.1] identifies the stable value of `H^1(GL_n(K), M)` with
`Ext^1_𝓕(P, Q)`, and the stable range (`n ≥ 2·1 + 2·2 + 2 = 8` from [PutmanTwisted, Thm B] as in
`family:finite-gl`; already `n ≥ 2·1 + 2·2 = 6` by [FFSS99, Cor A.19]) covers `n ≥ 8`. In `𝓕(K)`
the constant functor `K` is projective and injective, so it has no positive `Ext` to or from a
reduced functor, and an extension of two additive functors is additive (exactness of the second
cross-effect) hence split, additive functors being modules over the semisimple ring `K ⊗_{F_p} K`
(`family:finite-gl`). The trivial coefficient (length zero) is not included: it follows from
perfectness of `SL_n(K)` (`SteinbergCoverings.lean`) and the prime-to-`p` determinant quotient.

Consumer: `family_finite_gl` (`GroupIso/Classical/Comparison.lean`), together with
`family_determinant_transfer` (`i = 1`, `e ≤ 2`).

*Not stated as in the source:* the source's statements are about `Ext` in the functor category
`𝓕(K)` and about finite functors, which Lean does not have (module docstring). -/
axiom ffss99_gl_h1_short {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (n : ℕ) (hn : 8 ≤ n) :
    (∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) p n [c])) ∧
    ∀ r : ℕ, H1Zero (symSqRep (K := K) (F := K) p n r) ∧
      H1Zero (symSqRep (K := K) (F := K) p n r).dual

/-- **[FFSS99, Thm 1.7, Cor 1.8 and Appendix, Thm A.1]** with the stable range of
[PutmanTwisted, Thm B], derived form (`tensor:gl-cohomology`; `tensor:gl-cohomology` (ii) for
`G = GL(n, K)`).

Let `K` be a finite field of characteristic `2` and `n ≥ 10`. Every tensor product `M` of exactly
three factors, each the natural module `K^n`, its dual, or a Frobenius twist of either, has
`H^1(GL(n, K), M) = 0`.

*Derivation (trusted).* Write `M = Hom(P(K^n), Q(K^n))` with `P, Q` tensor products of additive
functors `I_a`, of total length three, so the lengths of `P` and `Q` differ. By [FFSS99, Thm 1.7,
Cor 1.8] (applied to an exponential functor with `A¹ = I_a`, as in Pirashvili's vanishing) tensor
products with unequal numbers of additive factors have zero `Ext` in either direction, and `Ext`
from the constant functor to a reduced functor vanishes (`tensor:gl-cohomology`). [FFSS99, Thm A.1]
in the range `n ≥ 2·1 + 2·3 + 2 = 10` of [PutmanTwisted, Thm B] (`tensor:gl-cohomology`; already
`n ≥ 2·1 + 2·3 = 8` by [FFSS99, Cor A.19]) transfers this to `GL(n, K)`.

Consumer: `tensor_gl_cohomology` (ii) (`GroupIso/Classical/Pairing.lean`), together with
`family_determinant_transfer` (`i = 1`, `e = 3`).

*Not stated as in the source:* the source's statements are about `Ext` in the functor category
`𝓕(K)` and about finite functors, which Lean does not have (module docstring). -/
axiom ffss99_gl_h1_cubic_char2 {K : Type} [Field K] [Fintype K] [CharP K 2] (n : ℕ)
    (hn : 10 ≤ n) :
    ∀ c : Component, c.length = 3 → H1Zero (glTensorRep (K := K) (F := K) 2 n [c])

/-- **[FFSS99, Appendix, Thm A.1]** with the stable range of [PutmanTwisted, Thm B], derived form
(`tensor:gl-cohomology`; `tensor:gl-cohomology` (iii), degree two, for `G = GL(n, K)`).

Let `K` be a finite field of characteristic `2` and `n ≥ 8`. Every natural factor `M` (the natural
module `K^n`, its dual, or a Frobenius twist of either) has `H^2(GL(n, K), M) = 0`. (Degree one is
part of `ffss99_gl_h1_short`.)

*Derivation (trusted).* `M = Hom(K, I_a)` or `Hom(I_a, K)`; `Ext^*_𝓕` between the constant functor
and a reduced functor vanishes in positive degrees (`tensor:gl-cohomology`). [FFSS99, Thm A.1] in the
range `n ≥ 2·2 + 2·1 + 2 = 8` of [PutmanTwisted, Thm B] (`tensor:gl-cohomology`; already
`n ≥ 2·2 + 2·1 = 6` by [FFSS99, Cor A.19]) transfers this to `GL(n, K)`.

Consumer: `tensor_gl_cohomology` (iii) (`GroupIso/Classical/Pairing.lean`), together with
`family_determinant_transfer` (`i = 2`, `e = 1`).

*Not stated as in the source:* the source's statements are about `Ext` in the functor category
`𝓕(K)` and about finite functors, which Lean does not have (module docstring). -/
axiom ffss99_gl_h2_natural_char2 {K : Type} [Field K] [Fintype K] [CharP K 2] (n : ℕ)
    (hn : 8 ≤ n) :
    ∀ c : Component, c.length = 1 → H2Zero (glTensorRep (K := K) (F := K) 2 n [c])

end GroupIso.Cited
