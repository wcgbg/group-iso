import GroupIso.MatrixGroup.Linear

/-!
# Large primitive linear groups

**Citation.** [JZP11] A. Jaikin-Zapirain, L. Pyber, *Random generation of finite and profinite
groups and group enumeration*, Ann. of Math. 173 (2011), 769–814, Proposition 5.7, as restated by
[HMPQ19] Z. Halasi, A. Maróti, L. Pyber, Y. Qiao, *An improved diameter bound for finite simple
groups of Lie type*, Bull. London Math. Soc. 51 (2019), 645–657, Theorem 3.1, which HMPQ19 call
"a slightly simplified version of [JZP11, Proposition 5.7]" (`halasi2019improved`,
`jaikin2011random` in main.tex; main.tex cites HMPQ19, Theorems 3.1–3.2, but only Theorem 3.1,
over the prime field, is used here; Theorem 3.2 is its extension to `F_q`). [HMPQ19, Thm 3.1]:
there is a universal constant `c₆` such that, if `Q ≤ GL(W)` acts irreducibly and primitively on
a finite vector space `W` over `F_p` and `|Q| > |W|^{c₆}`, then, with `F = Z(End_{F^*(Q)}(W))`,
(i) `W = U' ⊗_F U` with `dim U ≥ dim U'`; (ii) `Q` has a quasisimple normal subgroup `R`
isomorphic to `A_ℓ` or to a classical group `Cl(d, K)`, `K ≤ F`; (iii) if `R = A_ℓ` then `U` is
the natural `A_ℓ`-module, and if `R = Cl(d, K)` then `U = F ⊗_K U''` with `U''` the natural
`Cl(d, K)`-module; (iv) `|Q/R| ≤ |W|^5`.

**Dependence on the classification.** The proof of [JZP11, Prop 5.7] uses the classification of
finite simple groups (the list of quasisimple groups with large primitive linear
representations).

**Use in the paper.** `matrix:step-2-large-local-components-diagonal-links` (before `thm:large-component`) and `app:matrix-components` ("The
local structural input and its construction", in the proof of `thm:large-component`): for a
sufficiently large absolute `c₀`, if `P ≤ GL(r, p)` is irreducible and linearly primitive with
`|P| > p^{c₀ r}`, then `P` has a normal quasisimple subgroup `S` with `[P : S] ≤ p^{5r}` whose
simple `F_p`-constituent `X` is a standard module (`matrix:step-1-invariant-subspaces-imprimitive-systems`). Consumer:
`GroupIso.MatrixGroup.thm_large_component` (item 1, `LocalSpec`), through the local construction
of `matrix:local-structural-input-its-construction`.

**Statement.** This is a derived form. [HMPQ19, Thm 3.1] describes the moving tensor factor `U`
of `W` over `F`; the paper absorbs the extension of scalars `F ⊗_K` into the multiplicity space
(`matrix:local-structural-input-its-construction`) and uses the consequence that every simple `F_p S`-submodule `X` of `W`
is a standard module: `S` acts on `X` as a classical group (`SL`, `Sp`, `SU`, `Ω`) on its natural
module over a finite field of characteristic `p` (`IsClassicalNatural 0 0`), or `S ≅ Alt_m` acts
on `X` as the fully deleted permutation module (`IsFullyDeletedModule`). `W|_S` is homogeneous
(`app_matrix_homogeneous_homogeneous`), so "every" and "some" simple submodule are equivalent.

*Why the source's statement is not written.* It is phrased through the generalized Fitting
subgroup `F^*(Q)` and the field `F = Z(End_{F^*(Q)}(W))` over which the tensor decomposition is
taken, and through an abstract isomorphism `R ≅ Cl(d, K)` with "the natural `Cl(d, K)`-module"
of the abstract group over the subfield `K ≤ F`. Neither Mathlib nor this project defines
`F^*(Q)` (the layer `E(Q)` and the Fitting subgroup), and the project has natural classical
modules only in concrete coordinates (`IsClassicalNatural`), not as a module attached to an
abstract classical group. These could be defined, but the manuscript uses none of them outside
this citation. The step from the source to the stated consequence is `app:matrix-components` and is
trusted, not verified.

The constant is a natural number `c` with the threshold `p^{c r}`, `r = dim_{F_p} W`, as in
`|Q| > |W|^{c₆}`; any `c₀ ≥ c` also works. Small dimensions are harmless: `|P| ≤ |GL(r, p)| <
p^{r²}`, so for `r < c` the size hypothesis fails and the axiom says nothing (in particular for
`r = 1`). Linear primitivity is `IsLinearlyPrimitiveRel P ⊥ ⊤` (it includes irreducibility and
`W ≠ 0`). The action of `S` on `X` is the unique `ρ` with `ρ s x = s x`.

**Imports.** The §5 definition module `GroupIso.MatrixGroup.Linear` (the vocabulary of
classical groups and standard modules), under the exception of conventions.md, kind 4.

**Formalization status.** Axiom (derived form); depends on CFSG.
-/

namespace GroupIso.Cited

open GroupIso.MatrixGroup

/-- [JZP11, Prop 5.7] in the form [HMPQ19, Thm 3.1], derived form (`app:matrix-components`).
There is an absolute constant `c` such that, if `P ≤ GL(W)` is irreducible and linearly primitive
on the `F_p`-space `W`, `r = dim W`, and `|P| > p^{c r}`, then `P` has a quasisimple normal
subgroup `S` with `[P : S] ≤ p^{5r}`, and `S` acts on every simple `S`-submodule `X ≤ W` as a
standard module (a natural classical module in characteristic `p` or a fully deleted
alternating module). Depends on CFSG. -/
axiom jzp11_largePrimitive : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W]
    [Module (ZMod p) W] [Module.Finite (ZMod p) W] (P : Subgroup (GLin (ZMod p) W)),
    IsLinearlyPrimitiveRel P ⊥ ⊤ →
    p ^ (c * Module.finrank (ZMod p) W) < Nat.card P →
    ∃ S : Subgroup (GLin (ZMod p) W), S ≤ P ∧ (S.subgroupOf P).Normal ∧ IsQuasisimple S ∧
      S.relIndex P ≤ p ^ (5 * Module.finrank (ZMod p) W) ∧
      ∀ X : Submodule (ZMod p) W, IsInvariant S X → IsIrreducibleRel S ⊥ X →
        ∃ ρ : S →* (X →ₗ[ZMod p] X),
          (∀ (s : S) (x : X), ((ρ s x : X) : W) = ((s : GLin (ZMod p) W) : W →ₗ[ZMod p] W) x) ∧
          IsStandardModule ρ

end GroupIso.Cited
