import GroupIso.MatrixGroup.Linear
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Automorphisms of the finite classical simple groups

**Citation.** [Ste60] R. Steinberg, *Automorphisms of finite linear groups*, Canad. J. Math. 12
(1960), 606–615, §§3.2–3.6 (`Steinberg60` in main.tex): every automorphism of a finite simple
classical group is a product of inner, diagonal, field and graph automorphisms.

**Use in the paper.** Two uses, one axiom each.

* `lem:multiplicity-bound` (proof of `lem:multiplicity-bound`): for a classical factor of natural
  dimension `a` over a field `K` with `[K : F_p] = f`, the diagonal and field automorphisms number
  at most `p^{O(fa)}` and the graph automorphisms form a group of bounded order, so
  `|Out(D/Z(D))| = p^{O(d)}`. Axiom `steinberg60_out_classical` (the count). Consumers:
  `GroupIso.MatrixGroup.lem_multiplicity_bound_index` (the index bound `[A₀ : D] ≤ p^{O(d)}`) and
  `GroupIso.Deg2.R2bIndex.outCard_factor_le`, hence `GroupIso.Deg2.R2b.selected_index` (the same
  bound with `κ = 1`, as used by `transport:joint-core` in step R2 of `thm:deg2`).
* `thm:large-component` (proof of `thm:large-component`, item 4: the diagonal links in natural
  coordinates): in the stable range every isomorphism between the simple central quotients of two
  linked classical components is induced by a semilinear map of the natural modules, or of one
  natural module with the dual of the other, up to scalars. Axiom `steinberg60_iso_semilinear`
  (the description, applied to an isomorphism between two classical groups; see its docstring).
  Consumer: `GroupIso.MatrixGroup.LCLink.link_core`, hence `GroupIso.MatrixGroup.LC.diagonal_link`.

**Statement of `steinberg60_out_classical`.** The axiom states the count the paper draws from
Steinberg's description (`lem:multiplicity-bound`), not the description itself. The count is not
derived from `steinberg60_iso_semilinear` in Lean, and the counting step is therefore trusted with
the citation. A derivation was assessed in wave 23 (key `Clean`) and is not routine:
`steinberg60_iso_semilinear` writes each automorphism of `T/Z(T)` through a field automorphism
(at most `|K|` of them), the natural/dual choice and an intertwining matrix, but bounding the
outer automorphisms needs the number of diagonal automorphisms, the index of `K^× T` in its
normaliser in `GL(a, K)`. That index needs, for each kind, the uniqueness up to scalars of the
invariant form (stated in the project only for Witt index `≥ 32`, whereas the axiom allows Witt
index `0`, so a Witt-index argument over finite fields would be needed too), perfectness (to
remove a scalar character), and for `Ω` the index `[O(Q) : Ω(Q)] ≤ 4` (spinor norm and Dickson
invariant).

The classical group is `T ≤ GL(a, K)` in natural coordinates (`IsClassicalMatrixGroup 64 0`:
`SL_a(K)`; `Sp_a(K, B)`, `B` nondegenerate alternating; `SU_a(K, B)`, `B` nondegenerate
`σ`-Hermitian, `σ` of order two; or `Ω_a(K, Q) = [O(Q), O(Q)]`, `Q` with nondegenerate polar form),
with `a ≥ 64`. `|Out(T/Z(T))|` is the index of the inner automorphisms `MulAut.conj` in
`Aut(T/Z(T))`, and the bound is `|K|^{c a} = p^{c f a}` for an absolute constant `c`.

*Why it holds for every such `T`.* For `a ≥ 64` each `T` is quasisimple with scalar centre, and
`T/Z(T)` is the simple group `PSL_a(q)`, `PSp_a(q)`, `PSU_a(q)` (`|K| = q²`) or `PΩ_a(q)`:
`SL`, `Sp`, `SU` are perfect with simple central quotient for `a ≥ 5`; and `[O(Q), O(Q)] = Ω(Q)`,
because `O(Q)/Ω(Q)` is an elementary abelian `2`-group (determinant and spinor norm in odd
characteristic, Dickson invariant in characteristic `2`) and `Ω(Q)` is perfect for `a ≥ 7`. The
known orders (Kleidman–Liebeck, Table 5.1.A) are, with `|K| = p^f`: `2·(a, q-1)·f` for `PSL`;
`(a, q+1)·f` for `PSU` (`f = [K : F_p]`, twice the degree of `q`); `(2, q-1)·f` for `PSp`
(`a ≥ 6`); `2f` for `PΩ` in odd dimension; `2·(4, q^{a/2} ∓ 1)·f` for `PΩ^±` in even dimension
`a ≥ 10`. Hence `|Out(T/Z(T))| ≤ 8·a·f ≤ 2^{f a} ≤ |K|^a` (as `f a ≥ 64`), so `c = 1` already
works. The hypothesis `a ≥ 64` excludes all small cases: triality (`PΩ⁺₈`), the graph
automorphism of `Sp₄(2^e)`, the non-perfect groups over tiny fields and the exceptional
isomorphisms. The consumer gets it from `a > C_*` (`thm:large-component`); no quasisimplicity
hypothesis is needed.

**Dependence on the classification.** None, for either axiom: Steinberg's theorem concerns the
classical groups directly, and the isomorphisms among the classical simple groups used by
`steinberg60_iso_semilinear` follow from Artin's comparison of their orders [Art55].

**Imports.** The §5 definition module `GroupIso.MatrixGroup.Linear` (the vocabulary of
classical groups and standard modules), under the exception of conventions.md, kind 4.

**Formalization status.** Both axioms; to be formalized. `steinberg60_iso_semilinear` is in
derived form (status `cited (derived form)`, since wave 23): Steinberg's theorem concerns the
inner, diagonal, field and graph automorphisms of an abstract Chevalley or twisted group, defined
from its root datum, which Lean does not have; the axiom states the consequence the manuscript
draws at `thm:large-component` for two matrix groups in natural coordinates, combining [Ste60] with
Artin's comparison of orders [Art55], the classification of the forms over finite fields and the
description of the automorphisms in natural coordinates [KL90, §2.1]. That derivation is trusted,
not verified (see the axiom's docstring, steps 1–6).
-/

namespace GroupIso.Cited

open GroupIso.MatrixGroup Matrix

/-- [Ste60, §§3.2–3.6], the count used at `lem:multiplicity-bound`. There is an absolute constant `c`
such that, for a finite field `K` and a classical group `T ≤ GL(a, K)` (`SL`, `Sp`, `SU`, `Ω`) in
natural coordinates with `a ≥ 64`, the simple group `S = T/Z(T)` has `|Out(S)| ≤ |K|^{c a}`. -/
axiom steinberg60_out_classical : ∃ c : ℕ, ∀ (K : Type) [Field K] [Fintype K] (a : ℕ)
    (T : Subgroup (GL (Fin a) K)), IsClassicalMatrixGroup 64 0 T →
    (MulAut.conj : T ⧸ Subgroup.center T →* MulAut (T ⧸ Subgroup.center T)).range.index ≤
      Fintype.card K ^ (c * a)

/-- [Ste60, §§3.2–3.6], with [Art55] and [KL90, Thm 2.1.4], used at `thm:large-component`: **an
isomorphism
between the central quotients of two classical groups in natural coordinates is induced by a
semilinear map, possibly composed with the inverse transpose, up to scalars.**

*Citation.* [Ste60] R. Steinberg, *Automorphisms of finite linear groups*, Canad. J. Math. 12
(1960), 606–615, Thm 3.2 and §§3.3–3.6: every automorphism of a Chevalley group or of one of
Steinberg's twisted groups (his §2), in particular of `PSL`, `PSp`, `PSU` and `PΩ`, is a product
of inner, diagonal, field and graph automorphisms (checked against the text of the paper).
[Art55] E. Artin, *The orders of the classical simple groups*, Comm. Pure Appl. Math. 8 (1955),
`sec:techniques`: two simple classical groups of the same order are isomorphic, except the pairs
`(PSL_4(2), PSL_3(4))` and `(PΩ_{2m+1}(q), PSp_{2m}(q))` with `m ≥ 3` and `q` odd, which are not.
[KL90] P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
LMS Lecture Note Series 129, 1990, Thm 2.1.4: in natural coordinates, the automorphisms of the
simple classical groups are induced by semisimilarities and, for `SL`, the inverse transpose,
except for `Sp_4(2^f)` and `Ω⁺_8(q)`. The theorem number in [KL90] was checked only through a
citing paper (Bors, arXiv:1608.00131); the source text was not available (as for
`kleidmanLiebeck90_classical_quasisimple`).

*Use in the paper.* `thm:large-component` (proof of `thm:large-component`, item 4): "The
stable-rank classical automorphism theorem states that inner, diagonal, field and graph
automorphisms exhaust the possibilities [Ste60, §§3.2–3.6]. In this range graph automorphisms give
the natural/dual alternative or a formed-space isometry; the triality case has been excluded.
Inner and diagonal changes are included among the intertwiner solutions." The paper applies it to
the identification `ρ_s(q) Z ↦ ρ_{s'}(q) Z` (`q ∈ Q_I`) between the simple central quotients of
two linked classical components `S_s`, `S_{s'}` of one factor `Q_I`, in their natural coordinates.
These are two possibly different matrix groups, so besides Steinberg's description of `Aut(S)`
the step needs that isomorphic simple classical groups in this range have the same type, natural
dimension and field, which follows from [Art55]; `thm:large-component` says so since 2026-11-21. The scalar
discrepancy is then removed by the paper's own argument (`thm:large-component`: a scalar
homomorphism from a perfect group is trivial), proved in Lean
(`GroupIso.MatrixGroup.LCLink.link_core`).

*Statement.* `G` is any group with homomorphisms `π₁ : G → GL(a₁, K₁)`, `π₂ : G → GL(a₂, K₂)`
over finite fields whose images `T₁`, `T₂` are classical groups in natural coordinates in the
sense of `IsClassicalMatrixGroup 64 0`: `SL_a(K)`; `Sp_a(K, B)`, `B` nondegenerate alternating;
`SU_a(K, B)`, `B` nondegenerate `τ`-Hermitian for an involution `τ` of `K`; or
`Ω_a(K, Q) = [O(Q), O(Q)]`, `Q` with nondegenerate polar form; and `a ≥ 64`. The hypothesis `hZ`
says that `π₁ g` is central in `T₁` exactly when `π₂ g` is central in `T₂`, i.e. `g ↦ g` induces
an isomorphism `T₁/Z(T₁) ≅ T₂/Z(T₂)`. The conclusion gives a field isomorphism `σ : K₁ ≅ K₂`, a
choice `dual` between the natural and the dual alternative, and a `K₂`-matrix `T` of size
`a₂ × a₁` that is bijective (so `a₁ = a₂`), such that for every `g` there is a scalar `c` with
`π₂(g) T = c · T φ(π₁(g))`, where `φ(h) = σ(h)` (entrywise) or `φ(h) = (σ(h)⁻¹)ᵀ`. Equivalently,
`π₂(g) = c · T φ(π₁(g)) T⁻¹`. This is the form of `LinkSpec` (`GroupIso.MatrixGroup.Components`)
up to the scalar. Neither the uniqueness of `T` up to scalars nor anything about the scalars is
asserted.

*Why it holds for every instance.* Write `S_i = T_i/Z(T_i)`.
1. For `a ≥ 64` each `T_i` is quasisimple with `Z(T_i) = T_i ∩ K_i^×` (the natural module is
   absolutely irreducible), and `S_i` is the simple group `PSL_a(q)`, `PSp_a(q)`, `PSU_a(q)`
   (`|K| = q²`) or `PΩ_a(q)`, `PΩ^±_a(q)` (see `kleidmanLiebeck90_classical_quasisimple`). The
   group `T_i` is defined over the whole field `K_i`, so `|K_i|` is determined by `S_i` (it is
   `q`, or `q²` for `PSU_a(q)`).
2. By `hZ` and the surjectivity of `π_i` onto `T_i`, `g ↦ g` induces an isomorphism `S₁ ≅ S₂`. By
   Artin's order comparison [Art55], simple classical groups of natural dimension at least `64`
   of different kinds, dimensions or field orders have different orders, except the pairs
   `PΩ_{2m+1}(q)`, `PSp_{2m}(q)`. For even `q` these are isomorphic, but the orthogonal group does
   not occur here: in characteristic `2` the polar form `Q + Qᵀ` of `Q` is alternating, hence
   degenerate in odd dimension, and `IsClassicalMatrixGroup` requires it nondegenerate. In odd
   characteristic `PΩ_{2m+1}(q)` and `PSp_{2m}(q)` have the same order but are not isomorphic
   (`m ≥ 3`); `PΩ⁺_{2m}(q) ≇ PΩ⁻_{2m}(q)`; groups of one kind with different dimensions or field
   orders are not isomorphic. Hence `T₁` and `T₂` have the same kind (and Witt type), `a₁ = a₂`,
   and `|K₁| = |K₂|`, so there is a field isomorphism `τ : K₁ ≅ K₂`.
3. `τ(T₁)` (entrywise) is the classical group of the same kind over `K₂` for the transported form
   (for `SU`, `τ τ₁ τ⁻¹` is the unique involution of `K₂`). Over a finite field, nondegenerate
   alternating forms of one dimension are all equivalent, so are nondegenerate Hermitian forms,
   and quadratic forms with nondegenerate polar form are determined up to similarity by their
   dimension and Witt type, which is fixed by the group (step 2); similar forms have the same
   `Ω`. Hence `T₂ = A τ(T₁) A⁻¹` for some `A ∈ GL(a, K₂)`.
4. Let `β : S₁ ≅ S₂` be the given isomorphism and `γ : S₁ ≅ S₂` the one induced by
   `h ↦ A τ(h) A⁻¹`. Then `α = β ∘ γ⁻¹` is an automorphism of `S₂`.
   By [Ste60, §§3.2–3.6], `α` is a product of inner, diagonal, field and graph
   automorphisms, and in natural coordinates with `a ≥ 64` each of them is induced on `T₂` by a map
   `h ↦ M ε(ρ(h)) M⁻¹` with `M ∈ GL(a, K₂)`, `ρ` a field automorphism applied entrywise and `ε` the
   identity or the inverse transpose ([KL90, Thm 2.1.4]): inner and diagonal automorphisms by
   conjugation with `GL` (for `SL`) or the similitude group (for `Sp`, `SU`, `Ω`); field
   automorphisms by a field automorphism applied entrywise followed by conjugation with a matrix
   carrying the transported form back to the original one (forms of one kind are equivalent, step 3;
   the form need not have entries in `F_p`, e.g. for `Ω⁻` over `F_4`); the graph automorphism of
   `A_{a-1}` (`SL`, `a ≥ 3`) by the inverse transpose, and that of `D_m` (`Ω⁺_{2m}`) by an isometry
   outside `SO`, resp. of Dickson invariant `1` (a formed-space isometry). Triality needs `D₄` and
   the extra graph automorphism of `C₂` in characteristic `2` needs `a = 4`, both excluded by
   `a ≥ 64`; `B_m` with `q` odd and `C_m` with `m ≥ 3` have no graph automorphism, and for the
   twisted kinds `²A`, `²D` the graph automorphisms are field automorphisms. Maps of this form are
   closed under composition (the inverse transpose commutes with entrywise field automorphisms and
   turns conjugation by `M` into conjugation by `M⁻ᵀ`).
5. In the composition `β = α ∘ γ`, the automorphism `ε ∘ ρ` sends conjugation by `A` to
   conjugation by `ε(ρ(A))`. Thus `β` is induced by `h ↦ T φ(h) T⁻¹`, where
   `T = M ε(ρ(A))`, `σ = ρ ∘ τ` and `φ(h) = ε(σ(h))`. For every `g`, the matrices `π₂(g)`
   and `T φ(π₁(g)) T⁻¹` agree modulo `Z(T₂)`. This gives the required scalar by step 1.
6. The dual alternative is needed only for `SL`; it is also correct for the other kinds, where it
   is a formed-space isometry: `h⁻ᵀ = B h B⁻¹` on `Sp(B)`, `((h^τ)⁻¹)ᵀ = B h B⁻¹` on `SU(B)`, and
   `h⁻ᵀ = (Q + Qᵀ) h (Q + Qᵀ)⁻¹` on `Ω(Q)`. The axiom only asserts that some alternative works.
   In particular `σ` is not unique: on `SU(B)`, `σ ∘ τ₁` with the natural alternative and `σ`
   with the dual one differ by conjugation with `σ(B)ᵀ`. For `Ω` the definition `[O(Q), O(Q)]`
   is the group `Ω` of [KL90] and [Taylor92, Ch. 11] (see
   `kleidmanLiebeck90_classical_quasisimple`), the group to which Steinberg's theorem applies.

*Status.* Cited (derived form), see the module docstring: Steinberg's statement is about the
automorphisms of abstract Chevalley and twisted groups, which cannot be written in Lean; the
axiom is the consequence for matrix groups in natural coordinates that the manuscript derives at
`thm:large-component` (steps 1–6 above), and that derivation is trusted, not verified.

*Dependence on the classification.* None (see the module docstring). -/
axiom steinberg60_iso_semilinear (G : Type) [Group G] (K₁ K₂ : Type) [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] (a₁ a₂ : ℕ) (π₁ : G →* GL (Fin a₁) K₁) (π₂ : G →* GL (Fin a₂) K₂)
    (h₁ : IsClassicalMatrixGroup 64 0 π₁.range) (h₂ : IsClassicalMatrixGroup 64 0 π₂.range)
    (hZ : ∀ g, (∀ h, π₁ g * π₁ h = π₁ h * π₁ g) ↔ (∀ h, π₂ g * π₂ h = π₂ h * π₂ g)) :
    ∃ (σ : K₁ ≃+* K₂) (dual : Bool) (T : Matrix (Fin a₂) (Fin a₁) K₂),
      Function.Bijective (fun y => T *ᵥ y) ∧
      ∀ g, ∃ c : K₂, ((π₂ g : GL (Fin a₂) K₂) : Matrix (Fin a₂) (Fin a₂) K₂) * T =
        c • (T * (if dual then
          ((((π₁ g : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁).map σ)⁻¹)ᵀ
          else ((π₁ g : GL (Fin a₁) K₁) : Matrix (Fin a₁) (Fin a₁) K₁).map σ))

end GroupIso.Cited
