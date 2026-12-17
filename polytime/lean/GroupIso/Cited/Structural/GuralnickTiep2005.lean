import GroupIso.Cited.Structural.SteinbergLectures

/-!
# Guralnick–Tiep: adjoint and square constituents, in derived form

**Citation.** [GuralnickTiep2005] R. M. Guralnick and P. H. Tiep, *Decompositions of small tensor
powers and Larsen's conjecture*, Represent. Theory 9 (2005), 138–208, §3.2 ("Modular case"). For
`G = GL(V)`, `d = dim V ≥ 2`, `V ⊗ V^*` has a unique submodule `T(V)` with `V ⊗ V^*/T(V) ≅ 1`
(the trace-zero part) and a unique trivial submodule `I` (the scalars), and
`A(V) = T(V)/(T(V) ∩ I)` is the only nontrivial irreducible composition factor. For
`G = Sp(V)`, `d ≥ 4`, or `G = O(V)`, `d ≥ 5`, and `Y ∈ {S²(V), Λ²(V)}`: if `Hom_G(Y, 1) = 0` then
`T(V) = Y`, `I = 0`; otherwise `Y` has a unique submodule `T(V)` with `Y/T(V) ≅ 1` and a unique
trivial submodule `I`; in both cases `T(V)/(T(V) ∩ I)` (`S̃²(V)`, resp. `Λ̃²(V)`) is the only
nontrivial irreducible composition factor of `Y` (`S²` only for odd characteristic). Here `G` is
the algebraic group over an algebraically closed field.

**Why derived form.** §3.2 is about the algebraic groups `GL(V)`, `Sp(V)`, `O(V)` over an
algebraically closed field; the manuscript needs the same constituents for its *finite* derived
groups over their defining fields. These constituents have restricted highest weights
(`ω_1 + ω_{n-1}`, `ω_2`, `2ω_1`), so [SteinbergLectures, Thm 43] keeps them irreducible over the
algebraic closure on the finite groups (`family:odd-image`: "the equal-twist weights are restricted
even at `p = 3`"). Algebraic groups and rational modules are not in Mathlib, so the axioms state
this combined consequence, for the concrete modules in matrix coordinates, as absolute irreducibility
over the defining field (`IsAbsIrredSubquot`).

**Use in the paper.** `family:odd-image` (`family:matrix-enveloping-algebras-injective-quotients` and proof of `family:odd-image`: the scalar and
simple constituents of the classical square and adjoint modules, with the table of `family:odd-image`); `family:binary-adjoint` (`family:adjoint-modules`: the scalar and simple trace-zero adjoint types for
`SL` and `SU` in characteristic 2); `cubic:detection` (`cubic:highest-weight-setup`, an internal step).

**Modules.** For a basic module `A = V^{[r]}` (`d = false`) or `(V^{[r]})^*` (`d = true`) of one
factor (`clBasicHom p F r d`), `End_K(V_A) ≅ V_A ⊗ V_A^*` under conjugation `X ↦ A X A⁻¹` is
`clPairRep p F r d r (!d)` (the contragredient of `A` is `clBasicHom p F r (!d)`), and the tensor
square `V_A ⊗ V_A` (`X ↦ A X Aᵀ`) is `clPairRep p F r d r d`. The axioms are stated for every `r`
and `d`: these are the equal-twist products of `family:odd-image`, and a
Frobenius twist is not a `K`-linear change of coordinates, so stating only `r = 0` would leave a
semilinear transport to P2. For a form with Gram matrix `B` invariant under `A` (`Aᵀ B A = B`), the
form-self-adjoint matrices `B⁻¹ Xᵀ B = X` form the module `M` of the table in `family:odd-image`
(`≅ Λ²V_A` for `Sp`, `≅ S²V_A` for `O`, via `X ↦ X B⁻¹`), and the form-skew-adjoint matrices
`B⁻¹ Xᵀ B = -X` form the complementary summand (`≅ S²V_A` for `Sp`, `≅ Λ²V_A` for `O`). In odd
characteristic `End_K(V_A) = Sa ⊕ Sk`. For `SU`, the Hermitian matrices of the table are a `K₀`-form
of `End_K(V)`; passing from `K` to `K₀` is elementary Galois descent (a `K₀`-subspace `M` with
`M ⊗_{K₀} K = End_K(V)`) and is not part of the axiom.

**A further source, and a citation gap.** The irreducibility of `S²V` (odd `p`) and `Λ²V` for
`SL(V)`, used for the ordinary squares of `SL` and `SU` (`guralnickTiep05_square_absIrred`), is not
stated in §3.2, which treats `GL(V)` only through `V ⊗ V^*`; `family:odd-image` nevertheless attributes
all "algebraic-group constituents" to [GuralnickTiep2005, §3.2]. That was a citation gap in the
manuscript; since 2026-11-21 `family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image` cite [Lubeck01] for it. The source is
[Lubeck01] F. Lübeck, *Small degree representations of finite
Chevalley groups in defining characteristic*, LMS J. Comput. Math. 4 (2001), 135–169,
**Theorem 5.1, Table 2** (rank `l > 11`, `p`-restricted weights): for type `A_l`,
`dim L(ω_2) = l(l+1)/2 = dim Λ²V` (all `p`) and `dim L(2ω_1) = (l+1)(l+2)/2 = dim S²V` (odd `p`,
where `2ω_1` is restricted). Since `S²V` and `Λ²V` have highest weights `2ω_1`, `ω_2` with
multiplicity one, they contain `L(2ω_1)`, `L(ω_2)` as composition factors, and equal dimensions make
them irreducible. The same table confirms the other dimensions used here (Lübeck labels the natural
module `ω_l` for types `B`, `C`, `D`): `A_l`: `dim L(ω_1 + ω_l) = l² + 2l - [p ∣ l + 1]` (`A(V)`);
`C_l`: `dim L(ω_{l-1}) = 2l² - l - 1 - [p ∣ l]` (`Λ̃²V`) and `dim L(2ω_l) = 2l² + l = dim S²V`;
`D_l`, odd `p`: `dim L(ω_{l-1}) = 2l² - l = dim Λ²V` and `dim L(2ω_l) = 2l² + l - 1 - [p ∣ l]`
(`S̃²V`); `B_l`, odd `p`: `dim L(ω_{l-1}) = 2l² + l = dim Λ²V` and
`dim L(2ω_l) = 2l² + 3l - [p ∣ 2l + 1]` (`S̃²V`).

**Formalization status.** Axioms (derived form); the derivations are trusted.
-/

namespace GroupIso.Cited

open GroupIso.Classical Matrix

section Defs

variable {K : Type*} [Field K] {n : ℕ}

/-- The form adjoint `X ↦ B⁻¹ Xᵀ B` for a Gram matrix `B`. -/
noncomputable def formAdjEnd (B : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun X := B⁻¹ * Xᵀ * B
  map_add' X Y := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.transpose_smul]

/-- The trace-zero matrices `M₀ = ker tr`. -/
def traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)

/-- The scalar matrices `K · I`. -/
def scalarLine : Submodule K (Matrix (Fin n) (Fin n) K) := K ∙ (1 : Matrix (Fin n) (Fin n) K)

end Defs

/-- **The adjoint constituent of `SL_n` and `SU_n`** (derived form of [GuralnickTiep2005, §3.2] with
[SteinbergLectures, Thm 43]).

Let `D` be a stable special linear or special unitary group over a finite field `K` (any
characteristic) and `A = V^{[r]}` or `(V^{[r]})^*`. On `End_K(V_A) = Mat(n, K)` under conjugation
`X ↦ A X A⁻¹`, the subquotient `M₀/(M₀ ∩ K I)` (`M₀` the trace-zero matrices) is absolutely
irreducible. It is the Frobenius twist `A(V)^{[r]}` of the only nontrivial composition factor of
`V ⊗ V^*`; the remaining factors are the trivial `M/M₀` and, when `p ∣ n`, `K I ≤ M₀`.

*Derivation (trusted).* [GuralnickTiep2005, §3.2] identifies `A(V) = T(V)/(T(V) ∩ I)` as the
irreducible nontrivial constituent for the algebraic `GL(V)` (`T(V) = M₀`, `I = K I`); scalars act
trivially, so it is `L(ω_1 + ω_{n-1})` for `SL_n` (dimension `n² - 1 - [p ∣ n]`, [Lubeck01,
Table 2]). It is self-dual, and its twist by `r` is `L(p^r (ω_1 + ω_{n-1}))`, a single restricted
digit, which after reduction of `r` modulo `e` (modulo `f` for `SU_n(q₀)`, where the twist by `f` is
the dual) is `q`-restricted (`q₀`-restricted). [SteinbergLectures, Thm 43] keeps it irreducible over
the algebraic closure on `SL_n(q)` and on the twisted group `SU_n(q₀)`. The conjugation module of
`A^*` is that of `A` transposed, and `M₀`, `K I` are transpose-stable.

*Used at* `family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image` (rows `SL_n` and `SU_n`), `family:adjoint-modules` and
`family:binary-adjoint`; through `family:binary-adjoint`, at `family:binary-images`
(`family:binary-images`, the adjoint block of a special linear factor in characteristic two:
consumer `W20CogenSL.chain_mem_aug`, used by `W17Cogen.envCoverK_fqOut_adjoint`). -/
axiom guralnickTiep05_adjoint_absIrred {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) (r : ℕ) (d : Bool) :
    IsAbsIrredSubquot (clPairRep p F r d r (!d)) traceZeroSub (traceZeroSub ⊓ scalarLine)

/-- **The form-adjoint constituents of `Sp_n` and `Ω_n`, odd characteristic** (derived form of
[GuralnickTiep2005, §3.2] with [SteinbergLectures, Thm 43]).

Let `p` be odd, `D` a stable symplectic group `Sp(J)` or derived orthogonal group `Ω(Q)` over a
finite field `K` of characteristic `p`, `A = V^{[r]}` or `(V^{[r]})^*`, and `B` an invertible Gram
matrix of an `A`-invariant bilinear form (`A(g)ᵀ B A(g) = B`; e.g. the entrywise Frobenius twist of
`J`, resp. of the polar Gram matrix of `Q`, for `A = V^{[r]}`). On `Mat(n, K)` under conjugation
`X ↦ A X A⁻¹`, with `Sa` the `B`-self-adjoint and `Sk` the `B`-skew-adjoint matrices:

1. `(Sa ∩ M₀)/(Sa ∩ M₀ ∩ K I)` is absolutely irreducible (`M₀` the trace-zero matrices);
2. `Sk` is absolutely irreducible.

*Derivation (trusted).* `V_A` is absolutely irreducible, so an invariant form is unique up to a
scalar, and `Sa`, `Sk` do not depend on the scalar; it suffices to take the twisted canonical form.
Via `X ↦ X B⁻¹`, `Sa ≅ Λ²V_A` and `Sk ≅ S²V_A` for `Sp`, and `Sa ≅ S²V_A` and `Sk ≅ Λ²V_A` for `O`;
the contraction with the form is the trace and the invariant is `I`. By [GuralnickTiep2005, §3.2]
(`d ≥ 4` for `Sp`, `d ≥ 5` for `O`), `T(V)/(T(V) ∩ I)` is the only nontrivial constituent of
`Y = Λ²V` (`Sp`) or `S²V` (`O`), and `Y = T(V)` is irreducible when `Hom_G(Y, 1) = 0` (`S²V` for
`Sp`, `Λ²V` for `O`, in odd characteristic). §3.2 works with the full, disconnected algebraic
`O(V)`; restriction to `SO(V)` and to `Spin(V)` keeps these constituents irreducible, because their
highest weights `2ω_1` and `ω_2` are fixed by the graph automorphism (type `D`), so they are the
irreducible `SO(V)`-modules `L(2ω_1)`, `L(ω_2)` (the dimensions agree with [Lubeck01, Thm 5.1,
Table 2]). The weights `ω_2`, `2ω_1` are `q`-restricted for odd `q`; their twists by `r` are single
digits (self-dual modules, so `A^*` gives the same types). [SteinbergLectures, Thm 43] keeps them
irreducible over the algebraic closure on `Sp_n(q)` and on `Spin^±_n(q)`, which acts through
`Ω^±_n(q)` (the twisted analogue `²D_m` included; the graph automorphism fixes both weights).

*Used at* `family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image` (rows `O_n` and `Sp_n`, and the semisimple
complements in clause (2)). -/
axiom guralnickTiep05_formAdjoint_absIrred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {K : Type} [Field K]
    [Fintype K] [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : (∃ J, F = .symplectic J) ∨ ∃ Q, F = .orthogonal Q) (r : ℕ) (d : Bool)
    (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (hinv : ∀ g, ((clBasicHom p F r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * B *
      ((clBasicHom p F r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = B) :
    IsAbsIrredSubquot (clPairRep p F r d r (!d))
        (LinearMap.ker (formAdjEnd B - 1) ⊓ traceZeroSub)
        (LinearMap.ker (formAdjEnd B - 1) ⊓ traceZeroSub ⊓ scalarLine) ∧
      IsAbsIrredSubquot (clPairRep p F r d r (!d)) (LinearMap.ker (formAdjEnd B + 1)) ⊥

/-- **The ordinary square of `SL_n` and `SU_n`, odd characteristic** (derived form of
[Lubeck01, Thm 5.1, Table 2] with [SteinbergLectures, Thm 43]; `family:odd-image` attributes it to
[GuralnickTiep2005, §3.2], which does not state it: see the module docstring).

Let `p` be odd, `D` a stable special linear or special unitary group over a finite field `K` of
characteristic `p`, and `A = V^{[r]}` or `(V^{[r]})^*`. On the tensor square
`V_A ⊗ V_A = Mat(n, K)`, `X ↦ A X Aᵀ`, the symmetric matrices (`S²V_A`) and the alternating
matrices (`Λ²V_A`) are each absolutely irreducible.

*Derivation (trusted).* For the algebraic `SL(V)` in odd characteristic, `S²V = L(2ω_1)` and
`Λ²V = L(ω_2)` ([Lubeck01, Table 2]: equal dimensions, see the module docstring). Their twists by
`r` and their duals `L(2ω_{n-1})`, `L(ω_{n-2})` are single restricted digits, `q`-restricted after
reduction of `r` (also `q₀`-restricted for `SU_n(q₀)`, where a twist by `f` is the dual), so
[SteinbergLectures, Thm 43] keeps them irreducible over the algebraic closure on `SL_n(q)` and
`SU_n(q₀)`.

*Used at* `family:odd-image` ("natural squares have highest weights `2ω_1` and
`ω_2`"; the semisimple part of clause (2), including dual squares and the `SU` dual square). -/
axiom guralnickTiep05_square_absIrred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {K : Type} [Field K]
    [Fintype K] [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) (r : ℕ) (d : Bool) :
    IsAbsIrredSubquot (clPairRep p F r d r d) (LinearMap.ker (transposeEnd - 1)) ⊥ ∧
      IsAbsIrredSubquot (clPairRep p F r d r d) (LinearMap.ker (transposeEnd + 1)) ⊥

end GroupIso.Cited
