import GroupIso.Cited.Structural.SteinbergLectures

/-!
# Square constituents: absolute irreducibility and actual square submodules

**Citation.** [GuralnickTiep2005] R. M. Guralnick and P. H. Tiep, *Decompositions of small tensor
powers and Larsen's conjecture*, Represent. Theory 9 (2005), 138–208, **§3.2**
(the composition factors of the squares `S²V`, `Λ²V` and of `V ⊗ V^*` for the classical groups in
their defining characteristic), with [SteinbergLectures] R. Steinberg, *Lectures on Chevalley
Groups*, Yale University, 1967, **Theorem 41** (tensor-product theorem) and **Theorem 43**
(restriction of `q`-restricted simple modules to the finite groups, including the twisted groups);
the statements of Theorems 41 and 43 are recalled in
`GroupIso/Cited/Structural/SteinbergLectures.lean`.

**Use in the paper.** The `2 + 1` case of `cubic:detection` uses the square constituents described in
`cubic:different-twists` and `cubic:independent-factors`. The proof then passes to the finite
group in `cubic:finite-restriction` and descends in `cubic:field-descent`.
For two occurrences on one factor, `cubic:different-twists` uses "actual square submodules" (the symmetric and alternating
summands of a pure square in odd characteristic, the whole pure square in characteristic two, the
whole mixed square for a natural–dual pair; a self-dual natural module reduces a mixed product to
the pure case, `cubic:highest-weight-setup`), each with "at most one restricted quadratic simple type apart from
trivial and Frobenius-natural types" (the square constituents of [GuralnickTiep2005, §3.2], cited
at `cubic:highest-weight-setup`, and with [Lubeck01, Thm 5.1, Table 2] for `S²V`, `Λ²V` of `SL`, `SU` at
`family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image`); with distinct exponents the square is a simple product (Theorem 41: "products
with distinct Frobenius-twist exponents are simple", `family:odd-image`; the cubic analogue is `cubic:different-twists`).
For `SU_n(q)`, write `q = p^f` and `K = 𝔽_{q²}`. Normalize exponents modulo `f` using
`V^{[a+f]} ≅ (V^{[a]})^*` (`cubic:finite-restriction`). The type-A diagram involution exchanges `ω_i` with
`ω_{n-i}`. The split type-A highest-weight modules have models over `K`, where the unitary
matrices act. Theorem 43 keeps each normalized `q`-restricted simple module irreducible on
`SU_n(q)` over the algebraic closure, so its restriction over `K` is absolutely irreducible.
For the twisted orthogonal group of type `²D_m`, the diagram involution fixes the low-index
weights used here (`cubic:finite-restriction`). The proof of `GroupIso.W10Ax.cubic_witness_two_one` tensors
these square submodules with the third position, over the defining field of the repeated factor,
and descends to `F_p` (`cubic:independent-factors` and `cubic:field-descent`); the proof of
`GroupIso.W10Ax.cubic_witness` tensors them with an occurrence of the same factor at a new
exponent (`cubic:different-twists`, with `steinberg_squareLayer_simple`).

**Statement.** `steinberg_square_witness_eqTwist`: for a stable derived classical group
`D = F.derived` over its defining field `K` and the square `S = V_{s₁} ⊗_K V_{s₂}` of two twisted
natural or dual modules whose exponents are congruent modulo the twist period (`twistPeriod`:
`e = [K : F_p]`, or `f = e/2` for unitary groups, where `V^{[a+f]} ≅ (V^{[a]})^*`), every simple
subquotient `N/P` of `S` that does not occur in degree at most one
(`OccursDeg1`: it is not isomorphic to a simple subquotient of the trivial line or of a twisted
natural or dual module) is absolutely irreducible (`IsAbsIrredSubquot`), and lies in an actual
submodule `Q ≤ S` every simple subquotient of which occurs in degree at most one or is isomorphic
to `N/P`.

**Why derived form.** [GuralnickTiep2005, §3.2] and [SteinbergLectures] describe rational modules
of the algebraic group by their highest weights; Mathlib has neither algebraic groups nor weights.
Following `conventions.md` (kind 4, derived form), the axiom states the
consequence of these sources for concrete squares in `cubic:different-twists` and
`cubic:finite-restriction`.

*Derivation (trusted).* Normalize the exponents (`V^{[f]} ≅ V^*` for `SU`, where `e = 2f`; `V ≅ V^*`
for `Sp`, `Ω`). Since they are congruent modulo the twist period, `S` is a Frobenius twist of `V ⊗ V`, `V^* ⊗ V^*` or `V ⊗ V^*`, whose composition factors are ([GuralnickTiep2005,
§3.2]; [Lubeck01, Thm 5.1, Table 2] for `S²V`, `Λ²V` of `SL`, `SU`): trivial modules, Frobenius
twists of natural or dual modules (`V^{[1]} = L(2ω₁)` in characteristic two), and the restricted
quadratic types `L(2ω₁)`, `L(ω₂)` (or their duals) and `L(ω₁ + ω_{n-1})`. In odd characteristic
`V ⊗ V = S²V ⊕ Λ²V`, each summand having one quadratic type (for `Sp`, `Ω` also `V ⊗ V^* ≅ V ⊗ V`);
in characteristic two `V ⊗ V` has the single quadratic type `L(ω₂)`; `V ⊗ V^*` of `SL`, `SU` has
the single quadratic type `L(ω₁ + ω_{n-1})`. These are the required `Q`. Each such type is the
restriction of a `q`-restricted simple rational module defined over `K`, irreducible on the
finite group over the algebraic closure by Theorem 43, hence absolutely irreducible over `K`.

**Classification of finite simple groups.** Not used.

**Imports.** `GroupIso.Cited.Structural.SteinbergLectures` (`IsAbsIrredSubquot`, and through it
the classical groups and `twistDualHom`).

**Formalization status.** Axiom (derived form); the derivation is trusted. It replaces the
derived-form axiom `steinberg_cubic_witness_two_one` (wave 9), whose descent to `F_p` and whose
tensoring with the third position are now proved (`GroupIso.W10Ax`). The first wave-10 version,
`steinberg_square_witness`, covered all exponents; the case of exponents that differ modulo the
twist period is now proved from `steinberg_twistProduct_absIrred` (`S` is then absolutely
irreducible and `Q = S`), and the general statement is the theorem `GroupIso.W10Ax.square_witness`
(`ThreeTensor/Alg3/W10Ax/Square.lean`).
-/

namespace GroupIso.Cited

open GroupIso.Classical
open scoped TensorProduct

section Defs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

variable (p) in
/-- The trivial line (`none`, on `Fin 1 → K`) or the twisted natural or dual module `V^{[r]}`,
`(V^{[r]})^*` (`some (r, dual)`, on `Fin n → K`) of the derived classical group `F.derived`. -/
noncomputable def lineRep (F : ClForm K n) :
    (s : Option (ℕ × Bool)) → Representation K F.derived (Fin (s.elim 1 fun _ => n) → K)
  | none => 1
  | some u => (matRep (twistDualHom p n u.1 u.2)).comp F.derived.subtype

variable (p) in
/-- A simple subquotient `N/P` of a representation of `F.derived` **occurs in degree at most
one**: it is isomorphic to a simple subquotient of the trivial line or of a twisted natural or
dual module (the "trivial and Frobenius-natural types" of `cubic:different-twists`). -/
def OccursDeg1 (F : ClForm K n) {W : Type} [AddCommGroup W] [Module K W]
    (ρ : Representation K F.derived W) (N P : Submodule K W) : Prop :=
  ∃ (s : Option (ℕ × Bool)) (N' P' : Submodule K (Fin (s.elim 1 fun _ => n) → K)),
    IsSimpleSubquot (lineRep p F s) N' P' ∧ SubquotIso ρ N P (lineRep p F s) N' P'

end Defs

/-- **Square constituents and actual square submodules, equal twists** (derived form of
[GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41 and 43]; `cubic:highest-weight-setup`, `cubic:different-twists`, `cubic:finite-restriction`).

Let `D = F.derived` be a stable derived classical group (`SL_n(K)`, `Sp(J)`, `SU(σ, H)` or `Ω(Q)`,
`n ≥ 64`, Witt index `≥ 32`) over a finite field `K` of characteristic `p`, and
`S = V_{s₁} ⊗_K V_{s₂}` the tensor product of two twisted natural or dual modules
(`V_{(r, d)} = V^{[r]}` or `(V^{[r]})^*`) whose exponents are congruent modulo the twist period
(`e = [K : F_p]`, or `f = e/2` for unitary groups). If a simple subquotient `N/P` of `S` does not occur in
degree at most one (`OccursDeg1`), then

* `N/P` is absolutely irreducible: the enveloping algebra `Span_K D` induces every `K`-linear
  endomorphism of `N/P` (`IsAbsIrredSubquot`);
* there is a `D`-submodule `Q ≤ S` that has a simple subquotient isomorphic to `N/P` and every
  simple subquotient of which occurs in degree at most one or is isomorphic to `N/P`.

The derivation is recorded in the module docstring.

*Used in* `cubic:different-twists` and `cubic:independent-factors`, through `GroupIso.W10Ax.square_witness` (all
exponents): `GroupIso.W10Ax.cubic_witness_two_one`, hence `GroupIso.W9Cubic.two_one_detect`,
`GroupIso.W8Cubic.fp_detect_two_one` and `GroupIso.W4Cubic.target_simple_detect`; and
`GroupIso.W10Ax.cubic_witness` (one factor, two or three twist classes, `cubic:different-twists`), hence
`GroupIso.W8Cubic.comp_detect_K`. -/
axiom steinberg_square_witness_eqTwist {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ : ℕ × Bool)
    (h : s₁.1 ≡ s₂.1 [MOD twistPeriod p F]) :
    let ρS := (lineRep p F (some s₁)).tprod (lineRep p F (some s₂))
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)),
      IsSimpleSubquot ρS N P → ¬OccursDeg1 p F ρS N P →
      IsAbsIrredSubquot ρS N P ∧
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), (∀ g, ∀ x ∈ Q, ρS g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρS N' P' ∧ SubquotIso ρS N' P' ρS N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρS N' P' →
          OccursDeg1 p F ρS N' P' ∨ SubquotIso ρS N' P' ρS N P

end GroupIso.Cited
