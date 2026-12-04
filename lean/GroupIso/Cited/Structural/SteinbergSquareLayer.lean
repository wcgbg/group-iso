import GroupIso.Cited.Structural.SteinbergSquare

/-!
# Steinberg's tensor-product theorem: a square type times an occurrence at another twist

**Citation.** [SteinbergLectures] R. Steinberg, *Lectures on Chevalley Groups*, Yale University,
1967, **Theorem 41** (tensor-product theorem) and **Theorem 43** (restriction of `q`-restricted
simple modules to the finite groups, including the twisted groups); the statements are recalled
in `GroupIso/Cited/Structural/SteinbergLectures.lean`.

**Use in the paper.** In `cubic:different-twists`, Steinberg's tensor-product theorem gives
simplicity when a restricted quadratic constituent is tensored with a third occurrence at a
different exponent. It also gives simplicity directly for three distinct exponents. In
`cubic:finite-restriction`, each remaining cubic simple has a `q`-restricted total weight, so
Theorem 43 preserves simplicity on the finite group.

**Statement.** `steinberg_squareLayer_simple`: for a stable derived classical group
`D = F.derived` over its defining field `K`, let `S = V_{s₁} ⊗_K V_{s₂}` be a product of two twisted
natural or dual modules and `V_{s₃}` a third one whose twist exponent differs from those of `s₁`
and `s₂` modulo the twist period. If `N/P` is an absolutely irreducible simple subquotient of `S`
that does not occur in degree at most one (`OccursDeg1`: it is not a trivial or Frobenius-natural
type), then `(N ⊗ V_{s₃})/(P ⊗ V_{s₃}) ≅ (N/P) ⊗ V_{s₃}` is a simple subquotient of
`S ⊗_K V_{s₃}`.

**Why derived form.** Theorems 41 and 43 are statements about rational modules of the simply
connected algebraic group and their highest weights; Mathlib has neither algebraic groups nor
weights. Following `conventions.md` (kind 4, derived form), the axiom states the
consequence for the concrete modules in `cubic:different-twists` and `cubic:finite-restriction`.

*Derivation (trusted).* Let `k̄ ⊇ K` be an algebraic closure and `e = [K : F_p]`; normalize the
exponents to `0 ≤ a < e` (for unitary groups to `0 ≤ a < f = e/2`, using
`V^{[a+f]} ≅ (V^{[a]})^*`, `cubic:finite-restriction`; for `Sp`, `Ω` also `V ≅ V^*`). Since `N/P` is absolutely
irreducible, `(N/P) ⊗ k̄` is a simple module of the finite group; it is a composition factor of
`V^{[a]} ⊗ V^{[b]}` (each factor possibly dualized) over `k̄`, hence the restriction of a simple
rational module `L(μ)`. If `a ≠ b`, `S ⊗ k̄ = L(p^a ω + p^b ω')` is itself simple (Theorem 41,
`ω, ω' ∈ {ω₁, ω_{n-1}}`), so `N/P = S` and `μ = p^a ω + p^b ω'`. If `a = b`, the constituents of
the square are trivial modules, Frobenius-natural types (`V^{[a+1]} = L(2p^a ω₁)` in
characteristic two) and the restricted quadratic types `L(λ)^{[a]}`, `λ ∈ {2ω₁, ω₂, ω_{n-2},
2ω_{n-1}, ω₁ + ω_{n-1}}` `p`-restricted ([GuralnickTiep2005, §3.2], as in
`steinberg_square_witness_eqTwist`); since `N/P` is not of degree at most one, `μ = p^a λ`. In both cases
`μ` has `p`-restricted digits at the occupied exponents only, and the exponent `c` of `s₃` is a
new one. By Theorem 41, `L(μ) ⊗ L(ω'')^{[c]} = L(μ + p^c ω'')` is simple. Its highest weight
is `q`-restricted, with `q = p^f` for `SU_n(q)` and `q = p^e` for the other families.
In the unitary case the normalization above accounts for duality, so Theorem 43 applies even
when the diagram involution moves the weight. In type `²D_m` the involution fixes the low-index
weights used here (`cubic:finite-restriction`). Theorem 43 thus gives simplicity on the finite group over
`k̄`. It follows that `(N/P) ⊗ V_{s₃}` is simple over `K`. Exactness of tensoring over `K`
identifies it with `(N ⊗ V_{s₃})/(P ⊗ V_{s₃})`.

**Classification of finite simple groups.** Not used.

**Imports.** `GroupIso.Cited.Structural.SteinbergSquare` (`lineRep`, `OccursDeg1`, and through it
`IsAbsIrredSubquot` and `twistPeriod`).

**Formalization status.** Axiom (derived form); the derivation is trusted.
-/

namespace GroupIso.Cited

open GroupIso.Classical
open scoped TensorProduct

/-- **A square type outside degree one times an occurrence at a new twist is simple** (derived
form of [SteinbergLectures, Thms 41 and 43]; `cubic:different-twists`, `cubic:finite-restriction`).

Let `D = F.derived` be a stable derived classical group (`SL_n(K)`, `Sp(J)`, `SU(σ, H)` or `Ω(Q)`,
`n ≥ 64`, Witt index `≥ 32`) over a finite field `K` of characteristic `p`,
`S = V_{s₁} ⊗_K V_{s₂}` the tensor product of two twisted natural or dual modules
(`V_{(r, d)} = V^{[r]}` or `(V^{[r]})^*`), and `V_{s₃}` a third one whose exponent differs from
the exponents of `s₁` and `s₂` modulo the twist period (`e = [K : F_p]`, or `f = e/2` for unitary
groups). If `N/P` is a simple subquotient of `S` that is absolutely irreducible and does not occur
in degree at most one (`OccursDeg1`), then `(N ⊗ V_{s₃})/(P ⊗ V_{s₃})` is a simple subquotient of
`S ⊗_K V_{s₃}`.

The derivation is recorded in the module docstring.

*Used at* `cubic:different-twists` (with `cubic:finite-restriction`): `GroupIso.W10Ax.cubic_witness`, hence
`GroupIso.W8Cubic.comp_detect_K` and `GroupIso.W4Cubic.target_simple_detect`. -/
axiom steinberg_squareLayer_simple {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ s₃ : ℕ × Bool)
    (h₁ : ¬s₃.1 ≡ s₁.1 [MOD twistPeriod p F]) (h₂ : ¬s₃.1 ≡ s₂.1 [MOD twistPeriod p F]) :
    let ρS := (lineRep p F (some s₁)).tprod (lineRep p F (some s₂))
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)),
      IsSimpleSubquot ρS N P → IsAbsIrredSubquot ρS N P → ¬OccursDeg1 p F ρS N P →
      IsSimpleSubquot (W := ((Fin n → K) ⊗[K] (Fin n → K)) ⊗[K] (Fin n → K))
        (ρS.tprod (lineRep p F (some s₃)))
        (LinearMap.range (LinearMap.rTensor (Fin n → K) N.subtype))
        (LinearMap.range (LinearMap.rTensor (Fin n → K) P.subtype))

end GroupIso.Cited
