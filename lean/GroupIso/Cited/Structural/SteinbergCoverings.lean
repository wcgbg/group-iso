import GroupIso.Classical.Basic

/-!
# [SteinbergCoveringsII] Central extensions of the finite classical groups (derived form)

Robert Steinberg, *Generators, relations and coverings of algebraic groups, II*, J. Algebra 71(2)
(1981) 527–543. Cited at `family:trivial-h2` (proof of `family:trivial-h2`), and its argument is
reused at `tensor:gl-cohomology` (determinant characters). Perfectness is
also used in Appendix C.3: `family:odd-image` (proof of `family:odd-image`, the nonsplit chain, through
`GroupIso.Classical.OddFactorFacts.perfect`) and `family:odd-whole-hom` (proof of `family:odd-whole-hom`,
blocks in `End_K(Z)`, through `GroupIso.Classical.stablePerfect`).

**Status: cited (derived form).** Theorem 1.1 of the source: for `G` the group of rational points
of a simply connected simple algebraic group defined and split over `F_q`, the Schur multiplier of
`G` is trivial except for `A₁(4), A₂(2), A₃(2), C₃(2), F₄(2), G₂(4)` (multiplier `Z/2`; the
printed list reads `A₂(3)` for `A₃(2)`, a misprint, as §2.2(6) and §2.3(5) of the source show),
`A₁(9), B₃(3), G₂(3)` (`Z/3`), `A₂(4)` (`Z/4 × Z/4`) and `D₄(2)` (`Z/2 × Z/2`). On p. 528 the
source records the twisted (quasi-split) analogue: the multiplier is trivial except for
`²A₃(2), ²A₃(3), ²A₅(2), ²B₂(8), ²E₆(2)`.

Lean has no algebraic groups, so "the rational points of the simply connected group" cannot be
written; in particular the spin groups `Spin_n(q)` covering `Ω_n(q)` are not available. The axiom
states the consequence the manuscript draws at `family:trivial-h2` for the concrete natural derived
groups of `Basic.lean` (`ClForm.derived`: `SL`, `Sp`, `SU`, `Ω`): such a group is perfect and every
central extension of it by a finite group of exponent `p = char K` splits. For `SL_n(q)`,
`Sp_{2m}(q)` and `SU_n(q)` the natural group is the simply connected group itself (types `A`, `C`,
`²A`), so this is the source's statement restricted to `p`-groups. For `Ω_n(q)` the simply
connected group is `Spin_n(q)` (types `B`, `D`, `²D`), and the axiom absorbs the descent of `family:trivial-h2`: `ker(Spin_n(q) → Ω_n(q))` has order `gcd(2, q - 1)`, prime to `p`, so a
section on the cover kills it. That step needs the spin cover and therefore cannot be proved in Lean either.

Not in the axiom (the manuscript's own reasoning, `family:trivial-h2`, to be proved in Lean for
`family_trivial_h2` in `GroupIso/Classical/Comparison.lean`): translating 2-cocycles with trivial
coefficients into central extensions and back, the product of several factors, and the prime-to-`p`
overgroup via `group:restriction-average`.
-/

namespace GroupIso.Cited

open GroupIso.Classical

/-- **[SteinbergCoveringsII, Thm 1.1 and p. 528]**, derived form (`family:trivial-h2`; used in
`family:trivial-h2`, and at `tensor:gl-cohomology`; perfectness also at `family:odd-image` and `family:odd-whole-hom`).

Let `K` be a finite field of characteristic `p` and `D = Cl(n, K)` a natural derived classical group
(`SL_n(K)`, `Sp(J)`, `SU(σ, H)` or `Ω(Q)`, with valid form data) that is either in the stable range
(natural dimension `≥ 64`, Witt index `≥ 32`) or special linear with `n ≥ 8`. Then

1. `D` is perfect, and
2. every central extension `π : E ↠ D` whose kernel is finite of exponent dividing `p` splits: there
   is a homomorphism `s : D →* E` with `π ∘ s = id`.

*Why this is inside the source.* In the stated range the simply connected group of the same type is
`SL_n(q)` (type `A_{n-1}`, `n ≥ 8`), `Sp_{2m}(q)` (type `C_m`, `m ≥ 32`), `SU_n(q)` (type
`²A_{n-1}`, `n ≥ 64`) or `Spin_n(q)` (types `B_l`, `D_l`, `²D_l`, `l ≥ 32`). None is among the
exceptions of Thm 1.1 or of p. 528 (all have rank at most `6`), so its Schur multiplier is trivial;
being perfect (standard in these ranks, and the setting of Thm 1.1), it is its own universal central
extension, so each of its central extensions splits. For `Ω_n(q)` the section on `Spin_n(q)` kills
`ker(Spin_n(q) → Ω_n(q))`, of order `gcd(2, q - 1)`, because the kernel of `π` has exponent `p`
(`family:trivial-h2`; in characteristic `2`, `Spin_n(q) ≅ Ω_n(q)`). In the Lean model
`ClForm.derived` is `slG`, `spG J`, `suG σ H = U(σ, H) ∩ SL` or `omegaG Q = [O(Q), O(Q)]`, which is
`Ω(Q)` in the stable range (`family:classical-groups-over-finite-fields`). The special linear range `n ≥ 8` is what the
manuscript needs (`family:finite-gl` (iii) at `n ≥ 8`, `tensor:gl-cohomology` at `n ≥ 12`);
`tensor:gl-cohomology` notes that the source already gives `n ≥ 5`.

*Not stated as in the source:* the source speaks of the rational points of simply connected
algebraic groups and their Schur multipliers; Lean has no algebraic groups (in particular no
`Spin_n(q)`), so the axiom is about the natural matrix groups `ClForm.derived`. -/
axiom steinberg81_derived_perfect_centralExt_split {K : Type} [Field K] [Fintype K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {n : ℕ} (C : ClForm K n) (hC : C.Valid)
    (hr : C.Stable ∨ (C = ClForm.linear ∧ 8 ≤ n)) :
    ⁅(⊤ : Subgroup C.derived), (⊤ : Subgroup C.derived)⁆ = ⊤ ∧
    ∀ (E : Type) [Group E] (π : E →* C.derived), Function.Surjective π →
      π.ker ≤ Subgroup.center E → Finite π.ker → (∀ x ∈ π.ker, x ^ p = 1) →
      ∃ s : C.derived →* E, π.comp s = MonoidHom.id C.derived

end GroupIso.Cited
