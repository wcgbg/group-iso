import GroupIso.GroupIsoSec.ModuleTransport

/-!
# The transport theorems of §9

`group:problem-and-main-results` (`group:h1-transport`, `group:module-transport`, `group:h2-transport`),
`group:cost` (`group:h1-extension`), `group:cost` (`group:h2-extension`) and `group:module`
(`group:small-subset`).

The bounds `p^{O(d)} · poly(InSize)` and `2^{O(k)} · poly(InSize)` are polynomial in the encoded
length, because valid instances carry a unary budget of at least `p^d`, respectively `2^k`.

## The proofs

The proofs of `group:h1-transport` and `group:h2-transport` (`group:h1-transport`) restrict to a
Sylow `p`-subgroup `S` (injective by `group:restriction-average`,
`GroupIso.group_restriction_average_one` and `_two`), cut `Γ` to the stabilizer of `S`, filter the
coefficients by `S`-fixed points, and solve each grade with `thm:deg3`; in degree two, along the
flag `0 ≤ im(inf) ≤ ker κ ≤ H^2(R, D)` with one recursion on `R/C`. The proof of
`group:module-transport` recurses on the socle, matches sums of simple
modules with `group:small-subset`, and lifts the triples with `group:h1-transport`. The
mathematical cores that are formalized are listed in `GroupIsoSec/Cohomology.lean` (restriction,
the fixed-point filtration, grades of subquotients, degree one), `GroupIsoSec/CentralFlag.lean`
(degree two: `κ`, `λ` and `ker λ = im(inf)`) and `GroupIsoSec/ModuleCompat.lean` (lifting the
triples). The algorithms are implemented in `GroupIsoSec/SmallSubset/`,
`GroupIsoSec/CohomTransport/` and `GroupIsoSec/ModuleTransport/`.

## Internal steps

The revised proofs have no numbered internal steps. Two clauses of the statements describe the
execution of the algorithm rather than its output; their mathematical cores are formalized:

* the bounds on the terminal cubic transporter calls in `group:h1-transport` (total argument
  dimension at most `C(d + log_p n)`) and in `group:h2-transport` (polynomially many calls, each
  of argument dimension `O(d + log_p n)`): the degree-3 instances passed to `thm:deg3` have total
  argument dimension at most `d + log_p n` in degree one and `d + 2 log_p n` in degree two
  (`h1_call_dims`, `h1_call_dims_reductions`, `h2_call_dims`, `GroupIsoSec/CallDims.lean`); the
  number of calls is not stated;
* the clause of `group:h1-transport` that the algorithm may use any fixed
  characteristic subgroup series of the stated kind, with the same bound when starting at a
  quotient in the series: the flag it induces in degree one (`group:degree-one`) is invariant,
  descends from `H^1(S, D)` to `0`, and has at most `1 + log_p |S|` distinct terms
  (`GroupIsoSec/SeriesFlag.lean`). Starting at such a quotient is another instance of the same
  problem.
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- The quadratic tensor presentation `Hom(V, U) = U ⊗ V^*` of `group:h1-extension`. -/
def homShape : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]

/-- **`group:h1-extension`**. For explicitly given `F_p Q`-modules `U, V` with
`dim U + dim V ≤ a`, complete affine transport in `H^1(Q, Hom(V, U))` takes time
`p^{O(a)} · poly(InSize)`. The coefficients are presented as `U ⊗ V^*`. -/
theorem group_h1_extension : ∃ alg : CohomTransInst → TransOut,
    ComputableInPolyTime alg CohomTransInst.enc QTMTInst.encOut ∧
      ∀ I : CohomTransInst, I.Valid → I.j = 1 → I.shape = homShape → I.dims.length = 2 →
        I.Spec (alg I) := by
  obtain ⟨alg, h, hspec⟩ := group_h1_transport
  exact ⟨alg, h, fun I hI hj _ _ => hspec I hI hj⟩

/-- **`group:h2-extension`**. For an `F_p Q`-module `A` of dimension at most `a`,
complete affine transport in `H^2(Q, A)` takes time `p^{O(a)} · poly(InSize)`. -/
theorem group_h2_extension : ∃ alg : CohomTransInst → TransOut,
    ComputableInPolyTime alg CohomTransInst.enc QTMTInst.encOut ∧
      ∀ I : CohomTransInst, I.Valid → I.j = 2 → I.Spec (alg I) :=
  group_h2_transport

end GroupIso.GroupIsoSec
