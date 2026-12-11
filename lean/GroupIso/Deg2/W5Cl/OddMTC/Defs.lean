import GroupIso.MTC.Alg.W6.Norm
import GroupIso.MTC.Leaves.W8ClOdd.Step

/-!
# The norm equation `x^* x = h` over an odd prime field

`linear:framework-reduction` (the reduction to the `*`-symmetric decomposition problem, which does not
depend on the characteristic) and `linear:represented-algebra-outputs` (the odd-characteristic semisimple step and the
lifting through the radical). The instance format is the one of characteristic two
(`W6MTC.NormInst`: the tuple `B` defining `F`, a basis of `F`, a self-adjoint unit `h ∈ F`, a
unary budget), over the presented prime field `F_p`, `p` odd.

* `ValidOdd`: validity over an odd prime field, with `p^n ≤ budget`.
* `ssq_odd` (`linear:represented-algebra-outputs`): the odd-characteristic semisimple step, solving
  `x̄^* x̄ = h + J` in `(F/J)^×` and computing generators of `U(F/J)`, in the output format of
  `lem:semisimple-quotient` (`SSQInst.SpecOver`). Proved (wave 8, `MTC/Leaves/W8ClOdd/`).
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.W6MTC

/-- **Validity of a norm equation instance over an odd prime field**: a valid presentation of a
field with `p` odd and degree one (the prime field `F_p`), the data of
`lem:semisimple-quotient` (`SSQInst.ValidOver`: a basis of `F`, and `h ∈ F^×` with `h^* = h`),
and `p^n ≤ budget`. -/
def ValidOdd (x : NormInst) : Prop :=
  x.field.Valid ∧ x.field.p ≠ 2 ∧ x.field.deg = 1 ∧
    x.toSSQ.ValidOver x.field.dec x.field.p x.field.deg ∧ x.field.p ^ x.n ≤ x.budget

/-- **The semisimple step in odd characteristic** (`linear:represented-algebra-outputs`,
with the reduction to the semisimple quotient at `linear:framework-reduction`). For an odd prime `p`, the
`*`-algebra `F ≤ M(n, p) × M(n, p)` of eq. (4.2) (given by `B` and a basis), `J = rad F`, a
self-adjoint `h ∈ F^×` and a unary budget `≥ p^n`, one can in time polynomial in the input length
and the budget (the paper's bound is `p^{O(n)} poly(insize, log p)`, `linear:represented-algebra-outputs`):

1. find `x̄₀ ∈ F^×` with `x̄₀^* x̄₀ ≡ h (mod J)`, or determine that there is none;
2. compute units `u_k ∈ F^×` with `u_k^* u_k ≡ 1 (mod J)` whose classes generate
   `U(F/J) = {ū ∈ (F/J)^× : ū^* ū = 1}`, in the sense that every `g ∈ F^×` with
   `g^* g ≡ 1 (mod J)` is congruent modulo `J` to an element of `⟨u_k⟩`

(`SSQInst.SpecOver`, the output format of `lem:semisimple-quotient`).

Proof (`W8ClOdd.oddSSQ`): compute `J` and the matrix factors `F/J ≅ ∏_j Mat(a_j, K_j)` by
`struct:algebra` (`GroupIso.Cited.ron90_quotient`, `lem:semisimple-quotient`, "use the same matrix
factors", `linear:represented-algebra-outputs`) and the involution in these coordinates (`toStarQ`); pad the instance with the
budget `budget² ≥ p^{2n} ≥ |K_j|^{a_j}` (`W8ClOdd.padQ`, by the factor bound
`a_j [K_j : F_p] ≤ 2n`, `W8ClOdd.factor_bound`, `linear:represented-algebra-outputs`); solve on the
orbits of the involution (`W7MTC.glueAlg`, `lem:semisimple-quotient`): the exchanged pairs as in
characteristic two (`W8ClOdd.starq_pair_g`, from `GroupIso.Cited.ron90_unitGenerators`, `lem:semisimple-quotient`, `linear:represented-algebra-outputs`) and the fixed factors by `W8ClOdd.starq_fixed_odd` (`linear:represented-algebra-outputs`: the
matrix `D` of the involution by the matrix-unit construction, then isometries from `D` to `D h_S`
and generators of the isometry group of `D` by enumeration of `K^a`, column by column, complete
by Witt's theorem `GroupIso.Cited.taylor92_witt_extension`); lift the answers to `F` (`lem:semisimple-quotient`). -/
theorem ssq_odd : ∃ alg : NormInst → SSQOut,
    ComputableInPolyTime alg NormInst.enc SSQInst.encOut ∧
      ∀ x : NormInst, ValidOdd x → x.toSSQ.SpecOver x.field.dec (alg x) := by
  obtain ⟨quot, hqP, hqS⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨fA, hfP, hfS⟩ := W8ClOdd.starq_fixed_odd
  obtain ⟨pA, hpP, hpS⟩ := W8ClOdd.starq_pair_g
  exact ⟨W8ClOdd.oddSSQ quot (W8ClOdd.oddCore fA pA),
    W8ClOdd.oddSSQ_polyTime hqP (W8ClOdd.oddCore_polyTime hfP hpP),
    fun x ⟨hF, hp2, hdeg, hv, hb⟩ => W8ClOdd.oddSSQ_spec hqS hfS hpS hF hp2 hdeg hv hb⟩

end GroupIso.W7ClOdd
