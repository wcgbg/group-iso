import GroupIso.Deg2.W5Cl.OddMTC.NormSpec
import GroupIso.Deg2.W5Cl.OddMTC.PolyTime

/-!
# The norm equation over an odd prime field, with all its solutions

`linear:framework-reduction`, `linear:represented-algebra-outputs`. `norm_coset_odd`: for an instance over an odd prime field
(`ValidOdd`), a solution `x₀ ∈ F^×` of `x^* x = h` (or `none` when there is none) and generators
of `U(F)`, in polynomial time; the solution set is `U(F) x₀` (`linear:framework-reduction`). Proved from
the odd-characteristic semisimple step `ssq_odd` (proved, `MTC/Leaves/W8ClOdd/`) and
the radical of `struct:algebra` (`GroupIso.Cited.ron90_radical`), by the lifting through the
radical of `linear:represented-algebra-outputs` (`oddNormAlg`, `oddNormAlg_spec`, `oddNormAlg_polyTime`).
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Leaves GroupIso.W6MTC

/-- **The norm equation over an odd prime field** (`linear:framework-reduction`, `linear:represented-algebra-outputs`): for an
instance over `F_p`, `p` odd, with a unary budget `≥ p^n` (`ValidOdd`), one can compute in
polynomial time a solution `x₀ ∈ F^×` of `x^* x = h`, or determine that there is none, together
with generators of `U(F) = {u ∈ F^× : u^* u = 1}` (`NormInst.Spec`). From `ssq_odd` and
`GroupIso.Cited.ron90_radical`. -/
theorem norm_coset_odd : ∃ alg : NormInst → Option FPair × List FPair,
    ComputableInPolyTime alg NormInst.enc SSQInst.encOut ∧
      ∀ x : NormInst, ValidOdd x → x.Spec (alg x) := by
  obtain ⟨ssqA, hsPT, hsS⟩ := ssq_odd
  obtain ⟨radA, hrPT, hrS⟩ := GroupIso.Cited.ron90_radical
  exact ⟨oddNormAlg ssqA radA, oddNormAlg_polyTime hsPT hrPT, fun x hx =>
    oddNormAlg_spec hx (hsS x hx) (hrS _ (toAlgInst_valid hx.1 hx.2.2.2.1))⟩

end GroupIso.W7ClOdd
