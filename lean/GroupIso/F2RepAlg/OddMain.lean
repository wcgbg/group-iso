import GroupIso.F2RepAlg.OddLift
import GroupIso.F2RepAlg.OddSSQ
import GroupIso.Deg2.W5Cl.OddMTC.Norm

/-!
# The norm equation in a `*`-stable subalgebra over an odd prime field

`linear:represented-algebra-outputs` ("The represented-algebra outputs", odd `p`): for an instance whose listed
basis spans an arbitrary unital subalgebra `F ≤ M(n, p) × M(n, p)` stable under the
exchange-transpose involution, `p` odd, with a unary budget `≥ p^n`, the algorithm
`W7ClOdd.oddNormAlg` (with the odd semisimple step `W8ClOdd.oddSSQ`) computes a solution
`x₀ ∈ F^×` of `x^* x = h` (or reports that there is none) and generators of `U(F)`
(`norm_coset_oddG`). The algorithm and its running time are those of `W7ClOdd.norm_coset_odd`;
the correctness is `oddSSQ_specG` and `oddNormAlg_specG`.
-/

namespace GroupIso.F2RepAlg

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W7ClOdd

/-- **The norm equation in a `*`-stable subalgebra over an odd prime field** (`linear:represented-algebra-outputs`, odd `p`): one algorithm, polynomial in the input length and the budget `≥ p^n`, that
for every instance and every `*`-stable unital subalgebra `F ≤ M(n, p) × M(n, p)` spanned by the
listed basis (`GValidOdd x F`) returns a solution `x₀ ∈ F^×` of `x^* x = h`, or `none` when there
is none, and generators of `U(F)` (`GSpecN x F`). From `W8ClOdd.starq_fixed_odd`,
`W8ClOdd.starq_pair_g`, `GroupIso.Cited.ron90_quotient` and `GroupIso.Cited.ron90_radical`, as in
the proofs of `W7ClOdd.ssq_odd` and `W7ClOdd.norm_coset_odd`. -/
theorem norm_coset_oddG : ∃ alg : NormInst → Option FPair × List FPair,
    ComputableInPolyTime alg NormInst.enc SSQInst.encOut ∧
      ∀ (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K)), GValidOdd x F →
        GSpecN x F (alg x) := by
  obtain ⟨quot, hqP, hqS⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨fA, hfP, hfS⟩ := W8ClOdd.starq_fixed_odd
  obtain ⟨pA, hpP, hpS⟩ := W8ClOdd.starq_pair_g
  obtain ⟨radA, hrPT, hrS⟩ := GroupIso.Cited.ron90_radical
  refine ⟨oddNormAlg (W8ClOdd.oddSSQ quot (W8ClOdd.oddCore fA pA)) radA,
    oddNormAlg_polyTime (W8ClOdd.oddSSQ_polyTime hqP (W8ClOdd.oddCore_polyTime hfP hpP)) hrPT,
    fun x F hx => ?_⟩
  obtain ⟨hF, hp2, hdeg, hv, hb⟩ := hx
  exact oddNormAlg_specG ⟨hF, hp2, hdeg, hv, hb⟩
    (oddSSQ_specG hqS hfS hpS hF hp2 hdeg hv hb) (hrS _ (toAlgInst_validG hF hv))

end GroupIso.F2RepAlg
