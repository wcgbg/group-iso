import GroupIso.MTC.RepAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 2, key `RepAlg`: the represented-algebra outputs (`linear:represented-algebra-outputs`, the paragraph after the proof of `thm:matrix-tuple-now`).

* `MTC.represented_algebra_outputs`: for a unital represented `F_p`-algebra `𝒜 ≤ M(m, p)` given
  by a basis with the values of an explicitly given `F_p`-linear involution, and a self-adjoint
  `h ∈ 𝒜^×`, one polynomial-time algorithm (unary budget `≥ p^m`) computes generators of `U(𝒜)`
  and either reports that `x^* x = h` has no solution or returns `x₀` with solution set
  `U(𝒜) x₀`, in every characteristic (`MTC/RepAlg.lean`, `MTC/RepAlgDefs.lean`).
* It is proved through `a ↦ (a, (a^*)ᵗ)` (`F2RepAlg.gvalid_toNorm`, `F2RepAlg.specAt_of_gspecN`)
  from the norm equation in an arbitrary `*`-stable subalgebra `F ≤ M(n) × M(n)`:
  `F2RepAlg.norm_coset_twoG` (characteristic `2`, the algorithm of `W6MTC.norm_coset`) and
  `F2RepAlg.norm_coset_oddG` (odd `p`, the algorithm of `W7ClOdd.norm_coset_odd`). Their
  correctness proofs restate those of the algebra of eq. (4.2) for an arbitrary `*`-stable `F`
  (`F2RepAlg/`).
* Cited axioms used: `Cited.ron90_quotient`, `Cited.ron90_radical`, `Cited.ron90_unitGenerators`,
  `Cited.sims71_membership`, `Cited.sims71_transporter`, `Cited.taylor92_witt_extension`, all
  already among the axioms of `GroupIso.headline`. No new axiom.
-/

namespace GroupIso.Verification

-- The represented-algebra outputs, and its instance-level reduction.
#assert_proved GroupIso.MTC.represented_algebra_outputs GroupIso.MTC.toNorm_polyTime
  GroupIso.MTC.repOut_polyTime

open GroupIso.F2RepAlg in
-- The embedding `a ↦ (a, (a^*)ᵗ)` and the transfer of the answers (`F2RepAlg/Transfer.lean`).
#assert_proved gvalid_toNorm specAt_of_gspecN exists_unit_of_mem mem_unitary_iff
  starStable_FA estar_iotaA

open GroupIso.F2RepAlg in
-- The norm equation in an arbitrary `*`-stable subalgebra: characteristic two and odd.
#assert_proved norm_coset_twoG norm_coset_oddG normAlg_specG layerAlg_specG flagAlg_specG
  ssqStep_spec_gG oddNormAlg_specG oddSSQ_specG factor_boundG quotOK_of_quotSpecG

open GroupIso.F2RepAlg in
-- The radical filtration of an arbitrary `*`-stable subalgebra (`F2RepAlg/Rad.lean`) and the
-- mathematics of the lifting (`F2RepAlg/OddMath.lean`, `F2RepAlg/Two/FlagMathG.lean`).
#assert_proved radS_pow_eq_bot mem_radS_iff estar_mem_radS_pow radS_unit inv_mem_S
  newtonE_specG unitary_mem_of_layersG near_of_mem_closureG phi_rad_eq_zeroG ker_le_of_coverG
  finrank_sup_span_leG

end GroupIso.Verification
