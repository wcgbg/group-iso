import GroupIso.Deg2.W5Cl.OddMTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 7, key ClOdd: matrix tuple congruence over `F_p`, `p` odd, as a coset
(`GroupIso.W5Cl.matrix_tuple_coset_odd`, `sec:matrix-tuple-congruence`, `linear:represented-algebra-outputs`, used at `family:projected-equation-construction`).

The algorithm (`W7ClOdd.oddAlg`) runs the reduction of §4.2 over the presented prime field
`F_p[X]/(X)`: the augmented equivalence step in every characteristic (`W7ClOdd.frame_step_any`,
from `W6MTC.frameAlg_spec_of`; it uses `struct:algebra`, `GroupIso.Cited.ron90_quotient`, and the
proved `struct:corner-isomorphism`), the passage from the norm equation `x^* x = h` to the
congruence coset (`W6MTC.mtcAlg_spec_of`), and the transfer of the answer to `ZMod p`
(`W7ClOdd.specOver_of_ringEquiv`). The norm equation (`W7ClOdd.norm_coset_odd`) is solved by the
lifting through the radical of `linear:represented-algebra-outputs` (`W7ClOdd.oddNormAlg`: Newton steps
`x ↦ x - x h⁻¹ (x^* x - h)/2`, bases of the powers `J^i` from `GroupIso.Cited.ron90_radical`, and
unitary lifts of `1 + (b - b^*)/2`), which is proved, from the odd-characteristic semisimple step
`GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`; reduced in wave 8 to the fixed-factor step
`GroupIso.W8ClOdd.starq_fixed_odd`, see `Verification/W8ClOdd.lean`). -/

namespace GroupIso.Verification

-- The target and the norm equation rest only on the semisimple step.
#assert_proved_modulo GroupIso.W5Cl.matrix_tuple_coset_odd [GroupIso.W7ClOdd.ssq_odd]
#assert_proved_modulo GroupIso.W7ClOdd.norm_coset_odd [GroupIso.W7ClOdd.ssq_odd]

open GroupIso.W6MTC in
-- The reduction of §4.2 in every characteristic (`MTC/Alg/W6/Frame.lean`, `Glue.lean`).
#assert_proved frameAlg_spec_of normInstOf_validOver mtcAlg_spec_of

open GroupIso.W7ClOdd in
-- The odd-characteristic composite and the transfer to `ZMod p` (`Deg2/W5Cl/OddMTC.lean`,
-- `OddMTC/Transfer.lean`).
#assert_proved frame_step_any oddAlg_spec oddAlg_polyTime toFormP_polyTime
  specOver_of_ringEquiv mem_solSet_iff mem_autSet_iff primeEquiv_dec

open GroupIso.W7ClOdd in
-- The mathematics of the lifting (`linear:represented-algebra-outputs`; `OddMTC/Math.lean`).
#assert_proved newtonE_spec newtonE_iter_spec unitary_mem_of_layers near_of_mem_closure
  inv_mem_FAlg mul_near pow_near prod_near sub_skew star_skew

open GroupIso.W7ClOdd in
-- The lifting algorithm, its correctness and running time (`OddMTC/Alg.lean`, `Spans.lean`,
-- `NormSpec.lean`, `PolyTime.lean`).
#assert_proved decPair_newtonRun decPair_kerStart basisP_span prodsP_span radL_span layRun_inv
  newton_exact kerLift_spec exists_natCast_of_deg_one oddNormAlg_spec newtonRunT_polyTime
  layRun_polyTime oddNormAlg_polyTime

end GroupIso.Verification
