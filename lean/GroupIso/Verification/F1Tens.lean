import GroupIso.ThreeTensor.F1Tens.FieldQuot
import GroupIso.ThreeTensor.F1Tens.FieldCompat
import GroupIso.ThreeTensor.F1Tens.CanonMain
import GroupIso.ThreeTensor.F1Tens.HeadDetMain
import GroupIso.ThreeTensor.F1Tens.CubicH0
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `Tens` (Section 8 tensor lemmas and the cubic lemmas of
the degree-3 transporter):

* `tensor:compatible-field-quotients`: the full statement
  `ThreeTensor.tensor_compatible_field_quotients_full` adds `𝕂 ⊇ 𝔽`, the degree formula
  `[𝕂 : 𝔽] = lcm_v [𝕂_{v} : 𝔽]` with `[𝕂_{v} : 𝔽] ≤ a` and `lcm(1, …, a) ≤ exp((log 4 + 4) a)`,
  uniqueness up to a common
  `𝔽`-Frobenius automorphism, and transport by one field isomorphism
  (`ThreeTensor/F1Tens/FieldCompat.lean`).
* `tensor:g7-canonical-boundary`: the computation over every finite field
  `F_q` in `q^{O(1)} poly(dim V, dim W, dim 𝓑, log q)` time (unary budget `≥ q`),
  `ThreeTensor.tensor_g7_canonical_boundary_alg`, by one call of `Cited.iqs18_maxDeficiency` on
  the amplified space (`tensor:g7-canonical-boundary`), and the combined statement
  `ThreeTensor.tensor_g7_canonical_boundary_full` (`ThreeTensor/F1Tens/Canon*.lean`). The cited
  axiom is already among the axioms of `GroupIso.headline` (through `W12T.canon`).
* `cubic:head-detection`: the computation of the Hom bases and of `ker F`
  by linear algebra in polynomial time, `ThreeTensor.cubic_head_detection_alg`, and the combined
  statement `ThreeTensor.cubic_head_detection_full` for explicit `F_p D`-modules given by the
  matrices of generators (`ThreeTensor/F1Tens/HeadDet*.lean`). No cited axiom.
* `cubic:detection`: the clause `C_j^D = 0` for the computed targets,
  `ThreeTensor.F1Tens.tgt_h0` (from `W12Cubic.fp_cubic_h0`), and the statement with this clause
  added, `ThreeTensor.cubic_detection_full` (`ThreeTensor/F1Tens/CubicH0.lean`).
-/

namespace GroupIso.Verification

-- The degree bound for an individual field quotient.
#assert_proved GroupIso.ThreeTensor.F1Tens.finrank_le_of_fieldQuot

-- `tensor:compatible-field-quotients`, full statement and its uniqueness core.
#assert_proved GroupIso.ThreeTensor.tensor_compatible_field_quotients_full
  GroupIso.ThreeTensor.F1Tens.compatSys_unique
  GroupIso.ThreeTensor.F1Tens.unique_compatible_family GroupIso.ThreeTensor.F1Tens.lcm_Icc_le_exp

-- `tensor:g7-canonical-boundary`, the computation over `F_q` and the full statement.
#assert_proved GroupIso.ThreeTensor.tensor_g7_canonical_boundary_alg
  GroupIso.ThreeTensor.tensor_g7_canonical_boundary_full
  GroupIso.ThreeTensor.F1Tens.canonAlg_spec GroupIso.ThreeTensor.F1Tens.canonAlg_polyTime
  GroupIso.ThreeTensor.F1Tens.isSmallestMin_Uof_of_max

-- `cubic:head-detection`, the computation and the full statement.
#assert_proved GroupIso.ThreeTensor.cubic_head_detection_alg
  GroupIso.ThreeTensor.cubic_head_detection_full
  GroupIso.ThreeTensor.F1Tens.headDet_spec GroupIso.ThreeTensor.F1Tens.headDet_polyTime

-- `cubic:detection`, the clause `C_j^D = 0`.
#assert_proved GroupIso.ThreeTensor.cubic_detection_full GroupIso.ThreeTensor.F1Tens.tgt_h0

end GroupIso.Verification
