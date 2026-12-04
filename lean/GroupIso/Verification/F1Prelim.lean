import GroupIso.Prelim.PrelimRest
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `Prelim`: the missing clauses of the preliminaries
(`struct:additive-kernel`, `struct:algebra`, `transport:translation-kernel` with proof of `app:preliminary-translation-kernel`), stated in
`GroupIso/Prelim/PrelimRest.lean` and proved in `GroupIso/F1Prelim/`.

* `struct_additive_kernel_full` (`struct:additive-kernel`): time polynomial in
  `|X|, |S|, m, log p` (binary `p` and entries) and straight-line programs in `S`. Uses the cited
  normal closure `sims71_normalClosure`, as `struct_additive_kernel` does.
* `struct_algebra_span_closure` (`struct:algebra`, last sentence, `struct:algebra`): no cited
  axiom.
* `transport_translation_kernel_alg` (`transport:translation-kernel`): uses
  the cited `sims71_membership` and `sims71_normalClosure` (through `struct:additive-kernel`).

None of them is used by `GroupIso.headline`.
-/

namespace GroupIso.Verification

-- The paper statements.
#assert_proved GroupIso.GroupIsoSec.struct_additive_kernel_full
  GroupIso.GroupIsoSec.struct_algebra_span_closure
  GroupIso.GroupIsoSec.transport_translation_kernel_alg

-- `struct:additive-kernel`: the prime is at most the degree; the algorithm, its correctness and
-- its running time in the binary encoding.
#assert_proved GroupIso.F1Prelim.prime_le_degree GroupIso.F1Prelim.clampInst_eq
  GroupIso.F1Prelim.permSLP_genSLP GroupIso.F1Prelim.zero_spec GroupIso.F1Prelim.addKerSLP_spec
  GroupIso.F1Prelim.addKerFull_spec GroupIso.F1Prelim.clamp_polyTime
  GroupIso.F1Prelim.genSLP_polyTime GroupIso.F1Prelim.addKerFull_polyTime

-- Matrix-span closure: linear independence and validity as an input of `struct:algebra`.
#assert_proved GroupIso.F1Prelim.envBasis_linearIndependent GroupIso.F1Prelim.envBasis_span
  GroupIso.F1Prelim.envBasis_algInst_valid

-- The translation-kernel algorithm.
#assert_proved GroupIso.F1Prelim.cOf_spec GroupIso.F1Prelim.liftJ_spec
  GroupIso.F1Prelim.kerInst_valid GroupIso.F1Prelim.span_kerEta GroupIso.F1Prelim.corr_spec
  GroupIso.F1Prelim.E_inv GroupIso.F1Prelim.mem_QT_iff GroupIso.F1Prelim.tkAlg_spec
  GroupIso.F1Prelim.permEval_polyTime GroupIso.F1Prelim.tkAlg_polyTime

end GroupIso.Verification
