import GroupIso.Classical.F4Inj.Socle
import GroupIso.Classical.F4Inj.Lifting
import GroupIso.Classical.F4Inj.BinaryTypes
import GroupIso.Classical.F4Inj.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 4, key `Inj` (injective modules). Helpers are in
`Classical/F4Inj/`.

* `Socle.lean` (`family:cogenerators`): the socle of `D(eA)` is the annihilator of `e rad A`, which
  is the dual of the row module `eA / e rad A`, compatibly with the actions; for `e` primitive it
  is the simple essential socle and `eA / e rad A` is simple (`dualIdeal_socle_full`).
* `Lifting.lean` (`family:cogenerators`): the paper's construction of the primitive decomposition,
  lifting the diagonal matrix units of `A / rad A ≅ ∏ Mat(d_i, D_i)` successively in the corners
  `(1 - Σ_{j<i} e_j) A (1 - Σ_{j<i} e_j)` by iterating `x ↦ 3x² - 2x³`, the last idempotent
  complementary (`idem_lift_successive`, `primitive_decomposition_lifting`).
* `IntTypes.lean`, `BinaryTypes.lean` (`family:binary-adjoint`, with the comparison argument of
  `family:cogenerators`): every finite indecomposable injective module over `F_2 I + ⊕_i R_i` is one of the
  quotient models `M_i/K_i I`, `(⊕_i M_i)/P_*` (`family_binary_adjoint_types`).
* `NoChain.lean` (`family:chain-injectives`): with no nonsimple chain, `F_p` is the
  trivial-type injective when there is a trivial constituent, and there is no trivial type
  otherwise (`family_chain_injectives_noChain`).
* `Assembly.lean` (`family:binary-images`): the assembly operations of the joint enveloping algebra
  of `family:binary-images` (`family_binary_images_assembly`).

The binary-adjoint classification uses the cited inputs of `family_binary_adjoint`; the other
declarations use no cited axiom.
-/

namespace GroupIso.Verification

-- `F4Inj/Socle`: the socle of `D(eA)` as the annihilator of `e rad A`.
#assert_proved GroupIso.Classical.rightIdealRad GroupIso.Classical.mem_rightIdealRad
  GroupIso.Classical.mem_rightIdealRad_iff GroupIso.Classical.dualIdealAnn
  GroupIso.Classical.mem_dualIdealAnn GroupIso.Classical.dualIdealAnn_eq_dualAnnihilator
  GroupIso.Classical.jacobson_smul_dualIdealAnn GroupIso.Classical.le_dualIdealAnn
  GroupIso.Classical.simple_le_dualIdealAnn GroupIso.Classical.isSemisimpleModule_dualIdealAnn
  GroupIso.Classical.dualIdealAnn_eq_sSup_simples GroupIso.Classical.dualIdealAnn_quotEquiv
  GroupIso.Classical.dualIdealAnn_quotEquiv_apply GroupIso.Classical.rowMulRight
  GroupIso.Classical.dualIdealAnn_quotEquiv_smul GroupIso.Classical.dualIdeal_socle_eq_ann
  GroupIso.Classical.rowModule_simple GroupIso.Classical.dualIdeal_socle_full

-- `F4Inj/Lifting`: successive lifting of the diagonal matrix units.
#assert_proved GroupIso.Classical.corner_idemLiftStep GroupIso.Classical.corner_iterate
  GroupIso.Classical.OrthBelow.partSum_mul GroupIso.Classical.OrthBelow.partSum_idem
  GroupIso.Classical.OrthBelow.mono GroupIso.Classical.lift_step GroupIso.Classical.lift_upto
  GroupIso.Classical.idem_lift_successive GroupIso.Classical.isPrimitiveIdem_of_lift
  GroupIso.Classical.diagUnit_mul_self GroupIso.Classical.diagUnit_mul_ne
  GroupIso.Classical.diagUnit_complete GroupIso.Classical.diagUnit_primitive
  GroupIso.Classical.jacobson_nil GroupIso.Classical.primitive_decomposition_lifting

-- `F4Inj/IntTypes`: the comparison argument and composition factors of powers.
#assert_proved GroupIso.F4Inj.exists_extend_hom GroupIso.F4Inj.exists_section_hom
  GroupIso.F4Inj.exists_simple_sub GroupIso.F4Inj.QIso.exists_map_bot
  GroupIso.F4Inj.types_of_socles GroupIso.F4Inj.simple_map_of_ker GroupIso.F4Inj.good_of_qIso'
  GroupIso.F4Inj.intGood_refl GroupIso.F4Inj.intGood_pi GroupIso.F4Inj.opOf_add
  GroupIso.F4Inj.opOf_zero GroupIso.F4Inj.opOf_mapDomain GroupIso.F4Inj.simple_subquot_pow

-- `F4Inj/BinaryTypes`: `family:binary-adjoint`, the indecomposable injectives.
#assert_proved GroupIso.Classical.isInv_atIdx' GroupIso.Classical.atIdx_mono
  GroupIso.Classical.atIdx_le_jN' GroupIso.Classical.relOn_jointMRep
  GroupIso.Classical.isAInjective_jointMRep GroupIso.Classical.qIso_mid
  GroupIso.Classical.intGood_jN GroupIso.Classical.trivial_simple_eq GroupIso.Classical.qIso_triv
  GroupIso.Classical.binary_adjoint_simple_types GroupIso.Classical.family_binary_adjoint_types
  GroupIso.Classical.family_binary_adjoint_types_inj

-- `F4Inj/NoChain`: `family:chain-injectives`, the no-chain clause.
#assert_proved GroupIso.F4Inj.opOf_mapDomain_right GroupIso.F4Inj.opOf_sub
  GroupIso.F4Inj.opOf_single GroupIso.F4Inj.opOf_fixed GroupIso.F4Inj.exists_opOf_of_mem_envFp
  GroupIso.F4Inj.isInv_fixAdd GroupIso.F4Inj.exists_fixed_of_trivial
  GroupIso.F4Inj.trivial_injective_of_semisimple GroupIso.F4Inj.no_fixed_of_no_trivial
  GroupIso.F4Inj.family_chain_injectives_noChain

-- `F4Inj/Assembly`: `family:binary-images`, the assembly of the joint enveloping algebra.
#assert_proved GroupIso.F4Inj.opOf_prod_apply GroupIso.F4Inj.opOf_mem_envFp
  GroupIso.F4Inj.envFp_identify GroupIso.F4Inj.rel_trivial_of_fixed GroupIso.F4Inj.envFp_separate
  GroupIso.F4Inj.family_binary_images_assembly

end GroupIso.Verification
