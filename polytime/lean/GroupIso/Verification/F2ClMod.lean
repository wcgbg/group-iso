import GroupIso.Classical.OddChainInj
import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.F2ClMod.BinaryPoly
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 2, key `ClMod`: the separation clauses of `family:odd-image`
(`family:odd-image`, "the remaining nontrivial simple module types give separate semisimple algebra
factors"; proof of `family:odd-image`) and `family:binary-adjoint` ("composition-disjoint
nontrivial simple types give separate semisimple factors"), with the full statements, and the
injective cogenerator of polynomial dimension in `d` of `family:binary-images`. Helpers are in `Classical/F2ClMod/`.
-/

namespace GroupIso.Verification

-- `F2ClMod/Split`: the two-sided Chinese remainder theorem over `F_p` for `ℤ`-representations
-- (`family:joint-enveloping-splitting` on an invariant subspace), and semisimple algebras.
#assert_proved GroupIso.F2ClMod.envAlg_restrict_lift GroupIso.F2ClMod.simple_map
  GroupIso.F2ClMod.iso_map GroupIso.F2ClMod.exists_sep_field GroupIso.F2ClMod.QIso.symm
  GroupIso.F2ClMod.QIso.trans GroupIso.F2ClMod.qIso_of_map GroupIso.F2ClMod.QIso.trivial
  GroupIso.F2ClMod.exists_sep GroupIso.F2ClMod.envFp_mul_mem' GroupIso.F2ClMod.mem_envRing_iff
  GroupIso.F2ClMod.envRing_mem_inv GroupIso.F2ClMod.isSemisimpleRing_envRing

-- `F2ClMod/Chain`: composition factors of the joint chain modules.
#assert_proved GroupIso.F2ClMod.simple_step GroupIso.F2ClMod.simple_map_of_injOn
  GroupIso.F2ClMod.good_of_qIso GroupIso.F2ClMod.intGood_trans GroupIso.F2ClMod.intGood_trivial
  GroupIso.F2ClMod.intGood_simple GroupIso.F2ClMod.chainL_zero GroupIso.F2ClMod.chainL_succ
  GroupIso.F2ClMod.chainL_top GroupIso.F2ClMod.isInv_chainL GroupIso.F2ClMod.layer_scal
  GroupIso.F2ClMod.layer_top GroupIso.F2ClMod.layer_mid GroupIso.F2ClMod.intGood_chain
  GroupIso.F2ClMod.compDisjZ_chain

-- `F2ClMod/Joint`: the joint algebra is the chain algebra times a separate semisimple factor.
#assert_proved GroupIso.F2ClMod.envFp_comp_surj GroupIso.F2ClMod.envFp_map
  GroupIso.F2ClMod.envFp_prod_diag GroupIso.F2ClMod.envFp_blk₁ GroupIso.F2ClMod.envFp_blk₂
  GroupIso.F2ClMod.jointChain_separate

-- `OddChainInj`: `family:odd-image`, the remaining simple types, and the full statement.
#assert_proved GroupIso.Classical.family_odd_image_separate GroupIso.Classical.family_odd_image_full

-- `CharTwo/Adjoint`: `family:binary-adjoint`, composition-disjoint simple types, and the full
-- statement.
#assert_proved GroupIso.Classical.family_binary_adjoint_separate
  GroupIso.Classical.family_binary_adjoint_full

-- `F2ClMod/DualGen`, `NatFp`, `Univ`, `BinaryPoly`: the cogenerator of `family:binary-images` of
-- `F_2`-dimension `(2d+1)⁴`, independent of the joint sum.
#assert_proved GroupIso.F2ClMod.exists_dualReg_model_gen GroupIso.F2ClMod.card_K
  GroupIso.F2ClMod.card_natSpace GroupIso.F2ClMod.natRep_mulVec GroupIso.F2ClMod.isBasicRep_natRep
  GroupIso.F2ClMod.twistDualHom_eq_map GroupIso.F2ClMod.isBasicRep_repT
  GroupIso.F2ClMod.basic_equiv GroupIso.F2ClMod.sum_dimT GroupIso.F2ClMod.card_uniHS
  GroupIso.F2ClMod.rel_transfer GroupIso.F2ClMod.rel_uniHS GroupIso.F2ClMod.isAInjective_of_rel
  GroupIso.Classical.binary_injective_cogenerator_poly GroupIso.Classical.family_binary_images_poly

end GroupIso.Verification
