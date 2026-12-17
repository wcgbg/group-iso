import GroupIso.Classical.CharTwo.BinaryImages
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 2 of step P6, key `C2Img`: the assembly of `family:binary-images`
(`family:combined-characteristic-two-action`), the injective models and the prime-field assertion of
`family:orthogonal-image`.

* `binary_injective_cogenerator` and `binary_embed_of_cogenerator` are proved, hence
  `family_binary_images`. The cogenerator is the dual of the joint enveloping algebra, realized as a
  quotient of a power of `B` (`P6bC2Img.exists_dualReg_model`, `CharTwo/P6bC2Img/DualRegular.lean`);
  powers of injective models are `P6bC2Img.powX` (`CharTwo/BinaryImages.lean`).
* `orthInjModels_spec` (the injective models of `family:orthogonal-image`,
  given the enveloping algebra) is proved: explicit idempotents and functionals
  (`CharTwo/P6bC2Img/InjCrit.lean`, `OrthPair.lean`, `OrthInj.lean`).
* `orthogonal_envFp` is reduced to the twist hypothesis `P6bC2Img.orthogonal_sqTwistNoCommon`
  through `family_augmentation_descent` (itself reduced to
  `augIdeal_le_ann_sup`) and the transport
  `P6bC2Img.envFp_sqRep_transport` (`CharTwo/P6bC2Img/SqEnvFp.lean`).
-/

namespace GroupIso.Verification

-- `CharTwo/P6bC2Img/DualRegular`: powers, transport of injectivity, and `D(A)` as a quotient of
-- a power of `W`.
#assert_proved GroupIso.Classical.P6bC2Img.piRep GroupIso.Classical.P6bC2Img.piRep_apply
  GroupIso.Classical.P6bC2Img.isAInjective_pi GroupIso.Classical.P6bC2Img.isAInjective_of_equiv
  GroupIso.Classical.P6bC2Img.powPiEquiv GroupIso.Classical.P6bC2Img.powPiEquiv_apply
  GroupIso.Classical.P6bC2Img.powPiEquiv_mem_pi GroupIso.Classical.P6bC2Img.envSubP
  GroupIso.Classical.P6bC2Img.mem_envSubP GroupIso.Classical.P6bC2Img.algHom_mem_envSubP
  GroupIso.Classical.P6bC2Img.mul_mem_envSubP GroupIso.Classical.P6bC2Img.asAlgebraHom_eq_sum
  GroupIso.Classical.P6bC2Img.asAlgebraHom_mem GroupIso.Classical.P6bC2Img.end_smul
  GroupIso.Classical.P6bC2Img.exists_extend_addHom
  GroupIso.Classical.P6bC2Img.exists_rep_functional
  GroupIso.Classical.P6bC2Img.exists_dualReg_model

-- `CharTwo/P6bC2Img/SqEnvFp`: transport of `family:augmentation-descent` to `T`.
#assert_proved GroupIso.Classical.P6bC2Img.envFp_sqRep_transport

-- `CharTwo/BinaryImages`: powers of injective models, the base model, and `family:binary-images`.
#assert_proved GroupIso.Classical.P6bC2Img.powMo GroupIso.Classical.P6bC2Img.powOr
  GroupIso.Classical.P6bC2Img.powOAmb GroupIso.Classical.P6bC2Img.powE
  GroupIso.Classical.P6bC2Img.powX GroupIso.Classical.P6bC2Img.baseDen
  GroupIso.Classical.P6bC2Img.baseDen_le_PI GroupIso.Classical.P6bC2Img.powE_equivariant
  GroupIso.Classical.P6bC2Img.powE_mem_NI GroupIso.Classical.P6bC2Img.powE_mem_PI
  GroupIso.Classical.P6bC2Img.baseX GroupIso.Classical.P6bC2Img.baseE
  GroupIso.Classical.P6bC2Img.baseE_equivariant GroupIso.Classical.P6bC2Img.mem_baseX_NI
  GroupIso.Classical.P6bC2Img.eq_zero_of_mem_baseDen
  GroupIso.Classical.binary_injective_cogenerator GroupIso.Classical.binary_embed_of_cogenerator
  GroupIso.Classical.family_binary_images

-- `CharTwo/P6bC2Img/InjCrit`: injectivity from a cogenerating functional (equation
-- `family:dual-right-evaluation`), surjectivity from faithfulness, socles.
#assert_proved GroupIso.Classical.P6bC2Img.linRep GroupIso.Classical.P6bC2Img.linRep_apply
  GroupIso.Classical.P6bC2Img.linRep_single GroupIso.Classical.P6bC2Img.exists_act
  GroupIso.Classical.P6bC2Img.act_mul GroupIso.Classical.P6bC2Img.act_mem
  GroupIso.Classical.P6bC2Img.isAInjectiveK_of_functional GroupIso.Classical.P6bC2Img.envAlg_mul_mem
  GroupIso.Classical.P6bC2Img.hsurj_of_faithful GroupIso.Classical.P6bC2Img.mem_envAlg_invariant
  GroupIso.Classical.P6bC2Img.isIndecK_of_socle GroupIso.Classical.P6bC2Img.diagEnd
  GroupIso.Classical.P6bC2Img.isAInjectiveK_prod GroupIso.Classical.P6bC2Img.isIndecK_prod

-- `CharTwo/P6bC2Img/OrthPair`: the tensor polar pairing, orthogonal complements, and the elements
-- `r_{u,v}`, `s_{u,v}` of `𝓑`.
#assert_proved GroupIso.Classical.P6bC2Img.pp GroupIso.Classical.P6bC2Img.pp_apply
  GroupIso.Classical.P6bC2Img.pp_eq_sum GroupIso.Classical.P6bC2Img.sum_mul_eq_trace'
  GroupIso.Classical.P6bC2Img.pp_eq_trace GroupIso.Classical.P6bC2Img.sum_single
  GroupIso.Classical.P6bC2Img.OD GroupIso.Classical.P6bC2Img.od_of
  GroupIso.Classical.P6bC2Img.OD.omega_symm GroupIso.Classical.P6bC2Img.OD.J_omega
  GroupIso.Classical.P6bC2Img.OD.omega_J GroupIso.Classical.P6bC2Img.pp_comm
  GroupIso.Classical.P6bC2Img.pp_transpose GroupIso.Classical.P6bC2Img.pp_sqX
  GroupIso.Classical.P6bC2Img.pp_sqX_sqX GroupIso.Classical.P6bC2Img.OD.conj_inv
  GroupIso.Classical.P6bC2Img.pp_nondeg GroupIso.Classical.P6bC2Img.pp_nondeg'
  GroupIso.Classical.P6bC2Img.omega_ne_zero GroupIso.Classical.P6bC2Img.pp_alt_sym
  GroupIso.Classical.P6bC2Img.pp_sym_alt GroupIso.Classical.P6bC2Img.omega_mem_alt
  GroupIso.Classical.P6bC2Img.omega_mem_sym GroupIso.Classical.P6bC2Img.sqX_omega
  GroupIso.Classical.P6bC2Img.pp_omega_omega GroupIso.Classical.P6bC2Img.ell_sqX
  GroupIso.Classical.P6bC2Img.ell_alt GroupIso.Classical.P6bC2Img.mem_ellKer
  GroupIso.Classical.P6bC2Img.ellKer_le_sym GroupIso.Classical.P6bC2Img.yOp_eq
  GroupIso.Classical.P6bC2Img.exists_pp_omega_one GroupIso.Classical.P6bC2Img.perp_sym
  GroupIso.Classical.P6bC2Img.perp_omega GroupIso.Classical.P6bC2Img.perp_ellKer
  GroupIso.Classical.P6bC2Img.perp_kerfQ GroupIso.Classical.P6bC2Img.omega_eq_sum
  GroupIso.Classical.P6bC2Img.ell_omega GroupIso.Classical.P6bC2Img.pp_omega_X
  GroupIso.Classical.P6bC2Img.pp_omega_X_odd GroupIso.Classical.P6bC2Img.pp_omega_X_even
  GroupIso.Classical.P6bC2Img.exists_ellKer_not_omega GroupIso.Classical.P6bC2Img.exists_sym_not_alt
  GroupIso.Classical.P6bC2Img.ex_omega GroupIso.Classical.P6bC2Img.ex_sym
  GroupIso.Classical.P6bC2Img.ex_ellKer GroupIso.Classical.P6bC2Img.ex_kerfQ
  GroupIso.Classical.P6bC2Img.exists_gamma0 GroupIso.Classical.P6bC2Img.exists_alt_one
  GroupIso.Classical.P6bC2Img.rk GroupIso.Classical.P6bC2Img.rk_apply
  GroupIso.Classical.P6bC2Img.rk_adj GroupIso.Classical.P6bC2Img.sk
  GroupIso.Classical.P6bC2Img.sk_apply GroupIso.Classical.P6bC2Img.mem_orthAlg_of
  GroupIso.Classical.P6bC2Img.orthAlg_props GroupIso.Classical.P6bC2Img.rk_mem
  GroupIso.Classical.P6bC2Img.sqX_mem_ellKer GroupIso.Classical.P6bC2Img.sk_mem

-- `CharTwo/P6bC2Img/OrthInj` and `CharTwo/OrthImage`: the orthogonal injective models.
#assert_proved GroupIso.Classical.P6bC2Img.smul_mem_of_ne GroupIso.Classical.P6bC2Img.hModel
  GroupIso.Classical.P6bC2Img.sym_mem_altX GroupIso.Classical.P6bC2Img.altX_inv
  GroupIso.Classical.P6bC2Img.wModel GroupIso.Classical.P6bC2Img.kerfQX_inv
  GroupIso.Classical.P6bC2Img.oddModel GroupIso.Classical.P6bC2Img.evenDen
  GroupIso.Classical.P6bC2Img.mem_evenDen GroupIso.Classical.P6bC2Img.diagEnd_apply
  GroupIso.Classical.P6bC2Img.evenDen_inv GroupIso.Classical.P6bC2Img.evenModel
#assert_proved GroupIso.Classical.orthInjModels_spec

-- `CharTwo/OrthImage`: the prime-field enveloping algebra, modulo the twist hypothesis and the
-- remaining step `augIdeal_le_ann_sup` of `family:augmentation-descent`.
#assert_proved_modulo GroupIso.Classical.orthogonal_envFp
  [GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon, GroupIso.Classical.augIdeal_le_ann_sup]

end GroupIso.Verification
