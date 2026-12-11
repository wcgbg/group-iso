import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.Verification.Audit

/-! Axiom audit for wave 6, key `Cubic`: the remaining properties of `cubic:detection`
(`cubic:detection`). The one-factor prime-field step `W5Cubic.fp_cubic_h1_one` of
`tensor:cubic-cohomology` is proved by the field descent of `tensor:cubic-cohomology` (`ThreeTensor/Alg3/W6Cubic/*.lean`, namespace `GroupIso.W6Cubic`: the twisted
decomposition `K ⊗_{F_p} K ⊗_{F_p} K ≅ K^{f²}` of a prime-field cubic module of `K`-spaces, which
carries the prime-field pairing submodule onto the product of the pairing submodules of the
twisted components) from the defining-field statement `Classical.tensor_cubic_one_factor`. Hence
`W4Cubic.cubic_targets_h1` rests only on the characteristic-two parabolic steps of Appendix C.5
(`Classical.su_cubic_h1_stab_trivChar`, `Classical.omega_cubic_h1_stab`).
`W4Cubic.cubic_targets_detect` is unchanged here (stated, sorry, at wave 6; for its later status
see `Verification/W7Cubic.lean` and `Verification/W8Cubic.lean`). -/

namespace GroupIso.Verification

-- `W6Cubic/Sep.lean`: multiplication by separating functions.
#assert_proved GroupIso.W6Cubic.closed_mul_all GroupIso.W6Cubic.mem_of_closed

-- `W6Cubic/Frob.lean`: Frobenius twists; functoriality and generators of the pairing submodule.
#assert_proved GroupIso.W6Cubic.fr GroupIso.W6Cubic.fr_apply GroupIso.W6Cubic.fr_zero
  GroupIso.W6Cubic.fv GroupIso.W6Cubic.fv_zero GroupIso.W6Cubic.fv_add GroupIso.W6Cubic.fv_smul
  GroupIso.W6Cubic.fv_single_one GroupIso.W6Cubic.fv_mulVec GroupIso.W6Cubic.fr_bijective
  GroupIso.W6Cubic.fv_surjective GroupIso.W6Cubic.fr_separates GroupIso.W6Cubic.map_mem_invariants
  GroupIso.W6Cubic.map_kappa₂ GroupIso.W6Cubic.map_kappa₃ GroupIso.W6Cubic.pairingSub_map_mem
  GroupIso.W6Cubic.range_eq_span_tmul' GroupIso.W6Cubic.pairingGens
  GroupIso.W6Cubic.pairingSub_eq_span

-- `W6Cubic/Pair.lean`: the prime-field tensor product of two `K`-spaces.
#assert_proved GroupIso.W6Cubic.zmod_smul_eq GroupIso.W6Cubic.balanced GroupIso.W6Cubic.liftZ
  GroupIso.W6Cubic.liftZ_tmul GroupIso.W6Cubic.mulK GroupIso.W6Cubic.e_mulK
  GroupIso.W6Cubic.mulK_comm GroupIso.W6Cubic.pairBil GroupIso.W6Cubic.pairMap
  GroupIso.W6Cubic.pairMap_tmul GroupIso.W6Cubic.pairMap_mulK_left
  GroupIso.W6Cubic.pairMap_mulK_right GroupIso.W6Cubic.pairMap_equivariant
  GroupIso.W6Cubic.finite_of_equiv GroupIso.W6Cubic.finrank_of_equiv
  GroupIso.W6Cubic.card_tensor_pair GroupIso.W6Cubic.card_ktensor GroupIso.W6Cubic.span_basis_tmul
  GroupIso.W6Cubic.pairMap_bijective GroupIso.W6Cubic.exists_pair_invariant

-- `W6Cubic/Descent.lean`: prime-field descent of the cubic quotient `H^1`.
#assert_proved GroupIso.W6Cubic.Tgt GroupIso.W6Cubic.triBil GroupIso.W6Cubic.triMap
  GroupIso.W6Cubic.triMap_tmul GroupIso.W6Cubic.triMap_kappa₂ GroupIso.W6Cubic.triMap_kappa₃
  GroupIso.W6Cubic.TwistOK GroupIso.W6Cubic.triMap_equivariant GroupIso.W6Cubic.triMap_mulK₁
  GroupIso.W6Cubic.triMap_mulK₂ GroupIso.W6Cubic.triMap_mulK₃ GroupIso.W6Cubic.triMap_closed
  GroupIso.W6Cubic.span_basis_tmul₃ GroupIso.W6Cubic.triMap_bijective
  GroupIso.W6Cubic.pairMap_mem_invariants GroupIso.W6Cubic.triMap_mem_of_mem
  GroupIso.W6Cubic.mulK_comm' GroupIso.W6Cubic.mem_pairingSub_iff GroupIso.W6Cubic.h1_descent

-- `W6Cubic/OneFactor.lean`: the twisted components of one factor.
#assert_proved GroupIso.W6Cubic.cubeRep_comp GroupIso.W6Cubic.cubicVanish_comp_mulEquiv
  GroupIso.W6Cubic.twistDualHom_val GroupIso.W6Cubic.piJ GroupIso.W6Cubic.piJ_val
  GroupIso.W6Cubic.slotTw GroupIso.W6Cubic.natActD_map_fr GroupIso.W6Cubic.twist_slot
#assert_proved_modulo GroupIso.W6Cubic.comp_cubic_h1
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab]

-- The target and its consumers: only the characteristic-two parabolic steps of Appendix C.5
-- (and, for `cubic_detection`, the detection step) remain.
#assert_proved_modulo GroupIso.W5Cubic.fp_cubic_h1_one
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.W5Cubic.fp_cubic_h1
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.W5Cubic.tgt_h1
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.W4Cubic.cubic_targets_h1
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.cubic_detection
  [GroupIso.Classical.su_cubic_h1_stab_trivChar, GroupIso.Classical.omega_cubic_h1_stab,
    GroupIso.W4Cubic.cubic_targets_detect]

end GroupIso.Verification
