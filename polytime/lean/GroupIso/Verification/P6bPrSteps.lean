import GroupIso.Classical.Pairing
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2 (second wave), key `PrSteps`: the pairing-map steps of
`tensor:insertion-support` and `tensor:binary-cubic-invariants`
(`family:char2-invariant-tools`), and the fixed vectors of the unitary and orthogonal groups (`tensor:cubic-cohomology`).

* Proved without cited axioms: `pairingMap_injective` (the coordinate test, from irreducibility
  with scalar commutant), `sRep_invariants_eq_bot` and `unitary_orthogonal_fixed` (no fixed
  vectors, from irreducibility). The root-element arguments are those of
  `Deg2/R2b/IndexIrred*.lean` and `MatrixGroup/LC/Cent*.lean`.
* `odd_constituent_basic` is proved from the statement of `family_derived_transfer` (the central
  signs of the full groups act through `K[D]` on the joint sum).
* `odd_basic_hom_range` uses its one-factor case `odd_same_factor_hom_range`.
  The four coordinate proofs are in `W5HomRange/`.
-/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Classical.pairingMap_injective GroupIso.Classical.sRep_invariants_eq_bot
  GroupIso.Classical.unitary_orthogonal_fixed
#assert_proved_modulo GroupIso.Classical.odd_constituent_basic
  [GroupIso.Classical.family_derived_transfer]
#assert_proved_modulo GroupIso.Classical.odd_basic_hom_range
  [GroupIso.Classical.odd_same_factor_hom_range]

-- What they complete: the fixed vectors of the slot modules (`Assembly.lean`).
#assert_proved GroupIso.Classical.oneRep_h0Zero GroupIso.Classical.sRep_h0Zero_single
  GroupIso.Classical.sRep_h0Zero

-- `P6bPrSteps/Irred`: the basic modules are irreducible with scalar commutant.
#assert_proved GroupIso.Classical.P6bPrSteps.CentFam GroupIso.Classical.P6bPrSteps.irredFam_dual
  GroupIso.Classical.P6bPrSteps.centFam_dual GroupIso.Classical.P6bPrSteps.clForm_irr_cent
  GroupIso.Classical.P6bPrSteps.clForm_twistDual_irr_cent GroupIso.Classical.P6bPrSteps.slotHom
  GroupIso.Classical.P6bPrSteps.sRep_eq_matRep GroupIso.Classical.P6bPrSteps.slotHom_mulSingle
  GroupIso.Classical.P6bPrSteps.slot_irr_cent

-- `P6bPrSteps/PairInj`: invariant pairings and the coordinate test.
#assert_proved GroupIso.Classical.P6bPrSteps.matOf GroupIso.Classical.P6bPrSteps.matInv
  GroupIso.Classical.P6bPrSteps.matInv_add GroupIso.Classical.P6bPrSteps.matInv_matOf
  GroupIso.Classical.P6bPrSteps.matOf_injective GroupIso.Classical.P6bPrSteps.matOf_map
  GroupIso.Classical.P6bPrSteps.inv_transpose_mul GroupIso.Classical.P6bPrSteps.matOf_invariant
  GroupIso.Classical.P6bPrSteps.invariant_transpose
  GroupIso.Classical.P6bPrSteps.range_eq_top_of_invariant
  GroupIso.Classical.P6bPrSteps.finrank_invariants_le_one
  GroupIso.Classical.P6bPrSteps.tensor_eq_sum_coord_left GroupIso.Classical.P6bPrSteps.ev3
  GroupIso.Classical.P6bPrSteps.ev3_kappa₂ GroupIso.Classical.P6bPrSteps.ev3_kappa₃
  GroupIso.Classical.P6bPrSteps.range_ne_top_of_low_rank
  GroupIso.Classical.P6bPrSteps.matOf_sum_apply GroupIso.Classical.P6bPrSteps.coef_eq_zero_of_range
  GroupIso.Classical.P6bPrSteps.pairingMap_injective_of_irred

-- `P6bPrSteps/SignAlg`: component matrices, block sums, group-algebra actions.
#assert_proved GroupIso.Classical.P6bPrSteps.compDec GroupIso.Classical.P6bPrSteps.compDec_injective
  GroupIso.Classical.P6bPrSteps.compDec_surjective GroupIso.Classical.P6bPrSteps.compMat_apply
  GroupIso.Classical.P6bPrSteps.kron_smul_one GroupIso.Classical.P6bPrSteps.factorMat_neg_one
  GroupIso.Classical.P6bPrSteps.compMat_neg_one GroupIso.Classical.P6bPrSteps.blockSum_add
  GroupIso.Classical.P6bPrSteps.blockSum_smul GroupIso.Classical.P6bPrSteps.blockSum_zero
  GroupIso.Classical.P6bPrSteps.blockSum_sum GroupIso.Classical.P6bPrSteps.blockSum_inj
  GroupIso.Classical.P6bPrSteps.asAlgebraHom_apply GroupIso.Classical.P6bPrSteps.liftMap
  GroupIso.Classical.P6bPrSteps.asAlgebraHom_liftMap
  GroupIso.Classical.P6bPrSteps.mulVec_single_apply GroupIso.Classical.P6bPrSteps.ite_prod3
  GroupIso.Classical.P6bPrSteps.ite_prod2 GroupIso.Classical.P6bPrSteps.cube_asAlgebraHom_eq_smul
  GroupIso.Classical.P6bPrSteps.sq_asAlgebraHom_eq_smul GroupIso.Classical.P6bPrSteps.sum_prod_split
  GroupIso.Classical.P6bPrSteps.comp_identity GroupIso.Classical.P6bPrSteps.comp_identity_finset

-- `P6bPrSteps/SignSep`: positions of tensor products (the parts not using `family:derived-transfer`).
#assert_proved GroupIso.Classical.P6bPrSteps.exists_asAlgebraHom_of_mem_closure
  GroupIso.Classical.P6bPrSteps.neg_one_mem_formStab GroupIso.Classical.P6bPrSteps.neg_one_mem_oG
  GroupIso.Classical.P6bPrSteps.neg_one_pow_prime_pow GroupIso.Classical.P6bPrSteps.glToF_neg_one
  GroupIso.Classical.P6bPrSteps.PosData GroupIso.Classical.P6bPrSteps.PosData.congr
  GroupIso.Classical.P6bPrSteps.PosData.w_in GroupIso.Classical.P6bPrSteps.cube_sign
  GroupIso.Classical.P6bPrSteps.sq_sign GroupIso.Classical.P6bPrSteps.fac
  GroupIso.Classical.P6bPrSteps.twistDual_eq_factorMat GroupIso.Classical.P6bPrSteps.dcast
  GroupIso.Classical.P6bPrSteps.natM GroupIso.Classical.P6bPrSteps.embI
  GroupIso.Classical.P6bPrSteps.posData_slot GroupIso.Classical.P6bPrSteps.oHom
  GroupIso.Classical.P6bPrSteps.slotRep_eq_matRep GroupIso.Classical.P6bPrSteps.κO
  GroupIso.Classical.P6bPrSteps.posData_opt

-- `P6bPrSteps/Constituent`: signs, degree-one modules, parity.
#assert_proved GroupIso.Classical.P6bPrSteps.false_of_sign_ne
  GroupIso.Classical.P6bPrSteps.subquotIso_top_of_equiv
  GroupIso.Classical.P6bPrSteps.sRep_irreducible GroupIso.Classical.P6bPrSteps.slot_none_iso
  GroupIso.Classical.P6bPrSteps.none_slot_iso GroupIso.Classical.P6bPrSteps.sum_card_slots
  GroupIso.Classical.P6bPrSteps.sum_card_two GroupIso.Classical.P6bPrSteps.sum_card_none
  GroupIso.Classical.P6bPrSteps.exists_sign_ne

-- `P6bPrSteps/HomRange`: maps from a basic module, all configurations except one factor.
#assert_proved GroupIso.Classical.P6bPrSteps.mem_range_lTensor_invariants
  GroupIso.Classical.P6bPrSteps.mem_range_rTensor_invariants
  GroupIso.Classical.P6bPrSteps.kappa₂Equiv GroupIso.Classical.P6bPrSteps.kappa₂Equiv_apply
  GroupIso.Classical.P6bPrSteps.kappa₂Equiv_equivariant
  GroupIso.Classical.P6bPrSteps.kappa₃_equivariant' GroupIso.Classical.P6bPrSteps.sRep_embI_ne
  GroupIso.Classical.P6bPrSteps.sRep_eq_embI GroupIso.Classical.P6bPrSteps.sRep_embI_invariants
  GroupIso.Classical.P6bPrSteps.fixed_of_factor_ne GroupIso.Classical.P6bPrSteps.sRep_eq_embI'
  GroupIso.Classical.P6bPrSteps.invariants_embI_le
  GroupIso.Classical.P6bPrSteps.hom_eq_zero_of_alone₁
  GroupIso.Classical.P6bPrSteps.hom_eq_zero_of_alone₂
  GroupIso.Classical.P6bPrSteps.hom_eq_zero_of_alone₃
  GroupIso.Classical.P6bPrSteps.range_lTensor_mono GroupIso.Classical.P6bPrSteps.range_rTensor_mono
  GroupIso.Classical.P6bPrSteps.hom_range_le_of_pair₁
  GroupIso.Classical.P6bPrSteps.hom_range_le_of_pair₂
  GroupIso.Classical.P6bPrSteps.hom_range_le_of_pair₃
  GroupIso.Classical.P6bPrSteps.hom_eq_zero_of_none
  GroupIso.Classical.P6bPrSteps.hom_range_le_of_not_same

-- `P6bPrSteps/SignSep`: the central sign through `family:derived-transfer`.
#assert_proved_modulo GroupIso.Classical.P6bPrSteps.neg_one_mem_envFp
  [GroupIso.Classical.family_derived_transfer]
#assert_proved_modulo GroupIso.Classical.P6bPrSteps.comp_sign_identity
  [GroupIso.Classical.family_derived_transfer]
#assert_proved_modulo GroupIso.Classical.P6bPrSteps.slot_sign_separation
  [GroupIso.Classical.family_derived_transfer]

end GroupIso.Verification
