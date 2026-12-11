import GroupIso.Classical.Pairing.CubicB
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2 (second wave), key `PrCubB`: the characteristic-two cubic
cohomology steps of Appendix C.5 in `Classical/Pairing/CubicB.lean` (`family:char2-invariant-tools`, `family:cohomology-cubic-pairing-quotients`). All proved declarations below depend on no cited axiom.

* `binary_pairingMap_injective` (`tensor:binary-cubic-invariants`): the basic modules of a valid derived
  classical group of dimension `≥ 10` are irreducible with scalar commutant (`PrCubB/Irred`), so
  each `B_i` is zero or spanned by one nondegenerate pairing, and the coordinate test of the paper
  isolates each position (`PrCubB/PairInj`).
* `tensor_gl_cohomology_det` (`tensor:gl-cohomology`): the torus weight argument (`PrCubB/GLDet`).
* `unitary_wittGE` (`family:classical-groups-over-finite-fields`, `tensor:su-cubic-cohomology`): `PrCubB/Witt`.
* `sp_pairing_coh_injective` (`tensor:sp-cubic-cohomology`): the maps `D_i` (`PrCubB/SpFacts`,
  `PrCubB/SpPair`) and the cochain glue (`PrCubB/CohGlue`), given the stabilization hypothesis.
* `sp_pairing_h1_surj` (`tensor:sp-cubic-cohomology`): the dimension count
  (`PrCubB/CohGlue`, `PrCubB/SpPair`), given the dimension hypothesis.

The parabolic calculations for `SU` and `Ω` now give `su_natural_h1`, `su_cubic_h1_quot`,
`omega_natural_h1` and `omega_cubic_h1_quot` in `Classical/Pairing/CubicB.lean`.
-/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Classical.binary_pairingMap_injective
  GroupIso.Classical.tensor_gl_cohomology_det GroupIso.Classical.unitary_wittGE
  GroupIso.Classical.sp_pairing_coh_injective GroupIso.Classical.sp_pairing_h1_surj

-- `PrCubB/Witt`: totally isotropic subspaces of a finite Hermitian space.
#assert_proved GroupIso.Classical.P6bPrCubB.unitary_ts_large

-- `PrCubB/GLDet`: the determinant-character assertion of `tensor:gl-cohomology`.
#assert_proved GroupIso.Classical.P6bPrCubB.RowStd
  GroupIso.Classical.P6bPrCubB.mulVec_apply_of_rowStd GroupIso.Classical.P6bPrCubB.rowStd_one
  GroupIso.Classical.P6bPrCubB.rowStd_kron GroupIso.Classical.P6bPrCubB.rowStd_blockSum_inl
  GroupIso.Classical.P6bPrCubB.rowStd_factorMat GroupIso.Classical.P6bPrCubB.compMat_rowStd
  GroupIso.Classical.P6bPrCubB.diagGL GroupIso.Classical.P6bPrCubB.diagGL_val
  GroupIso.Classical.P6bPrCubB.diagGL_injective GroupIso.Classical.P6bPrCubB.det_diagGL
  GroupIso.Classical.P6bPrCubB.torusAt GroupIso.Classical.P6bPrCubB.det_torusAt
  GroupIso.Classical.P6bPrCubB.diagonal_comm_transvection
  GroupIso.Classical.P6bPrCubB.glTensor_torus GroupIso.Classical.P6bPrCubB.h1Zero_of_card
  GroupIso.Classical.P6bPrCubB.card_torus_ne_zero GroupIso.Classical.P6bPrCubB.det_twist_h0_h1

-- `PrCubB/Irred`: the basic modules are irreducible with scalar commutant.
#assert_proved GroupIso.Classical.P6bPrCubB.CentFam GroupIso.Classical.P6bPrCubB.clForm_irr_cent
  GroupIso.Classical.P6bPrCubB.clForm_twistDual_irr_cent

-- `PrCubB/PairInj`: injectivity of the pairing maps.
#assert_proved GroupIso.Classical.P6bPrCubB.matOf GroupIso.Classical.P6bPrCubB.matOf_tmul
  GroupIso.Classical.P6bPrCubB.matInv GroupIso.Classical.P6bPrCubB.matInv_add
  GroupIso.Classical.P6bPrCubB.matInv_matOf GroupIso.Classical.P6bPrCubB.matOf_injective
  GroupIso.Classical.P6bPrCubB.matOf_map GroupIso.Classical.P6bPrCubB.inv_transpose_mul
  GroupIso.Classical.P6bPrCubB.matOf_invariant GroupIso.Classical.P6bPrCubB.det_ne_zero_of_invariant
  GroupIso.Classical.P6bPrCubB.finrank_invariants_le_one
  GroupIso.Classical.P6bPrCubB.tensor_eq_sum_coord_left GroupIso.Classical.P6bPrCubB.ev3
  GroupIso.Classical.P6bPrCubB.ev3_tmul GroupIso.Classical.P6bPrCubB.ev3_kappa₂
  GroupIso.Classical.P6bPrCubB.ev3_kappa₃ GroupIso.Classical.P6bPrCubB.det_eq_zero_of_low_rank
  GroupIso.Classical.P6bPrCubB.matOf_sum_apply
  GroupIso.Classical.P6bPrCubB.pairingMap_injective_of_irred

-- `PrCubB/CohGlue`: cochain-level glue and the bridge to Mathlib's `groupCohomology`.
#assert_proved GroupIso.Classical.P6bPrCubB.mem_cocycles₁_of_aff
  GroupIso.Classical.P6bPrCubB.aff_of_mem_cocycles₁
  GroupIso.Classical.P6bPrCubB.mem_coboundaries₁_iff' GroupIso.Classical.P6bPrCubB.mem_cocycles₂_of
  GroupIso.Classical.P6bPrCubB.mem_coboundaries₂_iff'
  GroupIso.Classical.P6bPrCubB.coboundary₁_of_map_injective
  GroupIso.Classical.P6bPrCubB.coboundary₂_of_map_injective GroupIso.Classical.P6bPrCubB.fsum
  GroupIso.Classical.P6bPrCubB.fsum_apply GroupIso.Classical.P6bPrCubB.fsum_equivariant
  GroupIso.Classical.P6bPrCubB.fsum_coboundary GroupIso.Classical.P6bPrCubB.glue_h1MapInj
  GroupIso.Classical.P6bPrCubB.glue_h2MapInj GroupIso.Classical.P6bPrCubB.glue_h1MapSurj

-- `PrCubB/SpFacts`: hyperbolic planes and the twisted natural modules of `Sp(J)`.
#assert_proved GroupIso.Classical.P6bPrCubB.tensorCoordL
  GroupIso.Classical.P6bPrCubB.tensorCoordL_tmul GroupIso.Classical.P6bPrCubB.tensorCoordL_map
  GroupIso.Classical.P6bPrCubB.twVec_eq GroupIso.Classical.P6bPrCubB.twVec_add
  GroupIso.Classical.P6bPrCubB.twVec_sub GroupIso.Classical.P6bPrCubB.twVec_smul
  GroupIso.Classical.P6bPrCubB.twVec_injective GroupIso.Classical.P6bPrCubB.twJ
  GroupIso.Classical.P6bPrCubB.tw_dot GroupIso.Classical.P6bPrCubB.dot_conj
  GroupIso.Classical.P6bPrCubB.sp_mat GroupIso.Classical.P6bPrCubB.tw_form
  GroupIso.Classical.P6bPrCubB.skew_dot GroupIso.Classical.P6bPrCubB.sp_transv_mem
  GroupIso.Classical.P6bPrCubB.transv_mulVec GroupIso.Classical.P6bPrCubB.twFixed_mem
  GroupIso.Classical.P6bPrCubB.lam GroupIso.Classical.P6bPrCubB.lam_apply
  GroupIso.Classical.P6bPrCubB.lam_smul GroupIso.Classical.P6bPrCubB.twPlane_fixed
  GroupIso.Classical.P6bPrCubB.lam_invariant GroupIso.Classical.P6bPrCubB.lam_comp
  GroupIso.Classical.P6bPrCubB.coord_fixed_right GroupIso.Classical.P6bPrCubB.coord_fixed_left
  GroupIso.Classical.P6bPrCubB.coord_mem_right GroupIso.Classical.P6bPrCubB.coord_mem_left
  GroupIso.Classical.P6bPrCubB.tensorCoord_lam_eq GroupIso.Classical.P6bPrCubB.exists_norm_pair

-- `PrCubB/SpPair`: the maps `D_i` and the symplectic pairing maps in degrees one and two.
#assert_proved GroupIso.Classical.P6bPrCubB.kappa₂E GroupIso.Classical.P6bPrCubB.kappa₂E_tmul
  GroupIso.Classical.P6bPrCubB.kappa₂E_symm_tmul GroupIso.Classical.P6bPrCubB.kappa₂_tmul'
  GroupIso.Classical.P6bPrCubB.kappa₃_tmul' GroupIso.Classical.P6bPrCubB.pf
  GroupIso.Classical.P6bPrCubB.pf_tmul GroupIso.Classical.P6bPrCubB.theta₁
  GroupIso.Classical.P6bPrCubB.theta₂ GroupIso.Classical.P6bPrCubB.theta₃
  GroupIso.Classical.P6bPrCubB.theta₁_tmul GroupIso.Classical.P6bPrCubB.theta₂_tmul
  GroupIso.Classical.P6bPrCubB.theta₃_tmul GroupIso.Classical.P6bPrCubB.theta₁_map
  GroupIso.Classical.P6bPrCubB.theta₂_map GroupIso.Classical.P6bPrCubB.theta₃_map
  GroupIso.Classical.P6bPrCubB.theta₁_ins₁ GroupIso.Classical.P6bPrCubB.theta₁_ins₂
  GroupIso.Classical.P6bPrCubB.theta₁_ins₃ GroupIso.Classical.P6bPrCubB.theta₂_ins₁
  GroupIso.Classical.P6bPrCubB.theta₂_ins₂ GroupIso.Classical.P6bPrCubB.theta₂_ins₃
  GroupIso.Classical.P6bPrCubB.theta₃_ins₁ GroupIso.Classical.P6bPrCubB.theta₃_ins₂
  GroupIso.Classical.P6bPrCubB.theta₃_ins₃ GroupIso.Classical.P6bPrCubB.exists_span_inv
  GroupIso.Classical.P6bPrCubB.lTensor_span_one GroupIso.Classical.P6bPrCubB.rTensor_span_one
  GroupIso.Classical.P6bPrCubB.eq_zero_of_tmul_eq_zero
  GroupIso.Classical.P6bPrCubB.eq_zero_of_tmul_eq_zero'
  GroupIso.Classical.P6bPrCubB.pairingMap_three GroupIso.Classical.P6bPrCubB.pairingMap_ins₁
  GroupIso.Classical.P6bPrCubB.pairingMap_ins₂ GroupIso.Classical.P6bPrCubB.pairingMap_ins₃
  GroupIso.Classical.P6bPrCubB.sum_elig GroupIso.Classical.P6bPrCubB.cubeRep_sp
  GroupIso.Classical.P6bPrCubB.sp_pos₁ GroupIso.Classical.P6bPrCubB.sp_pos₂
  GroupIso.Classical.P6bPrCubB.sp_pos₃ GroupIso.Classical.P6bPrCubB.insF
  GroupIso.Classical.P6bPrCubB.insF_zero GroupIso.Classical.P6bPrCubB.insF_one
  GroupIso.Classical.P6bPrCubB.insF_two GroupIso.Classical.P6bPrCubB.insF_eq_zero
  GroupIso.Classical.P6bPrCubB.rr GroupIso.Classical.P6bPrCubB.SpEta
  GroupIso.Classical.P6bPrCubB.sp_irr GroupIso.Classical.P6bPrCubB.sp_setup
  GroupIso.Classical.P6bPrCubB.insF_equivariant GroupIso.Classical.P6bPrCubB.insF_mem
  GroupIso.Classical.P6bPrCubB.pairingSub_eq_range GroupIso.Classical.P6bPrCubB.fsum_insF_injective
  GroupIso.Classical.P6bPrCubB.exists_hyp_pair GroupIso.Classical.P6bPrCubB.matOf_matInv
  GroupIso.Classical.P6bPrCubB.sp_inv_exists GroupIso.Classical.P6bPrCubB.sp_coh_injective_aux
  GroupIso.Classical.P6bPrCubB.sp_h1_surj_aux

end GroupIso.Verification
