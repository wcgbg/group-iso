import GroupIso.MatrixGroup.LC.Steps
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, key `Coords`: `GroupIso.MatrixGroup.LC.classical_coords`
(natural coordinates of a classical local component, `matrix:local-structural-input-its-construction`, `thm:large-component`), proved in
`MatrixGroup/LC/Coords*.lean` with the cited `sims71_order` (no CFSG). The recognition uses an
order test (`p^{n+2}` divides the order of the group on the `n`-dimensional constituent) in
place of the generation of candidate classical groups, and the classical-group facts it needs
(the endomorphism field, transport, Witt index, a large unipotent subgroup) are proved without
citation. -/

namespace GroupIso.Verification

-- The target.
#assert_proved GroupIso.MatrixGroup.LC.classical_coords

-- The algorithm (`LC/CoordsAlg.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.powVec GroupIso.MatrixGroup.W3Coords.orb
  GroupIso.MatrixGroup.W3Coords.thOf GroupIso.MatrixGroup.W3Coords.isPrim
  GroupIso.MatrixGroup.W3Coords.primElt GroupIso.MatrixGroup.W3Coords.polyCoeffs
  GroupIso.MatrixGroup.W3Coords.polyOf GroupIso.MatrixGroup.W3Coords.kStep
  GroupIso.MatrixGroup.W3Coords.kBasis GroupIso.MatrixGroup.W3Coords.unitCoords
  GroupIso.MatrixGroup.W3Coords.xiOf GroupIso.MatrixGroup.W3Coords.natCoords
  GroupIso.MatrixGroup.W3Coords.permOf GroupIso.MatrixGroup.W3Coords.isClassicalTest
  GroupIso.MatrixGroup.W3Coords.coordsOf GroupIso.MatrixGroup.W3Coords.coordAlg

-- Its polynomial-time certificate (`LC/CoordsPolyTime.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.vecBound GroupIso.MatrixGroup.W3Coords.dotRow_lt_max
  GroupIso.MatrixGroup.W3Coords.length_mulVecF_le GroupIso.MatrixGroup.W3Coords.length_unitVec_le
  GroupIso.MatrixGroup.W3Coords.length_powVec_le GroupIso.MatrixGroup.W3Coords.powVec_polyTime
  GroupIso.MatrixGroup.W3Coords.powVec_polyTime' GroupIso.MatrixGroup.W3Coords.orb_polyTime
  GroupIso.MatrixGroup.W3Coords.orb_polyTime' GroupIso.MatrixGroup.W3Coords.fpRank_polyTime'
  GroupIso.MatrixGroup.W3Coords.fpSolve_polyTime' GroupIso.MatrixGroup.W3Coords.fpMemSpan_polyTime'
  GroupIso.MatrixGroup.W3Coords.thOf_polyTime GroupIso.MatrixGroup.W3Coords.isPrim_polyTime
  GroupIso.MatrixGroup.W3Coords.primElt_polyTime GroupIso.MatrixGroup.W3Coords.polyCoeffs_polyTime
  GroupIso.MatrixGroup.W3Coords.polyOf_polyTime GroupIso.MatrixGroup.W3Coords.length_orb_unit_le
  GroupIso.MatrixGroup.W3Coords.kStep_polyTime GroupIso.MatrixGroup.W3Coords.kBasis_polyTime
  GroupIso.MatrixGroup.W3Coords.unitCoords_polyTime GroupIso.MatrixGroup.W3Coords.xiOf_polyTime
  GroupIso.MatrixGroup.W3Coords.natCoords_polyTime GroupIso.MatrixGroup.W3Coords.permOf_polyTime
  GroupIso.MatrixGroup.W3Coords.isClassicalTest_polyTime
  GroupIso.MatrixGroup.W3Coords.coordsOf_polyTime GroupIso.MatrixGroup.W3Coords.coordAlg_polyTime

-- Facts about the classical groups (`LC/CoordsMath.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.classical_witt
  GroupIso.MatrixGroup.W3Coords.classical_transport
  GroupIso.MatrixGroup.W3Coords.classical_fp_centralizer
  GroupIso.MatrixGroup.W3Coords.classical_card_dvd GroupIso.MatrixGroup.W3Coords.alt_card_not_dvd

-- A large elementary abelian `p`-subgroup (`LC/CoordsCard.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.card_dvd_of_embedding
  GroupIso.MatrixGroup.W3Coords.card_dvd_of_family GroupIso.MatrixGroup.W3Coords.card_dvd_sl
  GroupIso.MatrixGroup.W3Coords.card_dvd_sp GroupIso.MatrixGroup.W3Coords.card_dvd_su
  GroupIso.MatrixGroup.W3Coords.card_dvd_omega

-- Transport along a semilinear change of coordinates (`LC/CoordsTransport.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.transE GroupIso.MatrixGroup.W3Coords.transE_toMonoidHom
  GroupIso.MatrixGroup.W3Coords.transE_symm_val GroupIso.MatrixGroup.W3Coords.map_inj_iff
  GroupIso.MatrixGroup.W3Coords.map_symm_map GroupIso.MatrixGroup.W3Coords.congr_ident
  GroupIso.MatrixGroup.W3Coords.isUnit_congr_det GroupIso.MatrixGroup.W3Coords.congr_cancel
  GroupIso.MatrixGroup.W3Coords.mem_map_transE GroupIso.MatrixGroup.W3Coords.det_map_symm
  GroupIso.MatrixGroup.W3Coords.det_conj GroupIso.MatrixGroup.W3Coords.det_transE_symm
  GroupIso.MatrixGroup.W3Coords.congr_transport GroupIso.MatrixGroup.W3Coords.map_ringHom_id
  GroupIso.MatrixGroup.W3Coords.isUnit_congr_det_id GroupIso.MatrixGroup.W3Coords.dot_congr
  GroupIso.MatrixGroup.W3Coords.diag_eq_dot GroupIso.MatrixGroup.W3Coords.map_det_isUnit
  GroupIso.MatrixGroup.W3Coords.quadForm_map GroupIso.MatrixGroup.W3Coords.map_mulVec_symm
  GroupIso.MatrixGroup.W3Coords.orthSub_map GroupIso.MatrixGroup.W3Coords.transport_classical

-- The endomorphism field of a natural module (`LC/CoordsCent.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.homSub GroupIso.MatrixGroup.W3Coords.mem_homSub_of_root
  GroupIso.MatrixGroup.W3Coords.root_of_unipotent GroupIso.MatrixGroup.W3Coords.mem_homSub_of_transv
  GroupIso.MatrixGroup.W3Coords.mem_homSub_of_shear GroupIso.MatrixGroup.W3Coords.homSub_eq_top
  GroupIso.MatrixGroup.W3Coords.kLin GroupIso.MatrixGroup.W3Coords.scalar_of_homSub
  GroupIso.MatrixGroup.W3Coords.homSub_sl GroupIso.MatrixGroup.W3Coords.homSub_sp
  GroupIso.MatrixGroup.W3Coords.homSub_omega GroupIso.MatrixGroup.W3Coords.cv_indep₂
  GroupIso.MatrixGroup.W3Coords.homSub_su

-- Decoding, the commutant, the primitive element and the minimal polynomial (`LC/CoordsLin.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.decVec_unitVec'
  GroupIso.MatrixGroup.W3Coords.decVec_powVec GroupIso.MatrixGroup.W3Coords.length_orb
  GroupIso.MatrixGroup.W3Coords.getD_orb GroupIso.MatrixGroup.W3Coords.decVec_orb
  GroupIso.MatrixGroup.W3Coords.decMat_thOf GroupIso.MatrixGroup.W3Coords.smulL
  GroupIso.MatrixGroup.W3Coords.scalM GroupIso.MatrixGroup.W3Coords.scalM_mulVec
  GroupIso.MatrixGroup.W3Coords.e_scalM_mulVec GroupIso.MatrixGroup.W3Coords.mat_ext_mulVec'
  GroupIso.MatrixGroup.W3Coords.scalM_eq_of GroupIso.MatrixGroup.W3Coords.scalM_mul
  GroupIso.MatrixGroup.W3Coords.scalM_one GroupIso.MatrixGroup.W3Coords.scalM_pow
  GroupIso.MatrixGroup.W3Coords.scalM_add GroupIso.MatrixGroup.W3Coords.scalM_smul
  GroupIso.MatrixGroup.W3Coords.scalLin GroupIso.MatrixGroup.W3Coords.scalM_injective
  GroupIso.MatrixGroup.W3Coords.comm_iff_scalar GroupIso.MatrixGroup.W3Coords.commB
  GroupIso.MatrixGroup.W3Coords.commM GroupIso.MatrixGroup.W3Coords.mem_span_commM
  GroupIso.MatrixGroup.W3Coords.commM_indep GroupIso.MatrixGroup.W3Coords.decMat_thOf_mem
  GroupIso.MatrixGroup.W3Coords.NatHyp GroupIso.MatrixGroup.W3Coords.NatHyp.n_eq
  GroupIso.MatrixGroup.W3Coords.NatHyp.n_pos GroupIso.MatrixGroup.W3Coords.NatHyp.span_eq
  GroupIso.MatrixGroup.W3Coords.NatHyp.commB_length GroupIso.MatrixGroup.W3Coords.NatHyp.exists_scal
  GroupIso.MatrixGroup.W3Coords.decMat_colsMatR_apply
  GroupIso.MatrixGroup.W3Coords.decVec_powVec_scal GroupIso.MatrixGroup.W3Coords.orbL
  GroupIso.MatrixGroup.W3Coords.orbL_apply GroupIso.MatrixGroup.W3Coords.orbL_injective
  GroupIso.MatrixGroup.W3Coords.NatHyp.isPrim_iff GroupIso.MatrixGroup.W3Coords.exists_pow_indep
  GroupIso.MatrixGroup.W3Coords.NatHyp.primElt_spec GroupIso.MatrixGroup.W3Coords.toPoly_append_one
  GroupIso.MatrixGroup.W3Coords.cast_neg_mod GroupIso.MatrixGroup.W3Coords.toPoly_polyOf
  GroupIso.MatrixGroup.W3Coords.toPoly_polyOf_monic
  GroupIso.MatrixGroup.W3Coords.toPoly_polyOf_natDegree
  GroupIso.MatrixGroup.W3Coords.NatHyp.polyCoeffs_spec
  GroupIso.MatrixGroup.W3Coords.NatHyp.polyOf_spec

-- The greedy basis (`LC/CoordsBasis.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.KInv GroupIso.MatrixGroup.W3Coords.span_eq_comap
  GroupIso.MatrixGroup.W3Coords.spanVecs_mono_append GroupIso.MatrixGroup.W3Coords.kStep_inv
  GroupIso.MatrixGroup.W3Coords.kBasis_inv

-- The coordinate matrix (`LC/CoordsXi.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.kBasis_final
  GroupIso.MatrixGroup.W3Coords.isUnit_colsMatR GroupIso.MatrixGroup.W3Coords.sum_range_mul_split
  GroupIso.MatrixGroup.W3Coords.unitCoords_spec GroupIso.MatrixGroup.W3Coords.colsMatR_mulVec_eq
  GroupIso.MatrixGroup.W3Coords.tau_dec GroupIso.MatrixGroup.W3Coords.xi_col
  GroupIso.MatrixGroup.W3Coords.xi_key

-- Correctness of the natural coordinates (`LC/CoordsNat.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.isClassicalMatrixGroup_a₀
  GroupIso.MatrixGroup.W3Coords.NatHyp.natCoords_spec

-- The order of the group on the constituent (`LC/CoordsGroup.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.genL GroupIso.MatrixGroup.W3Coords.permOf_spec
  GroupIso.MatrixGroup.W3Coords.psiHom GroupIso.MatrixGroup.W3Coords.psiHom_val
  GroupIso.MatrixGroup.W3Coords.psiHom_eq_one_iff GroupIso.MatrixGroup.W3Coords.card_genL_eq

-- Correctness of the algorithm (`LC/CoordsMain.lean`).
#assert_proved GroupIso.MatrixGroup.W3Coords.blockMat_eq
  GroupIso.MatrixGroup.W3Coords.fullyDeleted_le
  GroupIso.MatrixGroup.W3Coords.top_eq_closure_preimage GroupIso.MatrixGroup.W3Coords.coordsOf_spec
  GroupIso.MatrixGroup.W3Coords.coordAlg_spec GroupIso.MatrixGroup.W3Coords.coords_exists

end GroupIso.Verification
