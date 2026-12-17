import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4, key `Cogen`: step 1 of `family:representation-reduction`
(`family:representation-reduction`), the explicit injective cogenerator. The field data of the factors (defining
fields, natural and dual coordinates, `matrix:local-structural-input-its-construction`, used at `family:representation-reduction` and `family:representation-reduction`) are
computed and proved correct in `Classical/Alg/Cogen/W4/` (`W4Cogen.fieldData_alg`, no cited axiom).
`W3Cogen.reprRed_oddModel_alg` and `W3Cogen.reprRed_twoModel_alg` are reduced to the constructions
given these field data (`W3Cogen.oddModel_of_fieldData` and `W3Cogen.twoModel_of_fieldData`).
-/

namespace GroupIso.Verification

-- `Cogen/W4/FieldAlg`: the algorithm and its specification.
#assert_proved GroupIso.W4Cogen.facMats GroupIso.W4Cogen.trElt GroupIso.W4Cogen.trMat
  GroupIso.W4Cogen.dualCoord GroupIso.W4Cogen.fieldOf GroupIso.W4Cogen.fieldData
  GroupIso.W4Cogen.FieldDataOK

-- `Cogen/W4/FieldComm`: the commutant, the primitive element and the minimal polynomial.
#assert_proved GroupIso.W4Cogen.fp_centralizer64 GroupIso.W4Cogen.comm_iff_scalar64
  GroupIso.W4Cogen.CHyp.n_eq GroupIso.W4Cogen.CHyp.n_pos GroupIso.W4Cogen.CHyp.span_eq
  GroupIso.W4Cogen.CHyp.commB_length GroupIso.W4Cogen.CHyp.exists_scal
  GroupIso.W4Cogen.CHyp.decVec_powVec_scal GroupIso.W4Cogen.CHyp.orbL
  GroupIso.W4Cogen.CHyp.orbL_apply GroupIso.W4Cogen.CHyp.orbL_injective
  GroupIso.W4Cogen.CHyp.isPrim_iff GroupIso.W4Cogen.CHyp.primElt_spec
  GroupIso.W4Cogen.CHyp.polyCoeffs_spec GroupIso.W4Cogen.CHyp.polyOf_spec

-- `Cogen/W4/FieldCoord`: natural coordinates and the key relation.
#assert_proved GroupIso.W4Cogen.fieldOf_eq GroupIso.W4Cogen.deg_polyOf
  GroupIso.W4Cogen.natCast_val_K GroupIso.W4Cogen.presCoord_eq_coordMap GroupIso.W4Cogen.CHyp.key
  GroupIso.W4Cogen.presCoord_apply_alg GroupIso.W4Cogen.presLin GroupIso.W4Cogen.presLin_apply
  GroupIso.W4Cogen.coeff_unique GroupIso.W4Cogen.presCoord_bijective
  GroupIso.W4Cogen.presCoord_theta

-- `Cogen/W4/FieldRep`: the action in natural coordinates.
#assert_proved GroupIso.W4Cogen.CoordOK.equiv GroupIso.W4Cogen.CoordOK.equiv_apply
  GroupIso.W4Cogen.CoordOK.apply_symm GroupIso.W4Cogen.CoordOK.conj
  GroupIso.W4Cogen.CoordOK.conj_apply GroupIso.W4Cogen.CoordOK.conj_smul
  GroupIso.W4Cogen.CoordOK.linMat GroupIso.W4Cogen.CoordOK.linMat_mulVec'
  GroupIso.W4Cogen.CoordOK.linMat_mulVec GroupIso.W4Cogen.CoordOK.linMat_eq
  GroupIso.W4Cogen.CoordOK.coordRep GroupIso.W4Cogen.CoordOK.coordRep_mulVec

-- `Cogen/W4/FieldInst`: the natural coordinates of a factor of an instance.
#assert_proved GroupIso.W4Cogen.natGL_apply GroupIso.W4Cogen.exists_grp_of_mem_facMats
  GroupIso.W4Cogen.comm_facMats_iff GroupIso.W4Cogen.witness_chyp
  GroupIso.W4Cogen.pow_d_le_budget GroupIso.W4Cogen.witness_key GroupIso.W4Cogen.field_valid
  GroupIso.W4Cogen.coordOK GroupIso.W4Cogen.theta_comm GroupIso.W4Cogen.natRep
  GroupIso.W4Cogen.natRep_mulVec GroupIso.W4Cogen.basicOK_nat GroupIso.W4Cogen.isBasicRep_nat

-- `Cogen/W4/FieldTrace`: dual coordinates through the trace form.
#assert_proved GroupIso.W4Cogen.foldl_mod_cast GroupIso.W4Cogen.list_sum_map_range
  GroupIso.W4Cogen.trElt_eq GroupIso.W4Cogen.decMat_trMat GroupIso.W4Cogen.trMat_symm
  GroupIso.W4Cogen.isUnit_trMat GroupIso.W4Cogen.trace_mul_coords GroupIso.W4Cogen.blk_dotProduct
  GroupIso.W4Cogen.colsMatR_mul_unitCoords GroupIso.W4Cogen.decMat_transpose_eq_colsMatR
  GroupIso.W4Cogen.trace_pairing GroupIso.W4Cogen.trace_sep GroupIso.W4Cogen.dual_bijective
  GroupIso.W4Cogen.dual_mulVec

-- `Cogen/W4/FieldSpec`, `FieldPolyTime`, `FieldMain`: correctness, polynomial time, the step.
#assert_proved GroupIso.W4Cogen.basicOK_dual GroupIso.W4Cogen.fieldData_ok
  GroupIso.W4Cogen.red_polyTime'' GroupIso.W4Cogen.trEltT_polyTime
  GroupIso.W4Cogen.trElt_polyTime' GroupIso.W4Cogen.primElt_polyTime'
  GroupIso.W4Cogen.polyOf_polyTime' GroupIso.W4Cogen.kBasis_polyTime'
  GroupIso.W4Cogen.unitCoords_polyTime' GroupIso.W4Cogen.trMat_polyTime
  GroupIso.W4Cogen.trMat_polyTime' GroupIso.W4Cogen.fieldOf_polyTime
  GroupIso.W4Cogen.fieldOf_polyTime' GroupIso.W4Cogen.fieldDataT
  GroupIso.W4Cogen.fieldDataT_polyTime GroupIso.W4Cogen.fieldData_polyTime
  GroupIso.W4Cogen.fieldData_alg

-- The two constructions of step 1, reduced to the constructions given the field data.
#assert_proved_modulo GroupIso.Classical.W3Cogen.reprRed_oddModel_alg
  [GroupIso.Classical.W3Cogen.oddModel_of_fieldData]
#assert_proved_modulo GroupIso.Classical.W3Cogen.reprRed_twoModel_alg
  [GroupIso.Classical.W3Cogen.twoModel_of_fieldData]

end GroupIso.Verification
