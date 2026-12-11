import GroupIso.Classical.F3ReprRed.TensorI
import GroupIso.Classical.F3ReprRed.SqFull
import GroupIso.Classical.F3ReprRed.Full
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 3, key `ReprRed`: `family:representation-reduction`
(`family:representation-reduction`). Clause (i) for `p = 2` (the tensor quotient presentation of `I`,
`family:representation-reduction`) and clause (iii) (`family:representation-reduction`, `family:binary-target-models`): the containing full
classical groups act on the binary target model, preserving numerator, denominators and scalar
relations (`family:representation-reduction`). Helpers are in `Classical/F3ReprRed/`.
-/

namespace GroupIso.Verification

-- `F3ReprRed/TensorI`: clause (i) for `p = 2`.
#assert_proved GroupIso.F3ReprRed.tensorQuotPres_powQ GroupIso.F3ReprRed.twoAlg_exists
  GroupIso.Classical.family_representation_reduction_presI

-- `F3ReprRed/SqFull`: the containing full classical groups on the square summands.
#assert_proved GroupIso.Classical.ClForm.full_le_fullPolar
  GroupIso.Classical.ClForm.derived_le_fullPolar
  GroupIso.F3ReprRed.sqX_conj GroupIso.F3ReprRed.altSub_conj GroupIso.F3ReprRed.omega_conj
  GroupIso.F3ReprRed.ell_conj GroupIso.F3ReprRed.sqNum_conj GroupIso.F3ReprRed.sqDen_conj_TA
  GroupIso.F3ReprRed.sqDen_conj GroupIso.F3ReprRed.inv_form_conj GroupIso.F3ReprRed.cent_twist
  GroupIso.F3ReprRed.tdM_form GroupIso.F3ReprRed.twisted_form_full
  GroupIso.F3ReprRed.sqFullAct_nat GroupIso.F3ReprRed.sqFullAct_mul
  GroupIso.F3ReprRed.sq_form_fullPolar GroupIso.F3ReprRed.sqSummand_full_preserves
  GroupIso.F3ReprRed.sqSummand_full_preserves'

-- `F3ReprRed/FullFp`, `Dual`, `Transport`, `Summand`, `Model`, `Full`: clause (iii).
#assert_proved GroupIso.F3ReprRed.facGrp_le_fullFp GroupIso.F3ReprRed.two_le_d
  GroupIso.F3ReprRed.inv_sub_eq GroupIso.F3ReprRed.fixed_zero GroupIso.F3ReprRed.exists_single
  GroupIso.F3ReprRed.bilin_full GroupIso.F3ReprRed.hom_full GroupIso.F3ReprRed.exists_dualCoord
  GroupIso.F3ReprRed.transport_spec GroupIso.F3ReprRed.transport_nat
  GroupIso.F3ReprRed.transport_mul GroupIso.F3ReprRed.fixed_left_zero
  GroupIso.F3ReprRed.fixed_full GroupIso.F3ReprRed.transport_inv GroupIso.F3ReprRed.form_full
  GroupIso.F3ReprRed.sigma_full GroupIso.F3ReprRed.sideMat_nat GroupIso.F3ReprRed.side_fixed
  GroupIso.F3ReprRed.side_form GroupIso.F3ReprRed.sum_preserves GroupIso.F3ReprRed.sideMat_mul
  GroupIso.F3ReprRed.fullActOK_of_spec GroupIso.Classical.family_representation_reduction_full

-- `F3ReprRed/FormsK`, `Ident`: the transported full (polar) classical groups lie in `FullFp`.
#assert_proved GroupIso.F3ReprRed.dual_zero_sl GroupIso.F3ReprRed.dual_full_form
  GroupIso.F3ReprRed.trace_pair_inj GroupIso.F3ReprRed.exists_trace_pair
  GroupIso.F3ReprRed.pair_full GroupIso.F3ReprRed.fullPolar_le_fullFp

end GroupIso.Verification
