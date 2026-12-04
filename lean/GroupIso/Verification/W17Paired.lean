import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.Scalar
import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.Covar
import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.GL
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Paired`:

* `GroupIso.W16Pair.paired_alt` handles the patterns with at least two pairs of
  `tensor:affine-reduction`. The algorithm starts in
  `TTI2/Deep/W18Paired/Main.lean` and the mixed general-linear case is in `TTI2/Deep/W21PGL/`.
* Proved, with no axiom beyond the core ones: the mathematical core of
  `tensor:projected-pairing-contractions` (statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`) for the self-dual pattern (marks and projections of `tensor:removing-pairing-terms-from-marked-contractions`) and its
  mixed general-linear version (`tensor:G7-proof`), and of `tensor:scalar-pairing-extraction`
  (`tensor:scalar-pairing-extraction`, proof of `tensor:constructing-extraction-map-when-quotient-fields-are-scalar`): uniqueness, compatibility and translation law of the
  scalar quotients, and their covariance under conjugation by semilinear similitudes
  (`TTI2/Deep/W17Paired/{Shift,Rank,Values,Marks,Core,GL,Scalar,Covar}.lean`). The algorithms in `W19Paired` and `W21PGL`
  compute the corresponding observations and field values.
-/

namespace GroupIso.Verification

open GroupIso.W17Paired in
-- `Deep/W17Paired/Shift`: `(tensor:g7-projected-shift)` and the invariance of the algebras.
#assert_proved projected_shift adjoin_eq_of_shift scalarOp_comp_mem markAlg_shift_eq

open GroupIso.W17Paired in
-- `Deep/W17Paired/Rank`: compression errors and field images of low-rank elements.
#assert_proved finrank_range_add_le finrank_range_sub_le finrank_range_comp_le_left
  finrank_range_comp_le_right range_one_sub_le_ker finrank_range_sub_compress mem_annOf_mul
  injOn_annOf finrank_annOf_le_of_ne_zero fieldQuot_eq_zero_of_finrank_lt fieldQuot_eq_one_of_idem

open GroupIso.W17Paired in
-- `Deep/W17Paired/Values`: the field-value maps and their shift.
#assert_proved cD_mem proj_mem scalarOp_mem finrank_range_sub_cD QuotData.img_mono
  QuotData.img_add QuotData.img_mul QuotData.img_sub QuotData.img_eq_zero
  QuotData.img_eq_one_of_idem singleton_sub card_singleton_le val_eq_img val_eq_zero_of_pt
  fieldValue_zero val_eq_of_pt_eq val_add val_neg fieldValue_pt fieldValue_add
  projected_pairing_values img_proj_eq_one img_scalarOp cD_shift_mem projected_value_shift

open GroupIso.W17Paired in
-- `Deep/W17Paired/Marks`: the marks and projections of the self-dual pattern.
#assert_proved ReflForm.zero_left markProj_one markProj_two b_markProj_x b_markProj_y
  sub_markProj_mem b_left_markE b_right_markE b_markProj_left b_markE_markProj b_markProj_markE
  markProj_idem ker_markProj_le markProj_adjoint exists_mark finrank_ker_markProj_le

open GroupIso.W17Paired in
-- `Deep/W17Paired/Core`: `tensor:projected-pairing-contractions`, self-dual pattern.
#assert_proved sdProj_idem sdProj_ker sd_projected_shift sd_algebras_eq sd_values sd_proj_one
  sd_value_shift tensor_projected_pairing_contractions_core

open GroupIso.W17Paired in
-- `Deep/W17Paired/GL`: the mixed general-linear pattern.
#assert_proved glProjF_apply glProjF_pt glProj_idem glProj_ker gl_projected_shift gl_algebras_eq
  exists_glMark gl_values gl_value_shift

open GroupIso.W17Paired in
-- `Deep/W17Paired/Scalar`: scalar quotients (`tensor:scalar-pairing-extraction`).
#assert_proved ScalarQuot.surj scalarQuot_unique scalarQuot_restrict scalarOp_mem'
  iota_scalarQuotData scalarTest_of_le sd_scalar_test_iff sd_scalar_extraction

open GroupIso.W17Paired in
-- `Deep/W17Paired/Covar`: covariance of the scalar quotients.
#assert_proved conjG_apply conj_mem_conjAlg scalarQuot_conj scalarQuot_conj_unique
  contraction_conj markAlg_conj value_conj

end GroupIso.Verification
