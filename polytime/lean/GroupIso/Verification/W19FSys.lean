import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.FSys
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `FSys`: the compatible field-value maps of the balanced one-pair
pattern of Step G7 (`tensor:compatible-field-quotients`, `tensor:putting-field-values-one-field`, applied to the
operators of `tensor:balanced-pairing-contractions`, as used in `tensor:affine-reduction`), in `GroupIso/ThreeTensor/TTI2/Deep/W19FSys/`:

* `Alg.lean`: the generic list algorithm `fsGen` on instances `FSIn` (prime, size, number of unit
  vectors, budget, threshold, listed basis of `𝔽`, listed operators of the unit vectors of the two
  tensors): the algorithm of `W18FMaps.fsAlg` with the operators read from lists;
* `Data.lean`, `Spec.lean`: its correctness `fsGen_spec` under the hypotheses `FdHyp` and `OpHyp`
  (the proofs of `W18FMaps.Data`, `Test` and `Main` for listed operators);
* `Poly.lean`: polynomial time (`fsGen_polyTime`);
* `G7.lean`: the instance at a call of Step G7 (`g7In`), the enumeration of the images of `𝕂`
  (`esL`, `esL_spec`), the algorithm `fsG7` with `fsG7_polyTime`, the hypotheses at a call
  (`g7_FdHyp`, `g7_OpHyp`, `tAlg_eq_bAlg`, `allPass_of_tupB`) and `fsI_spec`.

`W18Bal.g7_field_sys` is fully proved. No new cited axiom (`Cited.ron90_quotient` was already on
the path of `headline`).
-/

namespace GroupIso.Verification

#assert_proved GroupIso.W18Bal.g7_field_sys

open GroupIso.W19FSys in
#assert_proved dec_nil OpHyp.zero FdHyp.mem_iff FdHyp.bF_mem FdHyp.need_pos gfI_valid gjF_spec
  gF_data gbX_E gbX_valid gS_data gFd_hom_ext gtest_spec gpolys_length gpolys_zero gpolys_x1
  gpolys_y1 gpolys_x2 gpolys_y2 sing_h0 sing_h1 pair_h0 pair_h1 ggX_cases_of gkData_spec
  geps_spec ggreedy_succ length_ggreedyFold ggreedy_spec glin_eq_sum fsGen_spec
  tup_polyTime pp_polyTime pn_polyTime pd0_polyTime pbudget_polyTime pneed_polyTime pbF_polyTime
  pox_polyTime poy_polyTime fsIn_polyTime' gbX_polyTime gqX_polyTime gqF_polyTime gjX_polyTime
  ggX_polyTime gjF_polyTime gpolys_polyTime gkData_polyTime gkPoly_polyTime grootL_polyTime
  gepsE_polyTime gvalE_polyTime gextOK_polyTime gcandY_polyTime gcandX_polyTime gpairOK_polyTime
  gstep_polyTime length_encFElt_gvalE length_encFElt_ggreedy_new ggreedy_polyTime fsGen_polyTime
  fsG7_eq tupA_eq g7In_polyTime fsI_polyTime fsG7_polyTime ringHom_zmod_smul' esL_spec
  tAlg_eq_bAlg comm_isField g7_E g7_FdHyp g7_OpHyp allPass_of_tupB fsI_spec

end GroupIso.Verification
