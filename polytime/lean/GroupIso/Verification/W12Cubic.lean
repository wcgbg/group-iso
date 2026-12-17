import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 12, key `Cubic`: the sub-step `GroupIso.W11Deep.g6_cubic` of
`tensor:algorithm` (`H¹(D, Z/J(Z)) = 0` and `(Z/J(Z))^D = 0` on the calls reaching Step G6;
`tensor:cubic-cohomology`, applied at `tensor:change-origin-h`) is proved
(`GroupIso/ThreeTensor/TTI2/Deep/G6/W12Cubic/`) from the elementary sub-step
`GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`: the selected classical product `D` of
`thm:large-component`(3) for the joint action is the image of the cover of a valid explicit central
product of classical groups in the stable range, acting on each argument as a natural or dual
module of one factor through an additive isomorphism):

* `FpH0.lean`: the fixed-space assertion `(T/J(T))^D = 0` of `tensor:cubic-cohomology` after
  prime-field descent, for the cover of an explicit central product (`fp_cubic_h0`, `tensor:cubic-cohomology`), as `GroupIso.W5Cubic.fp_cubic_h1` gives `H¹`;
* `Coord.lean`: `Z` and `J(Z)` as the Mathlib cubic module of the preimage `D̂` of `D` and its
  pairing submodule (`mem_jSpan_iff`, `tensor:pairing-map-its-parameters`);
* `Glue.lean`: the inflation from the cover (`g6_glue`, `tensor:cubic-cohomology`, `tensor:change-origin-h`).

The natural action of the cover and `factor_field` moved unchanged from
`ThreeTensor/Alg3/W5Cubic/Slot.lean` to `SlotBase.lean`, so that `FpStep.lean` is below the
3-tensor algorithm in the import order (their audit lines in `Verification/W5Cubic.lean` are
unchanged).
-/

namespace GroupIso.Verification

open GroupIso.W12Cubic in
-- `G6/W12Cubic/FpH0.lean`: `(T/J(T))^D = 0` after prime-field descent.
#assert_proved lonely₁_h0 lonely₂_h0 lonely₃_h0 h0_descent comp_cubic_h0 fp_cubic_h0_one
  fp_cubic_h0

open GroupIso.W12Cubic in
-- `G6/W12Cubic/Coord.lean`: coordinates of `Z` and of `J(Z)`.
#assert_proved vmat vmat_apply vmat_kron kron_fix_iff Ψ0 cE_Ψ0 Ψ0_shapeMat Ψ0_ins0 Ψ0_ins1
  Ψ0_ins2 Dh mem_Dh mem_bSp_iff_Dh eT ΨI ΨI_root ΨI_L ΨI_insV0 ΨI_insV1 ΨI_insV2 Mh
  mem_invSub_Mh bMats span_bMats map_jSpan mem_jSpan_iff

open GroupIso.W12Cubic in
-- `G6/W12Cubic/Glue.lean`: the inflation from the cover.
#assert_proved cMat cMat_mulVec g6_glue

-- The cohomology of the cubic quotient on the calls reaching Step G6, from `g6_cover`.
#assert_proved_modulo GroupIso.W11Deep.g6_cubic [GroupIso.W11Deep.g6_cover]
#assert_proved_modulo GroupIso.W11Deep.g6_solvable [GroupIso.W11Deep.g6_cover]

-- `deep_steps_g8` and `tensor_deep`, with `g6_cubic` replaced by `g6_cover`.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g8
  [GroupIso.W11Deep.g2_exit, GroupIso.W11Deep.g6_cover, GroupIso.ThreeTensor.W3Deep.g7_steps]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.W11Deep.g2_exit, GroupIso.W11Deep.g6_cover, GroupIso.ThreeTensor.W3Deep.g7_steps]

end GroupIso.Verification
