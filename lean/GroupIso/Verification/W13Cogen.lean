import GroupIso.Classical.Alg.Cogen.W9.EnvAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `Cogen`: the characteristic-two target model for shapes with a
same-factor component (`family:combined-characteristic-two-action`, `family:representation-reduction`).

* `GroupIso.W11Cogen.twoEnvCover_alg_same` is proved (`Classical/Alg/Cogen/W13/`) from the
  remaining algorithmic sub-step `GroupIso.W13Cogen.blockEnvCover_alg`, the same computation when
  every component is single-factor (nonempty, all factors of one index), with maps that also kill
  the fixed vectors of `D(A_ρ)` (`W12Cogen.EnvCover0`). The shape is split into the single-factor
  components and the rest (the trivial line and the products of two distinct factors); the rest
  uses the products of distinct factors with their identity maps (`family:representation-reduction`), which
  have no nonzero fixed vector; the two parts are separated by the augmentation ideal (`family:binary-images`) and the maps glue (`family:representation-reduction`).
* The helpers of wave 12 (`Classical/Alg/Cogen/W12/`: gluing along a partition of the shape,
  separation in the group algebra, killers of natural modules, separation of the block of a
  factor) are now on the path of `headline` and are audited here.
* Hence `W9Cogen.twoEnvCover_alg_sq`, `W9Cogen.twoEnvCover_alg` and the characteristic-two
  cogenerator rest on `W13Cogen.blockEnvCover_alg` instead of `W11Cogen.twoEnvCover_alg_same`.
  No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W12Cogen in
-- `Cogen/W12/Glue`: gluing maps from the duals of enveloping algebras along a partition.
#assert_proved envCover_of_envCover0 res_block Blk.block Blk.resL_mul Blk.resL_envOf Blk.resL_one
  Blk.resL_surj Blk.dualInc_equivariant exists_dual_split sepE_symm fixed_of_dualInc_eq
  isPerfect_grp fixed_of_fixed envCover0_glue

open GroupIso.W12Cogen in
-- `Cogen/W12/SepAlg`, `SepNat`, `SepBlock`: separation by the augmentation ideal.
#assert_proved act_shape_sub_one act_shape_zero res_actM toLin'_actM_mem sepE_of_matSep
  exists_onlyB two_le_d compDisjoint_top_of_simple kerType_nontrivial exists_killer compRep_congr
  compRep_eq_one actM_eq_aug actM_cross_zero blockB_iff matSep_block

open GroupIso.W13Cogen in
-- `Cogen/W13/BlkSep`, `BlkRest`, `BlkPoly`: the single-factor components and the rest.
#assert_proved blkB_iff blkB_eq_false_iff idx_eq_of_blkB blockB_eq_false_of_blkB subInst_valid
  exists_sepElem matSep_blocks exists_blks actM_mulVec_fixed cross_fixed_zero envCover0_cross
  envCover0_rest twoEnvCover_of_block blkT_polyTime blkInstT_polyTime equivTuple_blkInst
  blkPair_polyTime blkAlg_polyTime

-- `twoEnvCover_alg_same`, reduced to the single-factor components.
#assert_proved_modulo GroupIso.W11Cogen.twoEnvCover_alg_same [GroupIso.W13Cogen.blockEnvCover_alg]
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg [GroupIso.W13Cogen.blockEnvCover_alg]

end GroupIso.Verification
