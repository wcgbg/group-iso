import GroupIso.Deg2.R2.ConvMain
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key `Convert`: the two sub-steps of the conversion of step R2
(Appendix `rewrite:conversion`) left by wave 3.

* `conv_layers` (`rewrite:step-evaluate`, `transport:separate-actions-current-factors`): the layer of a converted factor and its blocks,
  computed by `GroupIso.W4Convert.layCore` (`Deg2/R2/ConvLayerAlg.lean`, correctness in
  `ConvLayerSpec.lean`) by linear algebra over `F_p`.
* `conv_altPres` (case (iii), `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, with `thm:alternating-dominant-actions` item 2,
  `thm:alternating-dominant-actions`, and the axis argument of `thm:alternating-dominant-actions`): the auxiliary permutation
  module of an alternating factor, computed by `GroupIso.W4Convert.altCore`
  (`Deg2/R2/ConvAltAlg.lean`); its correctness `altOf_correct` (`ConvAltSpec.lean`) rests on the
  homomorphism from the group of a call to its joint matrix image (`ConvAltJoint.lean`), the
  linear algebra of the presentation (`ConvAltTens.lean`, `ConvAltDec.lean`, `ConvAltLin.lean`)
  and the group action on it (`ConvAltAxis.lean`, `ConvAltGrp.lean`).

Hence the conversion `GroupIso.Deg2.R2.convert` is proved. No cited axiom is used beyond those
already used by `convert` through the proved parts of wave 3. -/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Deg2.W3Convert.conv_layers GroupIso.Deg2.W3Convert.conv_altPres

-- The conversion, now proved in full.
#assert_proved GroupIso.Deg2.R2.convert GroupIso.Deg2.W3Convert.conv_present
  GroupIso.Deg2.W3Convert.conv_presentations

-- The layer of a converted factor (`Deg2/R2/ConvLayer*.lean`).
#assert_proved GroupIso.Deg2.W3Convert.layAlg_polyTime GroupIso.W4Convert.layCore_polyTime
  GroupIso.W4Convert.layCore_spec GroupIso.W4Convert.layJ_spec GroupIso.W4Convert.layer_disj_sup
  GroupIso.W4Convert.projU_spec GroupIso.W4Convert.block_eq_Sb GroupIso.W4Convert.Sb_indep_top
  GroupIso.W4Convert.sum_length_eq GroupIso.W4Convert.colMat_isUnit
  GroupIso.W4Convert.map_colMat_blockSub

-- The auxiliary permutation module of an alternating factor (`Deg2/R2/ConvAlt*.lean`).
#assert_proved GroupIso.Deg2.W3Convert.altPAlg_polyTime GroupIso.W4Convert.altCore_polyTime
  GroupIso.W4Convert.altOf_correct GroupIso.W4Convert.joint_hom GroupIso.W4Convert.joint_ext
  GroupIso.W4Convert.pad_fix GroupIso.W4Convert.eq_sum_locE GroupIso.W4Convert.ymB_mulVec
  GroupIso.W4Convert.qB_mulVec GroupIso.W4Convert.LinHyp.q_ymat GroupIso.W4Convert.LinHyp.q_surj
  GroupIso.W4Convert.LinHyp.n_le GroupIso.W4Convert.LinHyp.qs GroupIso.W4Convert.LinHyp.w_le
  GroupIso.W4Convert.LinHyp.le_w GroupIso.W4Convert.blockSub_axis GroupIso.W4Convert.corner_mul
  GroupIso.W4Convert.grp_rep GroupIso.W4Convert.blk_deleted

end GroupIso.Verification
