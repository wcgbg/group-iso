import GroupIso.MTC
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key MTC: `thm:deg1` (proof of `thm:deg1`). The reduction to
`prop:affine-transporter-flag` is valid and preserves the transporter
(`MTC/Alg/W4/Quot.lean`, `Apply.lean`, `Fold.lean`, `Red.lean`, `RedValid.lean`), and the case
`d = 0` is solved through `struct:additive-kernel` (`MTC/Alg/W4/Zero.lean`). -/

namespace GroupIso.Verification

-- `thm:deg1` and its three steps (`MTC/Alg/Deg1Red.lean`, `MTC/Deg1.lean`).
#assert_proved GroupIso.MTC.thm_deg1 GroupIso.MTC.Alg.deg1_alg_exists
  GroupIso.MTC.Alg.deg1Red_validFq GroupIso.MTC.Alg.deg1Red_spec GroupIso.MTC.Alg.deg1_dim_zero

open GroupIso.W4MTC in
-- Coordinates modulo `P`, the action on lists, the deletion of repeated flag terms.
#assert_proved lam_add lam_smul lam_sub lam_sum_smul lam_eq_zero_iff vecLin_injective
  mem_comap_vecLin_iff comap_vecLin_Ulay finrank_comap_vecLin dec_powE dec_frobE decMat_factorL
  dimL_eq offL_eq applyL_cons decVec_applyL flag_fold_spec mem_foldl_flagStep spanVecs_map_of_lin
  spanVecs_meetL

open GroupIso.W4MTC in
-- The induced representation on `Q`, the cocycle, the transporter and the flag
-- (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`).
#assert_proved homOnGens_unique intertwine LbarHom deg1Red_eq_redNF decMat_lbarL linOK_redNF
  eq_LbarHom cocOK_redNF trans_redNF spanVecs_rawFlagL rawFlagL_wf Rk_zero Rk_top Rk_mono
  Rk_invariant Rk_dims redNF_validFq

open GroupIso.W4MTC in
-- The case `d = 0` (`thm:deg1`).
#assert_proved decVec_subL wellFormed_expandVec L_eq_one ch_one_mem etaZ zInst_valid zAlg_spec
  tD_polyTime tcp_polyTime tbP_polyTime tmB_polyTime tEta_polyTime tInst_polyTime tSub_polyTime
  tTgt_polyTime zAlg_polyTime

end GroupIso.Verification
