import GroupIso.ThreeTensor.TTI2.Deep.G2.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 10, key `DeepG2`: the presentation part of Step G2 of `tensor:algorithm`
(`tensor:G2`) for a bounded argument (`tensor:degree-two-exit`) is
constructed (`GroupIso/ThreeTensor/TTI2/Deep/G2/`): the test `|G_k| ≤ p^{β d}` by the order of the
group of the generator matrices on `V_k` (`Cited.sims71_order`), and the presentation with the
catalogue `R_0 = V_k` (`GroupIso.W10DeepG2.presInst`). It is computed in polynomial time, every
presentation it returns is a degree-2 presentation with evaluation arguments with the transporter
of the call (`G2Pres`), and when it returns none no argument has an image of order at most
`p^{β d}`. `GroupIso.W10DeepG2.step_G2_pres_bounded` is the standalone form of the field `g2p` of
`GroupIso.ThreeTensor.W3Deep.DeepOK8`, for the coordinator to glue into `deep_steps_g7`.
-/

namespace GroupIso.Verification

open GroupIso.W10DeepG2 in
-- `G2/Cast`, `G2/Rep`, `G2/Trans`: the presentation is a valid degree-3 instance with the
-- transporter of the call.
#assert_proved shapeMat_meq MEq.mulVec spanVecs_cast presBase_D repOK_repJ meq_L
  cocycle_fwd cocycle_bwd trans_fwd presBase_valid tr_presBase

open GroupIso.W10DeepG2 in
-- `G2/Cat`: the catalogue `R_0 = V_k` is controlled.
#assert_proved card_range_eq_genL simpleSectionBound_of_card spanVecs_unitRows catK_ok

open GroupIso.W10DeepG2 in
-- `G2/PolyTime`: polynomial time.
#assert_proved bndB_polyTime presBase_polyTime catK_polyTime presInst_polyTime g2pWith_polyTime

open GroupIso.W10DeepG2 in
-- `G2/Main`: correctness, the case of no presentation, and the standalone theorem.
#assert_proved ord_eq_card presInst_spec g2pWith_spec g2pWith_none step_G2_pres_bounded

end GroupIso.Verification
