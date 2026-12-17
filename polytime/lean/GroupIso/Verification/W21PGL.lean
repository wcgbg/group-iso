import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Core
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `PGL`: the mixed general-linear pattern of
`tensor:affine-reduction` with the marks `(x, φ)`, `P_{x,φ} = I - x ⊗ φ` (`tensor:mixed-general-linear-pattern`),
in `GroupIso/ThreeTensor/TTI2/Deep/W21PGL/` and `W20PNoFail/GL.lean`:

* `GMath.lean`: the marks `v = (ξ, u, ψ)`, their projections, the projected tuple algebras and
  their invariance under the action and the pairing submodule (`tensor:mixed-general-linear-pattern`, `tensor:affine-reduction`);
* `GSys.lean`, `GCov.lean`, `GVal.lean`, `GExist.lean`: the compatible field-value systems of the
  projected operators, their uniqueness, covariance, values in the embedded scalars and existence
  (`tensor:putting-field-values-one-field`, `tensor:removing-pairing-terms-from-marked-contractions`);
* `GAlg.lean`, `GPoly.lean`, `GExit.lean`: the list-level tuple test, its polynomial time and the
  emptiness exit (`tensor:affine-reduction`);
* `GMarks.lean`: admissible marks at a call (`tensor:mixed-general-linear-pattern`);
* `GFsGen.lean`, `GCall.lean`, `GCands.lean`: the field-value maps at a call and the candidate
  actions (`tensor:g7-field-value-exits`, `tensor:affine-reduction`);
* `BCoord.lean`, `GObs.lean`, `GInst.lean`, `GCos.lean`, `GCosSpec.lean`: the observation module
  `V_i^* ⊕ (V_j ⊗ V_l)` (three copies) and `V_j ⊕ V_j^*` (three copies), the projected
  observations modulo `𝕂 P_v N₀`, the exact degree-2 comparisons, the candidate cosets and their
  correctness (`tensor:affine-reduction`);
* `GComm.lean`, `GNat.lean`: the progress of the children (`tensor:g7-centralizer-progress`, with `tensor:field-quotient-alternative`(ii));
* `GBad.lean`, `GBadPoly.lean`, `Bad.lean`: the bad-tuple family, its charge and polynomial time;
  `W21PGL.gl_bad` is proved;
* `Glue.lean`, `W20PNoFail/GL.lean`: the algorithm; `W20PNoFail.paired_noFail_gl` (moved
  unchanged from `W20PNoFail/Steps.lean`) is proved, modulo only
  `W11Cogen.twoEnvCover_alg_same` through `Deg2.transport_degree_two_evaluation`, on which
  `headline` already depends; so are, with the same single exception, `W20PNoFail.paired_noFail_proof`,
  `W19Paired.paired_noFail` and `W18Paired.paired_core`.

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W21PGL in
#assert_proved mem_kerK isProj_pvG pvG_comm pvG_null tAlgG_le_addJ tAlgG_addJ tFailG_addJ
  conj_mem_comm' kSpan_act kerK_act actG_inv actG_inv' shO_act UvG_act XvG_act admG_act pvG_act
  tAlgG_act_le tAlgG_act admVG_act_iff tPassG_act tFailG_act

open GroupIso.W21PGL in
#assert_proved s1_sub_left' s1_sub_right' con_zero_mark comm_mem pvG_mem d_mem tAlgG_ext
  tAlgG_mono uof_zero wof_zero range_N₀ kSpan_zero kerK_zero shO_zero admG_zero admVG_s1 admVG_s2
  psys_zero restrictP_eq psys_unique

open GroupIso.W21PGL in
#assert_proved pvG_idem conj_comm_mem actV_inv actV_inv_fst pull_rel psys_pull psys_cov
  rank_ge_of_ne rank_one_sub_le pp_idem pxp_sub rank_pyp_le lam_of_good2 a_eq_b good2_of_lam

open GroupIso.W21PGL in
#assert_proved opT_spec opT_eq rAlgP_mono comm_le_rAlgP pvG_mem_rAlgP dv_mem_rAlgP rAlgP_empty
  tAlgG_eq_rAlgP rank_smul_le rank_one_sub_pv rank_sub_pxp emb_eq_zero_of_rank emb_pv emb_dv_lin
  exists_embP_omega exists_psys_omega exists_psys_fieldT exists_psys_field

open GroupIso.W21PGL in
#assert_proved dTriG_cases decVec_rowG spanVecs_uGenG ker_wRowsG spanVecs_xGenG admG_iff
  decMat_prjG tAlgG_eq passG_iff tupOKG_iff shO_pairsG shO_triplesG tupPG_iff

open GroupIso.W21PGL in
#assert_proved uGenG_polyTime' rowG_polyTime' wRowsG_polyTime' xGenG_polyTime' xuG_polyTime'
  admG_polyTime' pcolG_polyTime' prjG_polyTime' dOpG_polyTime' gensG_polyTime bG_polyTime
  algG_polyTime passG_polyTime tupOKG_polyTime pairsG_polyTime triplesG_polyTime tupPG_polyTime
  tupPGo_polyTime tupMG_polyTime

open GroupIso.W21PGL in
#assert_proved failMG_act failMG_add tupMG_iff tupMGEmpty_ok

open GroupIso.W21PGL in
#assert_proved kStab_kSpan mem_kSpan_self finrank_kSpan_le kStab_kerK finrank_kerK compl_of_dich
  exists_admG_l exists_admG_j finrank_UvG_le pairSp_zero gl_marks_of

open GroupIso.W21PGL in
#assert_proved opLin_add opLin_smul opLin_zero opLin_single bAlg_s1_le bAlg_s2_le opHyp_opLin
  fsGen_pspec mkG_polyTime markG_polyTime pInG_polyTime fsG_polyTime shO_mkG fst_dmG_mkG fsG_spec
  gl_cands injI_polyTime' glAlg_polyTime exactly_one tupPG_false

open GroupIso.W21PGL in
#assert_proved shapeDim_shU eU_inl_val eU_inr_val tU_val vecU_ext mulVecU_inl mulVecU_inr
  mulVecU_tl length_uL decVec_eU_inl decVec_eU_inr decVec_tU vec6G_ext obK_mulVec obM0 obM1 obM2
  obM_mulVec0 obM_mulVec1 obM_mulVec2 obM_mulVec tG_mulVec obU_mulVec obP_mulVec obK_v6G obM_v6G
  tG_v6G obU_v6G obP_v6G

open GroupIso.W21PGL in
#assert_proved relG_zero relG_add relG_neg relG_sub actG_mul pvG_idem' act_relG relG_act
  mapG_coset mapG_closed obs_shiftG exact_relG relG_exact sol_relG

open GroupIso.W21PGL in
#assert_proved instG_D length_obsG dTriG_triKG obsG_dec pspG_nil wf_x6G validG transG_iff
  length_pairsG length_triplesG cosG_len triplesG_complete actG_eq obsDG_eq opBLc_nilG exact_mapG
  mapG_exact sol_mapG cosG_spec

open GroupIso.W21PGL in
#assert_proved pvG_comm_of_fix proj_shiftG derived_comm_tAlgG natSmall_ofG tPassG_zero
  exists_move_nat badMG_eq badIG_ok

open GroupIso.W21PGL in
#assert_proved instG_eq x6G_eq obsG_polyTime' x6G_polyTime' d6G_polyTime instGT_polyTime
  evalG_polyTime triplesGo_polyTime uniG_polyTime ansG_polyTime cosG_polyTime failG_polyTime
  badMG_polyTime

#assert_proved_modulo GroupIso.W21PGL.gl_bad [GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.W20PNoFail.paired_noFail_gl
  [GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.W20PNoFail.paired_noFail_proof
  [GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.W19Paired.paired_noFail [GroupIso.W11Cogen.twoEnvCover_alg_same]

#assert_proved_modulo GroupIso.W18Paired.paired_core [GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
