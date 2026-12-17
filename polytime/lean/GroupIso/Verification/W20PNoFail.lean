import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Core
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `PNoFail`: the patterns with at least two paired pairs of
`tensor:affine-reduction` without a failing triple in the Lean projected tuple test (`tensor:affine-reduction`), in `GroupIso/ThreeTensor/TTI2/Deep/W20PNoFail/`:

* `W20PNoFail/PSys.lean`, `PCov.lean`, `PVal.lean`: the compatible field-value systems of the
  projected operators (`PSys`), their uniqueness up to one Frobenius power (`psys_unique`,
  `tensor:compatible-field-quotients`), their transport by the action and the pairing translations
  (`psys_pull`, `psys_cov`, `tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`, `tensor:g7-field-value-exits`), and the relation
  between the embedded values and the marks with a scalar (`lam_of_good2`, `good2_of_lam`,
  `tensor:projected-pairing-contractions`);
* `W20PNoFail/AdmEx.lean`, `Slices.lean`, `Marks.lean`: the contractions of the insertions of
  the other pairs (`jl_con`, `jl_mem`, `jj_con`, `jj_mem`), the existence of admissible marks
  (`exists_adm`, `tensor:removing-pairing-terms-from-marked-contractions`) and its application at a call of Step G7 in the self-dual
  pattern (`marks_of`, `sd_marks`);
* `W20PNoFail/Cands.lean`, `Main.lean`: the candidate actions on the marks of `V_i` in the
  self-dual pattern (`sd_cands`, `tensor:g7-field-value-exits`), the complete answer of `W18Bal.injI`
  (`tensor:g7-field-value-exits`), the dispatch between the self-dual and the mixed general-linear
  patterns and its polynomial time;
* `W20PNoFail/PExist.lean`, `PGreedy.lean`, `PFsGen.lean`, `PCall.lean`, `SdSys.lean`: the
  existence of compatible field-value systems of the projected operators (`exists_embP_omega`,
  `exists_psys_omega`, `exists_psys_fieldT`, `exists_psys_field`, `tensor:compatible-field-quotients`, `tensor:projected-pairing-contractions`), the greedy choice for systems given on singletons and pairs (`greedy_crt12`,
  `ggreedy_spec12`), the list algorithm `W19FSys.fsGen` on the projected operators of chosen
  admissible marks (`fsGen_pspec`), its instance at a call (`fsP`, `fsP_polyTime`, `fsP_spec`),
  and `sd_field_sys`, now proved;
* `W19Paired.paired_noFail` is proved (`W20PNoFail.paired_noFail_proof`) from
  `W20PNoFail.paired_noFail_gl` (the mixed general-linear pattern, with the paper's marks
  `(x, φ)`, `tensor:mixed-general-linear-pattern`; proved in wave 21, `TTI2/Deep/W21PGL/`, see
  `Verification/W21PGL.lean`), and `W11Cogen.twoEnvCover_alg_same` through
  `Deg2.transport_degree_two_evaluation`, on which `headline` already depends. The
  `#assert_proved_modulo` lines below list `paired_noFail_gl` as it stood in wave 20; they remain
  valid.

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W20PNoFail in
#assert_proved s1_sub_left' s1_sub_right' con_zero_mark comm_mem pv_mem d_mem tAlgP_ext
  tAlgP_mono uof_zero wof_zero range_N₀ adm_zero admV_s1 admV_s2 psys_zero restrictP_eq
  psys_unique

open GroupIso.W20PNoFail in
#assert_proved pv_idem conj_comm_mem actV_inv actV_inv_fst pull_rel psys_pull psys_cov
  rank_ge_of_ne rank_one_sub_le pp_idem pxp_sub rank_pyp_le lam_of_good2 a_eq_b good2_of_lam

open GroupIso.W20PNoFail in
#assert_proved finrank_ge_of_stab line_dich exists_not_mem_two uof_add_le uof_smul_le uof_zero'
  exists_adm slcN_sw02 slcN_sw01 slcN_sw12 slcN_sw10 slcN_sw21 slcN_sw20 con_col con_col' con_row
  con_row' sum_single_smul con_col_single con_col'_single con_col_at con_col'_at con_row_at
  con_row'_at jZ_single jl_con jl_mem jj_con jj_mem

open GroupIso.W20PNoFail in
#assert_proved pos_of_ne setting_tr finrank_comm_eq marks_of sd_marks numF injI_polyTime
  noFailAlg_polyTime

open GroupIso.W20PNoFail in
#assert_proved opT_spec opT_eq rAlgP_mono comm_le_rAlgP pv_mem_rAlgP dv_mem_rAlgP rAlgP_empty
  tAlgP_eq_rAlgP rank_smul_le rank_one_sub_pv rank_sub_pxp emb_eq_zero_of_rank emb_pv emb_dv_lin
  exists_embP_omega exists_psys_omega exists_psys_fieldT exists_psys_field

open GroupIso.W20PNoFail in
#assert_proved good_twist greedy_crt12 ggreedy_spec12 opLin_add opLin_smul opLin_zero
  opLin_single bAlg_s1_le bAlg_s2_le opHyp_opLin fsGen_pspec

open GroupIso.W20PNoFail in
#assert_proved markL_polyTime pIn_polyTime fsP_polyTime tupP_false fsP_spec sd_field_sys sd_cands

-- `paired_noFail` and `paired_core`, modulo the mixed general-linear pattern.
#assert_proved_modulo GroupIso.W20PNoFail.paired_noFail_proof
  [GroupIso.W20PNoFail.paired_noFail_gl, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W19Paired.paired_noFail
  [GroupIso.W20PNoFail.paired_noFail_gl, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W18Paired.paired_core
  [GroupIso.W19Paired.paired_natSmall, GroupIso.W20PNoFail.paired_noFail_gl,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
