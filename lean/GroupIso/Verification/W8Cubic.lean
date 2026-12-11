import GroupIso.ThreeTensor.Alg3.CubicDetect
import GroupIso.Verification.Audit

/-! Axiom audit for wave 8, key `Cubic`: the highest-weight core of `cubic:detection`
(`cubic:detection`, proof of `cubic:detection`). `W4Cubic.target_simple_detect` is proved
(`W8Cubic.tgt_detect`, `ThreeTensor/Alg3/W8Cubic/*.lean`) modulo the sub-step
`W8Cubic.fp_detect_two_one` (targets with two positions on one factor of the central product and
the third on another, the partition `2+1` of `cubic:independent-factors`). For three positions on three
distinct factors (the partition `1+1+1`) it is proved without new axioms: `J(T) = 0` and the
simple external tensor product `T` is semisimple over `F_p` (`W8Cubic.cube_proj`, an averaging
argument with the separability elements given by the Jacobson density theorem and trace-dual
bases). For three positions on one factor it is proved from the
new cited axiom `Cited.steinberg_cubic_witness` (derived form of [SteinbergLectures, Thms 41
and 43] with the square constituents of [GuralnickTiep2005, §3.2]: actual submodules with one
composition type outside degree two, `cubic:detection`), `tensor_insertion_support` (ii) and
the socle argument (`cubic:socle-witness`), and the prime-field descent of `cubic:field-descent`.

Wave 10 restricted that axiom to one twist class (`Cited.steinberg_cubic_witness_eqTwist`); its
general statement is the theorem `W10Ax.cubic_witness` (see `Verification/W10Ax.lean`). -/

namespace GroupIso.Verification

-- `W8Cubic/SQ.lean`: intervals, restriction of scalars, the socle argument.
#assert_proved GroupIso.W8Cubic.sq_inf GroupIso.W8Cubic.sq_sup GroupIso.W8Cubic.ne_of_sqIso
  GroupIso.W8Cubic.sq_of_iSup GroupIso.W8Cubic.exists_sq_above GroupIso.W8Cubic.resA
  GroupIso.W8Cubic.resA_apply GroupIso.W8Cubic.inv_res GroupIso.W8Cubic.smulF
  GroupIso.W8Cubic.smulF_apply GroupIso.W8Cubic.inv_smulF GroupIso.W8Cubic.span_le_iSup
  GroupIso.W8Cubic.inv_span GroupIso.W8Cubic.sq_isotypic GroupIso.W8Cubic.sq_restrict
  GroupIso.W8Cubic.socle_argument GroupIso.W8Cubic.Emb GroupIso.W8Cubic.emb_of_sqIso
  GroupIso.W8Cubic.emb_post

-- `W8Cubic/KDetect.lean`: detection over the defining field, one factor.
#assert_proved GroupIso.W8Cubic.isSimpleSubquot_iff GroupIso.W8Cubic.inv_comp_iff
  GroupIso.W8Cubic.sq_comp_iff GroupIso.W8Cubic.sqIso_comp GroupIso.W8Cubic.piOne
  GroupIso.W8Cubic.piOne_surjective GroupIso.W8Cubic.comp_detect_K

-- `W8Cubic/FpDescent.lean`: prime-field descent, one factor.
#assert_proved GroupIso.W8Cubic.cK GroupIso.W8Cubic.gact_cK GroupIso.W8Cubic.addHom_zmod_smul
  GroupIso.W8Cubic.gact_addHom GroupIso.W8Cubic.gact_add GroupIso.W8Cubic.gact_zero
  GroupIso.W8Cubic.fr_mod GroupIso.W8Cubic.fv_mod GroupIso.W8Cubic.twAdd
  GroupIso.W8Cubic.kill_single GroupIso.W8Cubic.kill_pair GroupIso.W8Cubic.kill_tprod_one
  GroupIso.W8Cubic.kill_one_tprod GroupIso.W8Cubic.kill_one_one GroupIso.W8Cubic.Comps
  GroupIso.W8Cubic.compsA GroupIso.W8Cubic.compsJ GroupIso.W8Cubic.pairingSub_inv
  GroupIso.W8Cubic.compsJ_inv GroupIso.W8Cubic.comps_detect GroupIso.W8Cubic.fp_descent

-- `W8Cubic/Sep.lean`: invariant complements in simple external tensor products over `F_p`.
#assert_proved GroupIso.W8Cubic.trace_dual_bases GroupIso.W8Cubic.envA GroupIso.W8Cubic.envA_mem
  GroupIso.W8Cubic.isSimpleModule_envA GroupIso.W8Cubic.sep_elements
  GroupIso.W8Cubic.avg_comm_rTensor GroupIso.W8Cubic.avg_comm GroupIso.W8Cubic.avg_proj
  GroupIso.W8Cubic.pos₁ GroupIso.W8Cubic.pos₂ GroupIso.W8Cubic.pos₃ GroupIso.W8Cubic.pos₁_tmul
  GroupIso.W8Cubic.pos₂_tmul GroupIso.W8Cubic.pos₃_tmul GroupIso.W8Cubic.pos_comm₁₂
  GroupIso.W8Cubic.pos_comm₁₃ GroupIso.W8Cubic.pos_comm₂₃ GroupIso.W8Cubic.cubeRep_eq_pos
  GroupIso.W8Cubic.pos₁_eq GroupIso.W8Cubic.pos₂_eq GroupIso.W8Cubic.pos₃_eq
  GroupIso.W8Cubic.alg_inv GroupIso.W8Cubic.commute_avg GroupIso.W8Cubic.cube_proj

-- `W8Cubic/Distinct.lean`: three positions on three distinct factors.
#assert_proved GroupIso.W8Cubic.natRep_simple GroupIso.W8Cubic.natRep_nontrivial
  GroupIso.W8Cubic.pairingSub_eq_bot_of_distinct GroupIso.W8Cubic.fp_detect_distinct

-- `W8Cubic/FpCover.lean`: detection for the cover of the central product.
#assert_proved GroupIso.W8Cubic.KillsNat GroupIso.W8Cubic.KillsPair GroupIso.W8Cubic.natRepF
  GroupIso.W8Cubic.piJ_surjective GroupIso.W8Cubic.natRepF_twist GroupIso.W8Cubic.slots_killed
  GroupIso.W8Cubic.fp_detect_one
#assert_proved_modulo GroupIso.W8Cubic.fp_detect_multi [GroupIso.W8Cubic.fp_detect_two_one]
#assert_proved_modulo GroupIso.W8Cubic.fp_detect [GroupIso.W8Cubic.fp_detect_two_one]

-- `W8Cubic/Head.lean`: detection inside one target of a head instance.
#assert_proved GroupIso.W8Cubic.sq_of_rel GroupIso.W8Cubic.gact_mapDomain
  GroupIso.W8Cubic.sum_mapDomain_id GroupIso.W8Cubic.sum_kron_one GroupIso.W8Cubic.sum_smul_one
  GroupIso.W8Cubic.kronPair GroupIso.W8Cubic.kronPair_map GroupIso.W8Cubic.zle
  GroupIso.W8Cubic.zle_apply GroupIso.W8Cubic.slot_cover' GroupIso.W8Cubic.contra_slotHom
  GroupIso.W8Cubic.exists_bit GroupIso.W8Cubic.transport_nat GroupIso.W8Cubic.killsNat_cover
  GroupIso.W8Cubic.killsPair_cover
#assert_proved_modulo GroupIso.W8Cubic.tgt_detect [GroupIso.W8Cubic.fp_detect_two_one]

-- The target and its consumers.
#assert_proved_modulo GroupIso.W4Cubic.target_simple_detect [GroupIso.W8Cubic.fp_detect_two_one]
#assert_proved_modulo GroupIso.W4Cubic.cubic_targets_detect [GroupIso.W8Cubic.fp_detect_two_one]
#assert_proved_modulo GroupIso.W4Cubic.targets_detect [GroupIso.W8Cubic.fp_detect_two_one]
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.cubic_detection
  [GroupIso.W8Cubic.fp_detect_two_one]

end GroupIso.Verification
