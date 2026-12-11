import GroupIso.Deg2.LocalOps
import GroupIso.Deg2.Problem
import GroupIso.Deg2.Frames
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key `DMisc`: three §7 results that the Lean development does not use.

* `GroupIso.Deg2.transport_local_size` (**`transport:local-size`**, `transport:local-size`; proof of `transport:local-size`) is proved from the cited permutation-group operations `Cited.sims71_membership`,
  `Cited.sims71_succinctGens` (a theorem from `sims71_membership` since wave 23) and
  `Cited.kl90_presentation` (`K = 1`, `prelim:quotient-model`), with
  the kernel identity of `prelim:homomorphism-kernels` proved (`W4DMisc.mem_of_ker`)
  (`GroupIso/W4DMisc/LocalSize*.lean`, `AffOps.lean`, `SpanClose.lean`, `SDLemmas.lean`,
  `LuksKernel.lean`). The instance format moved unchanged to `Deg2/LocalOpsDefs.lean`.
* `GroupIso.Deg2.transport_intersection` (**`transport:intersection`**, `transport:intersection`; proof of `transport:intersection`) is proved from `thm:deg2` (`Alg.thm_deg2_alg`), with dependencies on the sub-steps
  of `thm:deg2` (`GroupIso/W4DMisc/Inter*.lean`). The instance format moved unchanged to
  `Deg2/IntersectDefs.lean`.

* `GroupIso.Deg2.transport_frames` (**`transport:frames`**, `transport:frames`; proof of `transport:alternating-dominance-inherited-control`) is
  proved from `transport:degree-two-evaluation` (`transport_degree_two_evaluation`), hence modulo
  the following sub-steps (`GroupIso/W4DMisc/Fr*.lean`): `H × GL(E)` as a permutation group on
  `F_p^e ⊔ Ω` (`frH_eq`), the representations (`rhoN_repOK`, `rho_eq_rhoN`), the coordinates of
  `Hom(E, V ⊗ C₀)` (`psiZ_mulVec`, `frL_psi`), the numerator and denominator (`spanVecs_frHom`),
  the projection lemma (`map_im_eq_iff`), validity (`frBase_valid`, `frShape_active`,
  `frCat_ok`) and the projected answer (`frOut_spec`). The statement moved unchanged from
  `Deg2/Controlled.lean` to `Deg2/Frames.lean` (its proof imports `Deg2/Ctrl/Main.lean`, which
  imports `Deg2/Controlled.lean`). -/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Deg2.transport_local_size
#assert_axioms GroupIso.Deg2.transport_local_size
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.sims71_membership,
    GroupIso.Cited.kl90_presentation]
#assert_proved_modulo GroupIso.Deg2.transport_intersection [GroupIso.Deg2.Alg.thm_deg2_alg]
#assert_proved_modulo GroupIso.Deg2.transport_frames [GroupIso.Deg2.transport_degree_two_evaluation]

-- `transport:local-size`: element data, span closure, the kernel identity, the algorithm.
#assert_proved GroupIso.W4DMisc.affRel_one GroupIso.W4DMisc.affRel_mul GroupIso.W4DMisc.affRel_inv
  GroupIso.W4DMisc.affEval_spec GroupIso.W4DMisc.affWord_spec GroupIso.W4DMisc.affEval_polyTime
  GroupIso.W4DMisc.affWord_polyTime GroupIso.W4DMisc.spanClose_spec
  GroupIso.W4DMisc.spanClose_polyTime GroupIso.W4DMisc.stepSub_iterate_fixed
  GroupIso.W4DMisc.lift_mem_of_relators GroupIso.W4DMisc.mem_of_ker GroupIso.W4DMisc.conj_inl
  GroupIso.W4DMisc.card_eq_mul GroupIso.W4DMisc.preserves_closure
  GroupIso.W4DMisc.mem_kerBasis_of_mem GroupIso.W4DMisc.inl_mem_of_mem_kerBasis
  GroupIso.W4DMisc.inl_mem_iff GroupIso.W4DMisc.corrVec_spec GroupIso.W4DMisc.sElem_spec
  GroupIso.W4DMisc.spec_lifts GroupIso.W4DMisc.spec_basis GroupIso.W4DMisc.spec_memb
  GroupIso.W4DMisc.spec_compress GroupIso.W4DMisc.spec_J GroupIso.W4DMisc.spec_corr
  GroupIso.W4DMisc.lsAlg_spec GroupIso.W4DMisc.lsAlg_polyTime GroupIso.W4DMisc.localSize_alg

-- `transport:intersection`: the instance of `def:QTMT-deg2`, its validity, the reading back.
#assert_proved GroupIso.W4DMisc.kron_mulVec_vecR GroupIso.W4DMisc.shapeMat_vecZ
  GroupIso.W4DMisc.vecZ_injective GroupIso.W4DMisc.decVec_vecL GroupIso.W4DMisc.eHom_mulVec
  GroupIso.W4DMisc.eHom_injective GroupIso.W4DMisc.decMat_expand GroupIso.W4DMisc.psi_injective
  GroupIso.W4DMisc.colsP_spec GroupIso.W4DMisc.readQ_spec GroupIso.W4DMisc.colsP_first
  GroupIso.W4DMisc.qH_eq GroupIso.W4DMisc.rho0_repOK GroupIso.W4DMisc.qInst_valid
  GroupIso.W4DMisc.trans_iff GroupIso.W4DMisc.outConv_spec GroupIso.W4DMisc.qInst_polyTime
  GroupIso.W4DMisc.outConv_polyTime

-- `transport:frames`: the instance for `H × GL(E)`, its validity, the projected answer.
#assert_proved GroupIso.W4DMisc.closure_glSet GroupIso.W4DMisc.frH_eq GroupIso.W4DMisc.rhoN_repOK
  GroupIso.W4DMisc.rho_eq_rhoN GroupIso.W4DMisc.psiZ_mulVec GroupIso.W4DMisc.psiZ_injective
  GroupIso.W4DMisc.frL_psi GroupIso.W4DMisc.decVec_frVec GroupIso.W4DMisc.homSub_tensorLeft_span
  GroupIso.W4DMisc.spanVecs_frHom GroupIso.W4DMisc.map_im_eq_iff
  GroupIso.W4DMisc.transOutSpec_proj GroupIso.W4DMisc.trans_char GroupIso.W4DMisc.T_char
  GroupIso.W4DMisc.frOut_spec GroupIso.W4DMisc.frHyp_of_valid GroupIso.W4DMisc.frBase_valid
  GroupIso.W4DMisc.frShape_active GroupIso.W4DMisc.frCat_ok GroupIso.W4DMisc.frInst_valid
  GroupIso.W4DMisc.frInst_polyTime GroupIso.W4DMisc.frOut_polyTime

end GroupIso.Verification
