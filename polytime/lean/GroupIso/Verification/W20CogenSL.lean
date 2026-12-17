import GroupIso.Classical.Alg.Cogen.W17.Steps
import GroupIso.Classical.Alg.Cogen.W20.SqBlock
import GroupIso.Classical.Alg.Cogen.W20.AdjBlock
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `CogenSL`: the characteristic-two target model for the components of
degree two of one special linear factor (`family:combined-characteristic-two-action`, `family:representation-reduction`).

* `Cogen/W20/Bridge`: the condition `W18Cogen.EnvCoverK I (fqOut I)` in the coordinates of `M`
  (`EnvCovM`, `envCoverK_fqOut_iff`).
* `Cogen/W20/Glue`: gluing along a central idempotent of `A_ρ` (`family:binary-images`,
  `envCovM_glue`), and the idempotent from an element of `F_p[D]` (`exists_idem_of_elem`).
* `Cogen/W20/KLevel`, `Cogen/W20/SLPieces`: the two-sided Chinese remainder argument over the
  defining field (`exists_sep_family`), and the composition-disjointness of the twisted squares of
  `SL_n(K)` from the other twisted products (`sq_compDisjoint`; from
  `Cited.steinberg_eqTwist_disjoint`, `Cited.steinberg_twistProduct_absIrred` and
  `Cited.steinberg_leviSquare_disjoint`).
* `Cogen/W20/Descent`, `Cogen/W20/Sep`: the trace descent to `F_2[D]` (`trace_descent`) and the
  square idempotents (`sq_idem`).
* `Cogen/W20/Kill`, `Head`, `SqGen`, `Flat`, `SqCoord`, `SqKill`, `SqSep`, `SqElem`, `SqDualT`,
  `SqFK`, `SqSemi`, `SqQuot`, `SqMain`, `SqBlock` (second session): the square block. The components
  are all the same module over `F_2` (`envCovM_of_head`); for one component `V^δ ⊗ V^δ` the module
  has no fixed vectors and no natural, dual or trivial submodules (`sq_fix_zero`, `sq_hom_zero`,
  from the transvections), `End_{K[x]}(T)` and the defining-field scalars lie in `A_ρ`
  (`exists_lift`, `exists_xLam`, from `sep_untwisted` and the descent `descent_Y`), the dual of
  the untwisted part maps to `T` and `T/A` through the field-trace pairing (`fK`, `piTF`, `piXF`),
  and the twisted part is semisimple (`sumSimple_YW`, `exists_twistedMaps`); `envCovM_sq`,
  `square_block`.
* `Cogen/W20/AdjCoord`, `AdjSep`, `AdjElem`, `AdjFK`, `AdjKill`, `AdjSemi`, `AdjMain`, `AdjBlock`
  (third session): the adjoint block. Coordinates of one component `V^δ ⊗ V^{!δ}` (`actP`,
  `psiMA`, `emb0A`); the separating element of the untwisted part `gl_n(L)` (`exists_xS`, from the
  composition-disjointness of the adjoint conjugates from the twisted products and the descent
  `descent_Y2`); the chain blocks `R` of `family:binary-adjoint` inside `A_ρ` (`exists_chainLift`,
  from `binary_adjoint_chainProps` and the `W4AdjR` rank-one argument, with `rankOneAug'_all_odd`
  for odd `n`) and the decomposition `elemA_decomp`; the field-trace functional `fKA` and the maps
  `piYA` to `gl_n` modulo scalars; the fixed vectors and the type images (`mem_fixM_iff`,
  `adj_kill`, from the transvections); the semisimple twisted part (`exists_twistedMapsA`);
  `envCovM_adj`, `adjoint_block`.
* `Cogen/W17/Steps`: `W17Cogen.envCoverK_fqOut_square` (`W20CogenSL.square_block`),
  `W17Cogen.envCoverK_fqOut_adjoint` (`W20CogenSL.adjoint_block`), and hence
  `W17Cogen.envCoverK_fqOut_linear` and `W17Cogen.envCover0_fqOut_linear`, are proved.
  `GroupIso.headline` now also depends on `Cited.steinberg_leviSquare_disjoint` and
  `Cited.bensonDoty09_schurWeyl_two` (existing axioms); the adjoint block uses only axioms already
  on the headline path (`Cited.guralnickTiep05_adjoint_absIrred`,
  `Cited.steinberg81_derived_perfect_centralExt_split`, `Cited.steinberg_twistProduct_absIrred`).
-/

namespace GroupIso.Verification

open GroupIso.W20CogenSL in
-- `Cogen/W20/Bridge`, `Cogen/W20/Glue`.
#assert_proved mem_fixM repM_mem_fixM envCoverK_eq fqOut_modI equiv_of_gens envCoverK_fqOut_iff
  resL_joint_inj z_comm resL_range_top envCovM_glue envCovM_nil act_shape_one exists_idem_of_elem

open GroupIso.W20CogenSL in
-- `Cogen/W20/KLevel`: the Chinese remainder argument and composition-disjointness over a field.
#assert_proved isSimpleSubquot_of_comp compDisjoint_comp_surj exists_sep_pair prod_map_eq_zero
  exists_sep_family inv_eq_bot_or_top simpleSubquot_eq_of_full compDisjoint_of_full_le
  trace_eq_of_subquotIso compDisjoint_of_full_trace

open GroupIso.W20CogenSL in
-- `Cogen/W20/SLPieces`: the twisted products of `SL_n(K)` in characteristic two.
#assert_proved stdBasis_repr_apply trace_matPairRep trace_twistHom twistHom_inv trace_twistDualHom
  single_sq exists_trace_one_zero symSub_ne_bot symSub_ne_top scalSub_ne_bot scalSub_ne_top
  slPair_apply slPair_sym slPair_scal twistHom_mem_slG frobSL_val twistHom_zero twistHom_twistHom
  frobSL_surj slPair_twist subquotIso_trivial isSimpleSubquot_trivial slSquare_nontriv
  not_modEq_of_lt twistPeriod_eq slPair_full slPair_eq_sub trace_slPair sq_compDisjoint

open GroupIso.W20CogenSL in
-- `Cogen/W20/Descent`, `Cogen/W20/Sep`: the trace descent and the square idempotents.
#assert_proved fr_apply fr_add fr_period fr_mod frM_frM cL_eq_algebraMap finrank_eq cL_trace
  exists_trace_one twistSplit_sum_smul frM_smul frM_sum_smul trace_descent
  mul_single_mul_transpose_apply kron_apply_fpf one_apply_fpf kron_sum_eq twistDualHom_val
  kerTypeRep_eq_natMat sq_idem

open GroupIso.W20CogenSL in
-- `Cogen/W20/Kill`, `Head`, `SqGen`, `Flat`: transvections, the first component, coordinates.
#assert_proved trv_conj_apply_left trv_conj_apply_right row_zero_of_fixed col_zero_of_fixed
  exists_ne3 fixed_eq_zero trv_mulVec_single_of_ne trv_mulVec_single_self hom_eq_zero
  envAlg_eq_actM shSplit_head exists_headBlk envCovM_of_head trv_map_frob trv_map_fr
  psi_fixed_zero psi_hom_zero trace_descent_twist decF_encF encF_decF flat_apply flat_symm_apply
  blockSum_zero_apply flat_mulVec

open GroupIso.W20CogenSL in
-- `Cogen/W20/SqCoord`, `SqKill`, `SqSep`, `SqElem`.
#assert_proved sqJ_D flatJ_symm_apply sqJ_repM toLin'_flat aN_of aN_add aN_smul aN_mul aN_addX
  rhoM_mul map_frob_mul actT_of actT_add actT_smul actT_addY actT_smulY actT_zeroY actT_mul
  twistSplit_add' twistSplit_smul' psi_aN psiE_apply toLin'_eq_of_actT psiE_emb0 trv_mul_self
  trvGL_mem dualHom_trvGL exists_trv sq_fix_zero sq_hom_zero untwisted_compDisjoint map_pow_mod
  sep_untwisted twisted_irred descent_Y charP_two_of actT_sum exists_xLam actT_zero_transpose
  actTL_apply actTL_zero_mem exists_lift

open GroupIso.W20CogenSL in
-- `Cogen/W20/SqDualT`, `SqFK`.
#assert_proved trace_sharp_mul sharp_eq sharp_zero sharp_add elemOf_val elemOf_add elemOf_mul
  elemOf_smul elemOf_one elemOf_of elemOf_surj elemOf_eq liftX_spec xLam_spec lift_add lift_smulF
  lift_smul lift_mul_elemOf actT_one elemOf_sub actT_sub elemOf_decomp mulT_smul
  algebraMap_smul_sqC phiF_add_b phiF_smul_b fK_apply trace_fK fK_add fK_zero fK_equivariant
  fK_eq_zero emb0_act emb0_repM emb0_injective piT_add piTF_equivariant piS_add piSF_equivariant
  alt_add_transpose piXF_equivariant

open GroupIso.W20CogenSL in
-- `Cogen/W20/SqSemi`, `SqQuot`, `SqMain`, `SqBlock`.
#assert_proved psiM_add psiM_act psiM_repM psiM_injective rhoW_apply rhoW_single sumSimple_slot
  NW_eq_iSup sumSimple_YW mem_YW isInv_YW eT_comm liftB_smul lam_smul oneSubET_val oneSubET_mem
  exists_twistedMaps actT0_mem_alt actQ_mk rhoQ_mk two_eq_zero_of sq_add sq_sum diagSq_add
  dgT_eq_diagonal sym_sub_dgT_mem conj_diagSq typeQ_equivariant exists_sqrt sym_eq_typeQ
  prodRep_apply eq_zero_of_fK envCovM_sq sq_comp_form compRep_sq_eq square_block

open GroupIso.W20CogenSL in
-- `Cogen/W20/AdjCoord`, `AdjSep`.
#assert_proved flatA_symm_apply adjJ_repM toLin'_flatA aA_of aA_add aA_smul actP_of actP_add
  actP_smul actP_addY actP_smulY actP_zeroY actP_mul actP_one actP_sub actP_sum rhoM_not_mul
  rhoM_mul_not actP_zero_of psi_aA psiE2_apply psiMA_add psiMA_zero psiMA_act psiMA_repM
  psiMA_injective psiMAE_apply toLin'_eq_of_actA psiMA_emb0A emb0A_act emb0A_repM emb0A_injective
  adj_compDisjoint sep_adj descent_Y2 exists_xS

open GroupIso.W20CogenSL in
-- `Cogen/W20/AdjElem`, `AdjFK`.
#assert_proved mem_chainSub isChainBlock_of_mem trace_scalar_odd rankOneAug'_all_odd chain_mem_aug
  exists_rhoM_eq aug_to_kD exists_chainLift elemA_add elemA_mul elemA_smul elemA_one elemA_sub
  elemA_of elemA_surj elemA_eq augA_of actP_zero_one actAL_apply actChain_mem mul_actAL_mem
  liftXA_spec xS_spec liftA_add liftA_smulF liftA_mul_elemA elemA_decomp
  trace_projP projP_of_trace projP_projP projP_add projP_smul blkE_apply blkE_mem blk_add_left
  blk_smul_left blk_projP blk_sum trace_single_mul' blk_decomp trace_mul4 scal_of_trace
  algebraMap_smul_chain phiA_add_b phiA_smul_b fKA_apply trace_fKA fKA_add fKA_zero mulTA_smul
  fKA_equivariant fKA_eq_zero trace_piYA mulTA_blk piYA_equivariant fKA_eq_zero_of_scalar

open GroupIso.W20CogenSL in
-- `Cogen/W20/AdjKill`, `AdjSemi`, `AdjMain`, `AdjBlock`.
#assert_proved trv_conj_apply' conj_fix fix_row fix_col fix_diag conjfix_scalar hom_scalar hom_zero'
  trvL_mul_self trvLGL_mem two_eq_zero_A rhoM_not_eq exists_trv_act twisted_fix_zero
  psiMA_mem_fixM psiMA_of_fixM eq_emb0A_of_psi emb0A_scalar_mem mem_fixM_iff psiMA_sub
  mem_fixM_of_modFix coE_apply coE_natMat adj_kill
  adj_twisted_irred rhoWA_apply rhoWA_single sumSimple_slotA NWA_eq_iSup sumSimple_YWA mem_YWA
  isInv_YWA eS_comm liftB_smulA lam_smulA oneSubES_val oneSubES_mem exists_twistedMapsA
  fixed_of_kernel envCovM_adj adj_comp_form swI_fpf exists_fpf kron3_swap compRep_adj_swap
  actM_adj_swap compRep_adj_eq adjoint_block

-- `Cogen/W17/Steps`: the target and its consumers are fully proved.
#assert_proved GroupIso.W17Cogen.envCovM_of_fq GroupIso.W17Cogen.envCoverK_fqOut_square
  GroupIso.W17Cogen.envCoverK_fqOut_adjoint GroupIso.W17Cogen.envCoverK_fqOut_linear
  GroupIso.W17Cogen.envCover0_fqOut_linear

end GroupIso.Verification
