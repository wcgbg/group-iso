import GroupIso.Classical.Alg.Cogen.W17.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `CogenSU`: the target `W20CogenSU.su_fqOut_injective_models`
(`M₂/M₂^D` is injective over the enveloping algebra and contains every simple subquotient of `M`
without type images, for one special unitary factor in characteristic two; `family:combined-characteristic-two-action`, `family:representation-reduction`), proved in `GroupIso/Classical/Alg/Cogen/W21SU/` from
`W21CogenSU.su_std_models` for the standard model `E = ⊕_{j < e} V ⊗_K V^{[j]}` of
`V ⊗_{F_2} V`: its injectivity half `W21CogenSU.su_std_isAInjective` and its embedding half
`W21CogenSU.su_std_socle`:

* `W21SU/Std.lean`: the standard model `stdRep` and the condition `StdNoType`;
* `W21SU/Sub.lean`: change of group and of module for injectivity, simplicity, subquotient
  isomorphisms and embeddings; a simple subquotient of `W^m` is isomorphic to one of `W`
  (`exists_isoAdd_pi`);
* `W21SU/Coord.lean`: every component `V_a^{(∗)} ⊗ V_a^{(∗)}` is the standard model, and `M` is
  a power of it (`exists_natCoord`, `exists_compIso`, `exists_shapeIso`);
* `W21SU/Transfer.lean`: injectivity and embeddings pass from a model to a module isomorphic to a
  power of it (`injective_models_of_pow`);
* `W21SU/Main.lean`: the type modules of the instance pull back to those of the model
  (`stdNoType_of_noTypeSub`), the module in the coordinates of `M` (`repM_models`), and the answer
  `fqOut` (`models_of_repM`);
* `W21SU/BlockGlue.lean`, `W21SU/SquareG.lean` (used by `su_std_isAInjective`): injectivity
  along subquotient isomorphisms (`isAInjective_of_isoAdd`), splitting along slot idempotents
  (`isAInjective_slot_split`, `isAInjective_slot_single`), and the square slot: `SU` and `U` have
  the same prime-field algebra on `T` (`envFp_uG_le`), `T` has no fixed vectors (`fixedSub_sqG`)
  and is injective (`sqG_isAInjective`);
* `W21SU/SemiInj.lean`, `W21SU/AdjGen.lean`: a semisimple module is injective over its enveloping
  algebra (`isAInjective_of_ss`), products and sums of semisimple modules (`isSSRep_pi`,
  `isSSRep_of_sup`), injectivity along a surjective change of group (`isAInjective_comp_of_surj`);
* `W21SU/SqNontriv.lean`: the square `T` of `SU` has no trivial composition factor over `K`
  (`sq_nontriv`, from `family_su_square`);
* `W21SU/KSep.lean`, `W21SU/SlotIdem.lean`: the defining-field separation of the untwisted square
  and of the twisted products (`cd_T`, `cd_Tw`: `Cited.steinberg_eqTwist_disjoint`,
  `Cited.steinberg_twistProduct_absIrred`), and the trace descent to the slot projections of `E`
  in `ℤ[G]` (`exists_slotIdem_T`, `exists_slotIdem_Tw`, `exists_slotIdem_A`);
* `W21SU/TwBlock.lean`: the twisted block is semisimple, hence injective (`tw_isAInjective`), and
  the injectivity of `E/E^G` from that of the adjoint slot (`std_isAInjective_of_adj`);
* `W21SU/AdjStar.lean`, `W21SU/AdjSlot.lean`: the adjoint slot is the conjugation module
  `End_K(V)` (`slotRep_conj`), split over `K₀` into two copies of the Hermitian matrices
  (`exists_herm_split`, `scalar_split`), and injective modulo its fixed vectors
  (`adj_slot_isAInjective`: `family_binary_adjoint` for `n` even,
  `Cited.guralnickTiep05_adjoint_absIrred` and semisimplicity for `n` odd);
* `W21SU/SocleGen.lean`, `W21SU/SocleChain.lean`, `W21SU/SocleSlots.lean`: the Jordan–Hölder
  argument for the embeddings: good filtration steps (`GoodFac`: trivial factors, `K`-simple
  factors embedding with fixed denominator, `K`-simple images of the natural module), the slot
  filtration of `E` (`blk`, `goodFac_std`), and the slot factors for `SU` (`goodFac_slot0`:
  `0 ⊂ Λ² V ⊂ Γ ⊂ T` from `family_su_square`; `goodFac_slotTw`: absolutely irreducible twisted
  slots; `goodFac_slotAdj`: `0 ⊂ M₀ ∩ K I ⊂ M₀ ⊂ End_K(V)` from
  `Cited.guralnickTiep05_adjoint_absIrred`), assembled in `goodFac_std_su`;
* `W21SU/StdModels.lean`: `su_std_isAInjective`, `su_std_socle` and `su_std_models`, all proved.

No new cited axiom: the cited axioms used (`steinberg_eqTwist_disjoint`,
`steinberg_twistProduct_absIrred`, `guralnickTiep05_adjoint_absIrred`, and those behind
`family_su_square` and `family_binary_adjoint`) are already on the path of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W21CogenSU in
-- `W21SU/Std.lean`, `W21SU/Sub.lean`, `W21SU/Transfer.lean`: generic transfer.
#assert_proved twistHom_val stdRep_apply sum_comp_eq isAInjective_of_comp_surj
  isAInjective_of_rel isSimpleAdd_comp_surj isInv_sup isInv_inf isSimpleAdd_of_isoAdd
  embedsAdd_of_isoAdd isoAdd_symm isoAdd_trans isoAdd_of_addEquiv lowE_inv lowE_top lowE_zero
  exists_isoAdd_pi injective_models_of_pow

open GroupIso.W21CogenSU in
-- `W21SU/Coord.lean`, `W21SU/Main.lean`: the instance as a power of the standard model.
#assert_proved twistDualHom_val flat2_apply decE2_symm_apply decE2_enc kron_flat_mulVec
  pow_pow_eq_of compMat_flat nat_mem_uG exists_natCoord exists_compIso splitV_blockSum
  exists_shapeIso smul_mem_of_zmod map_zmod_smul natGL_val stdNoType_of_noTypeSub models_of_repM

open GroupIso.W21CogenSU in
-- `W21SU/BlockGlue.lean`, `W21SU/SquareG.lean`: block glue and the square slot.
#assert_proved isAInjective_of_isoAdd projS_apply projS_mem projS_of_mem IsSlotwise.asAlg
  IsSlotwise.asAlg_zero IsSlotwise.projS_comm IsSlotwise.projS_fixed isInv_slotSub isInv_fixedSub
  isAInjective_slot_split isAInjective_slot_single sqG_apply sqG_eq glTensorRep_sq envFp_uG_le
  fixedSub_sqG sqG_isAInjective

open GroupIso.W21CogenSU in
-- `W21SU/SemiInj.lean`, `W21SU/AdjGen.lean`, `W21SU/SqNontriv.lean`: generic tools, the square.
#assert_proved isAInjective_of_ss isSemisimpleModule_of_ss ss_of_isSemisimpleModule asAlg_pi
  isSSRep_pi isAInjective_comp_of_surj rel_of_addEquiv isSemisimpleModule_subOf isSSRep_of_sup
  altSub_diag altSub_not_le_span symSub_not_le clPairRep_sq_apply uInv_of_suInv sq_nontriv

open GroupIso.W21CogenSU in
-- `W21SU/KSep.lean`, `W21SU/SlotIdem.lean`: separation and slot projections.
#assert_proved mod_cases unitary_data pairD_apply pairD_full pairD_sym dualPair_scal
  twistDual_true_eq cd_adj_transfer cd_sq_sq cd_sq_dual cd_T cd_Tw asAlg_pairD
  exists_slotIdem_of_sep frM_mod asAlg_pairD_mod exists_slotIdem_T add_mod_eq_iff
  exists_slotIdem_Tw exists_slotIdem_A

open GroupIso.W21CogenSU in
-- `W21SU/TwBlock.lean`, `W21SU/AdjStar.lean`, `W21SU/AdjSlot.lean`, `W21SU/StdModels.lean`:
-- the twisted block, the adjoint slot, the injectivity of `E/E^G`.
#assert_proved famRep_apply isSSRep_of_full stdRep_slot stdRep_slotwise slotRepK_full
  tw_isAInjective std_isAInjective_of_adj mem_adjM_iff mem_scalM_iff ustar_spec ustar_add
  ustar_sub ustar_smul ustar_one ustar_ustar exists_herm_split scalar_split toD_surj conjG_apply
  slotRep_conj isSimpleSubquot_comp conjK_apply conjG_isSSRep mem_atIdx_fin1
  conjG_isAInjective_even adj_slot_isAInjective su_std_isAInjective

open GroupIso.W21CogenSU in
-- `W21SU/SocleGen.lean`, `W21SU/SocleChain.lean`, `W21SU/SocleSlots.lean`: the embeddings.
#assert_proved embedsAdd_trans embedsAdd_self embedsAdd_top_of goodFac_trans goodFac_self
  goodFac_top_bot goodFac_triv goodFac_embed goodFac_nat stdRepK_apply toIntRep_stdRepK
  stdRep_single mem_blk blk_zero_bot blk_top blk_e_bot blk_mono blk_inv blk_isInv single_mem_blk
  blk_simple goodFac_blk_triv goodFac_blk_embed goodFac_blk_nat goodFac_std
  isSimpleSubquot_of_absIrred isSimpleSubquot_map_equiv slotRepK_zero_apply sqX_slot0
  slot0_socles altSub_inv symSub_inv altSub_le_symSub mem_symSub_iff single_not_mem_symSub
  slot0_simple diagSq_apply mem_altSub_of diagSq_eq diagSq_mem diagSq_surj goodFac_slot0
  goodFac_slotTw conjK_scalar conjK_trace goodFac_slotAdj goodFac_std_su

-- The standard-model statements, the target and its consumers: proved.
#assert_proved GroupIso.W21CogenSU.su_std_socle GroupIso.W21CogenSU.su_std_models
  GroupIso.W21CogenSU.repM_models GroupIso.W20CogenSU.su_fqOut_injective_models
  GroupIso.W20CogenSU.envCoverK_fqOut_unitary_of_models GroupIso.W19CogenTy.envCoverK_fqOut_unitary
  GroupIso.W19CogenTy.envCover0_fqOut_unitary GroupIso.W19CogenTy.factorEnvCover_unitary

end GroupIso.Verification
