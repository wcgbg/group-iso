import GroupIso.Deg2.R2.Selected
import GroupIso.Verification.Audit

/-!
# Audit of wave 2 of step P5: `GroupIso.Deg2.R2b.selected_structure`

The structural part of `transport:joint-core` (`transport:structural-guarantees-recursive-data`, proof of `transport:joint-core`) is proved,
with no cited axiom: `GroupIso.Deg2.R2b.selected_structure` (`Deg2/R2b/SelSplit.lean`), from the
helper files `Deg2/R2b/Struct{Joint,Link,Sel,Block,Main}.lean` (namespace
`GroupIso.Deg2.R2bStruct`). Consequently `selected_classical` and `prepared_of_kept`
(`Deg2/R2/Selected.lean`) rest only on `GroupIso.Deg2.R2b.selected_index`.
-/

namespace GroupIso.Verification

-- The target.
#assert_proved GroupIso.Deg2.R2b.selected_structure
#assert_axioms GroupIso.Deg2.R2b.selected_structure [propext, Classical.choice, Quot.sound]

-- `Deg2/R2b/StructJoint.lean`: the joint matrix image of a call.
#assert_proved GroupIso.Deg2.R2bStruct.JPL.off_zero GroupIso.Deg2.R2bStruct.JPL.off_succ
  GroupIso.Deg2.R2bStruct.JPL.off_mono GroupIso.Deg2.R2bStruct.JPL.exists_block
  GroupIso.Deg2.R2bStruct.JPL.owner_len GroupIso.Deg2.R2bStruct.JPL.owner_eq
  GroupIso.Deg2.R2bStruct.JPL.owner_block GroupIso.Deg2.R2bStruct.JPL.off_succ_le_vv
  GroupIso.Deg2.R2bStruct.JPL.decMat_mat GroupIso.Deg2.R2bStruct.JPL.gmat
  GroupIso.Deg2.R2bStruct.JPL.entry_in GroupIso.Deg2.R2bStruct.JPL.entry_out
  GroupIso.Deg2.R2bStruct.JPL.entry_pad GroupIso.Deg2.R2bStruct.JPL.zf
  GroupIso.Deg2.R2bStruct.JPL.zf_fin GroupIso.Deg2.R2bStruct.JPL.mulVec_row
  GroupIso.Deg2.R2bStruct.JPL.mat_embed GroupIso.Deg2.R2bStruct.JPL.isUnit_mat
  GroupIso.Deg2.R2bStruct.JPL.mat_embed'
#assert_proved GroupIso.Deg2.R2bStruct.embed GroupIso.Deg2.R2bStruct.embed_apply
  GroupIso.Deg2.R2bStruct.embed_injective GroupIso.Deg2.R2bStruct.mem_range_embed
  GroupIso.Deg2.R2bStruct.map_equiv_eq GroupIso.Deg2.R2bStruct.symm_mem_of_map_le
  GroupIso.Deg2.R2bStruct.closure_invariant GroupIso.Deg2.R2bStruct.mulVec_mem_of_inv
  GroupIso.Deg2.R2bStruct.jp_adim GroupIso.Deg2.R2bStruct.off_eq_sum GroupIso.Deg2.R2bStruct.vv_eq
  GroupIso.Deg2.R2bStruct.emb GroupIso.Deg2.R2bStruct.off_add_le
  GroupIso.Deg2.R2bStruct.emb_injective GroupIso.Deg2.R2bStruct.take_jDims_sum
  GroupIso.Deg2.R2bStruct.range_emb GroupIso.Deg2.R2bStruct.emb_gen
  GroupIso.Deg2.R2bStruct.getD_reps_map GroupIso.Deg2.R2bStruct.rep_gen GroupIso.Deg2.R2bStruct.HJ
  GroupIso.Deg2.R2bStruct.gen_mem GroupIso.Deg2.R2bStruct.joint_gens_cases
  GroupIso.Deg2.R2bStruct.emb_invariant GroupIso.Deg2.R2bStruct.emb_irreducible
  GroupIso.Deg2.R2bStruct.KeptMap GroupIso.Deg2.R2bStruct.kept_gen
  GroupIso.Deg2.R2bStruct.joint_to_call GroupIso.Deg2.R2bStruct.call_to_joint

-- `Deg2/R2b/StructLink.lean`: composing diagonal links.
#assert_proved GroupIso.Deg2.R2bStruct.natM GroupIso.Deg2.R2bStruct.natM_mul
  GroupIso.Deg2.R2bStruct.natM_one GroupIso.Deg2.R2bStruct.twistHom_val'
  GroupIso.Deg2.R2bStruct.units_map_val GroupIso.Deg2.R2bStruct.map_twistHom
  GroupIso.Deg2.R2bStruct.twistHom_inv_val GroupIso.Deg2.R2bStruct.invT_twistHom
  GroupIso.Deg2.R2bStruct.inv_conj GroupIso.Deg2.R2bStruct.chain_step
  GroupIso.Deg2.R2bStruct.twistEquiv GroupIso.Deg2.R2bStruct.twistEquiv_apply
  GroupIso.Deg2.R2bStruct.twistEquiv_mulVec GroupIso.Deg2.R2bStruct.twistEquiv_symm_mulVec

-- `Deg2/R2b/StructSel.lean`: the selected classical groups and `D → ∏_t T_t`.
#assert_proved GroupIso.Deg2.R2bStruct.polyOf GroupIso.Deg2.R2bStruct.aOf
  GroupIso.Deg2.R2bStruct.ξOf GroupIso.Deg2.R2bStruct.natOf GroupIso.Deg2.R2bStruct.sgOf
  GroupIso.Deg2.R2bStruct.wOf GroupIso.Deg2.R2bStruct.coords_eq GroupIso.Deg2.R2bStruct.loc_eq
  GroupIso.Deg2.R2bStruct.KOf GroupIso.Deg2.R2bStruct.selD GroupIso.Deg2.R2bStruct.ρs
  GroupIso.Deg2.R2bStruct.xs GroupIso.Deg2.R2bStruct.ρD GroupIso.Deg2.R2bStruct.ρD_mem
  GroupIso.Deg2.R2bStruct.ρD_eq GroupIso.Deg2.R2bStruct.selL GroupIso.Deg2.R2bStruct.selK
  GroupIso.Deg2.R2bStruct.selF GroupIso.Deg2.R2bStruct.s0 GroupIso.Deg2.R2bStruct.selFd
  GroupIso.Deg2.R2bStruct.selN GroupIso.Deg2.R2bStruct.selT GroupIso.Deg2.R2bStruct.Ξ
  GroupIso.Deg2.R2bStruct.Ξ_val GroupIso.Deg2.R2bStruct.selD_le GroupIso.Deg2.R2bStruct.selD_eq
  GroupIso.Deg2.R2bStruct.selD_le_localS GroupIso.Deg2.R2bStruct.factorQ_le_selD
  GroupIso.Deg2.R2bStruct.fac_disjoint GroupIso.Deg2.R2bStruct.fac_nodup
  GroupIso.Deg2.R2bStruct.selF_mem GroupIso.Deg2.R2bStruct.s0_mem
  GroupIso.Deg2.R2bStruct.selF_injective GroupIso.Deg2.R2bStruct.exists_selF
  GroupIso.Deg2.R2bStruct.selF_disjoint GroupIso.Deg2.R2bStruct.selF_lt
  GroupIso.Deg2.R2bStruct.selD_not_le_blockKer GroupIso.Deg2.R2bStruct.sel_getD
  GroupIso.Deg2.R2bStruct.natRep_sel GroupIso.Deg2.R2bStruct.xs_sel
  GroupIso.Deg2.R2bStruct.centralQuotCard_eq_range GroupIso.Deg2.R2bStruct.selT_spec
  GroupIso.Deg2.R2bStruct.exists_factorQ GroupIso.Deg2.R2bStruct.Ξ_surjective
  GroupIso.Deg2.R2bStruct.Rel GroupIso.Deg2.R2bStruct.rel_refl GroupIso.Deg2.R2bStruct.rel_step
  GroupIso.Deg2.R2bStruct.rel_chain GroupIso.Deg2.R2bStruct.relSub
  GroupIso.Deg2.R2bStruct.mem_relSub_of_ker GroupIso.Deg2.R2bStruct.chain_rel

-- `Deg2/R2b/StructBlock.lean`: a kept factor as a sum of natural and dual modules.
#assert_proved GroupIso.Deg2.R2bStruct.exists_coordEquiv GroupIso.Deg2.R2bStruct.coordEquiv_comm
  GroupIso.Deg2.R2bStruct.layer_exists GroupIso.Deg2.R2bStruct.exists_blockIdx
  GroupIso.Deg2.R2bStruct.flag_L_of GroupIso.Deg2.R2bStruct.flag_U_of
  GroupIso.Deg2.R2bStruct.layer_selected GroupIso.Deg2.R2bStruct.LIdx GroupIso.Deg2.R2bStruct.LY
  GroupIso.Deg2.R2bStruct.layerMap GroupIso.Deg2.R2bStruct.layerMap_apply
  GroupIso.Deg2.R2bStruct.layer_block_sum GroupIso.Deg2.R2bStruct.layerMap_eq_sum
  GroupIso.Deg2.R2bStruct.layerMap_indep GroupIso.Deg2.R2bStruct.layerMap_span
  GroupIso.Deg2.R2bStruct.sum_mulVec_smul GroupIso.Deg2.R2bStruct.coordMapAdd
  GroupIso.Deg2.R2bStruct.layerMap_comm GroupIso.Deg2.R2bStruct.block_equiv

-- `Deg2/R2b/StructMain.lean`: assembly.
#assert_proved GroupIso.Deg2.R2bStruct.conjMat GroupIso.Deg2.R2bStruct.conjMat_mulVec
  GroupIso.Deg2.R2bStruct.mat_ext_mulVec GroupIso.Deg2.R2bStruct.eq_conjMat
  GroupIso.Deg2.R2bStruct.natSum GroupIso.Deg2.R2bStruct.natSum_mul
  GroupIso.Deg2.R2bStruct.natSum_one GroupIso.Deg2.R2bStruct.conjHom
  GroupIso.Deg2.R2bStruct.conjHom_mulVec GroupIso.Deg2.R2bStruct.selected_structure_main

-- `transport:joint-core`, first part: now proved modulo `selected_index` only.
#assert_proved_modulo GroupIso.Deg2.R2.selected_classical [GroupIso.Deg2.R2b.selected_index]
#assert_proved_modulo GroupIso.Deg2.R2.prepared_of_kept [GroupIso.Deg2.R2b.selected_index]

end GroupIso.Verification
