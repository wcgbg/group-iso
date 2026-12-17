import GroupIso.Classical.Alg.ReprRedMain
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 3 of step P5, key `Cogen`: step 1 of `family:representation-reduction`
(`family:representation-reduction`), the explicit injective cogenerator. The statements
`Alg.reprRed_cogenerator_odd` and `Alg.reprRed_cogenerator_two` (moved, unchanged, to
`Classical/Alg/ReprRedCogen.lean`) are reduced to the computation of the cogenerator
(`W3Cogen.reprRed_oddModel_alg`, `W3Cogen.reprRed_twoModel_alg`); the
rest of the argument is proved in `Classical/Alg/Cogen/`. The odd case uses `family:odd-whole-hom`
(`family_odd_whole_hom`, reduced in `OddChar.lean`) through its statement.
-/

namespace GroupIso.Verification

-- `Cogen/Dual`: the contragredient of a basic module is basic.
#assert_proved GroupIso.Classical.W3Cogen.dualHom_dualHom
  GroupIso.Classical.W3Cogen.dualHom_comp_dualHom GroupIso.Classical.W3Cogen.twistDualHom_not
  GroupIso.Classical.W3Cogen.isBasicRep_dual

-- `Cogen/Odd`: the odd case apart from the construction (`H^1` transport, clause (ii) from the
-- explicit coordinates).
#assert_proved GroupIso.Classical.W3Cogen.h1QuotZero_of_isoAdd
  GroupIso.Classical.W3Cogen.h1QuotZero_of_comp_surj GroupIso.Classical.W3Cogen.finite_K
  GroupIso.Classical.W3Cogen.charP_K GroupIso.Classical.W3Cogen.sumPres_num_kind0
  GroupIso.Classical.W3Cogen.sumPres_den_kind0 GroupIso.Classical.W3Cogen.scalarRect_one
  GroupIso.Classical.W3Cogen.oddTargetModel_of_modelOK GroupIso.Classical.W3Cogen.OddModelFacts

-- `Cogen/PowBase`: finite powers of subquotients.
#assert_proved GroupIso.Classical.W3Cogen.PowData GroupIso.Classical.W3Cogen.PowData.ext_get
  GroupIso.Classical.W3Cogen.PowData.get_sum_put GroupIso.Classical.W3Cogen.PowData.sub
  GroupIso.Classical.W3Cogen.PowData.mem_sub GroupIso.Classical.W3Cogen.PowData.put_mem_sub
  GroupIso.Classical.W3Cogen.PowData.sum_put_mem_sub GroupIso.Classical.W3Cogen.PowData.sub_mono
  GroupIso.Classical.W3Cogen.PowData.sub_top GroupIso.Classical.W3Cogen.PowData.sub_inf
  GroupIso.Classical.W3Cogen.PowData.sub_sup GroupIso.Classical.W3Cogen.PowData.IsRep
  GroupIso.Classical.W3Cogen.PowData.put_rep GroupIso.Classical.W3Cogen.PowData.isInv
  GroupIso.Classical.W3Cogen.PowData.sub_le_fixedSub GroupIso.Classical.W3Cogen.PowData.h1
  GroupIso.Classical.W3Cogen.PowData.mapsAdd GroupIso.Classical.W3Cogen.PowData.isoVia
  GroupIso.Classical.W3Cogen.PowData.isoAdd

-- `Cogen/PowBlock`: block coordinates and block-diagonal matrices.
#assert_proved GroupIso.Classical.W3Cogen.blkGet GroupIso.Classical.W3Cogen.blkPut
  GroupIso.Classical.W3Cogen.blkGet_apply GroupIso.Classical.W3Cogen.blkGet_blkPut
  GroupIso.Classical.W3Cogen.sum_blkPut_blkGet GroupIso.Classical.W3Cogen.blkPow
  GroupIso.Classical.W3Cogen.blkPow_get GroupIso.Classical.W3Cogen.blkPow_put
  GroupIso.Classical.W3Cogen.blk_ext GroupIso.Classical.W3Cogen.blkMat
  GroupIso.Classical.W3Cogen.blkGet_mulVec GroupIso.Classical.W3Cogen.blkMat_mulVec_blkPut
  GroupIso.Classical.W3Cogen.blkMat_mul GroupIso.Classical.W3Cogen.blkMat_one
  GroupIso.Classical.W3Cogen.blkMatHom GroupIso.Classical.W3Cogen.blkGL
  GroupIso.Classical.W3Cogen.blkGL_val GroupIso.Classical.W3Cogen.finProd_val_div
  GroupIso.Classical.W3Cogen.finProd_val_mod GroupIso.Classical.W3Cogen.decFp_nil
  GroupIso.Classical.W3Cogen.decMat_blockDiagL GroupIso.Classical.W3Cogen.decVec_blockVecL
  GroupIso.Classical.W3Cogen.decMat_blockRowsL GroupIso.Classical.W3Cogen.spanVecs_pow

-- `Cogen/PowList`: lists repeated `s` times.
#assert_proved GroupIso.Classical.W3Cogen.rep GroupIso.Classical.W3Cogen.rep_succ
  GroupIso.Classical.W3Cogen.length_rep GroupIso.Classical.W3Cogen.getElem_rep
  GroupIso.Classical.W3Cogen.getElem_rep' GroupIso.Classical.W3Cogen.mem_rep
  GroupIso.Classical.W3Cogen.sum_map_rep GroupIso.Classical.W3Cogen.sum_take_rep

-- `Cogen/PowModels`: powers of the abstract target models.
#assert_proved GroupIso.Classical.W3Cogen.famE GroupIso.Classical.W3Cogen.famE_apply
  GroupIso.Classical.W3Cogen.famE_symm_apply GroupIso.Classical.W3Cogen.powFam
  GroupIso.Classical.W3Cogen.powFam_get GroupIso.Classical.W3Cogen.powFam_get_eq
  GroupIso.Classical.W3Cogen.powFam_sub_pi GroupIso.Classical.W3Cogen.powFam_get_map
  GroupIso.Classical.W3Cogen.powFam_isRep GroupIso.Classical.W3Cogen.powProd
  GroupIso.Classical.W3Cogen.powProd_sub GroupIso.Classical.W3Cogen.powData_sub_bot
  GroupIso.Classical.W3Cogen.homSumPow GroupIso.Classical.W3Cogen.homSumPowData
  GroupIso.Classical.W3Cogen.homAct GroupIso.Classical.W3Cogen.homSumPow_isRep
  GroupIso.Classical.W3Cogen.isoAdd_oddTargetModel_pow GroupIso.Classical.W3Cogen.binPow
  GroupIso.Classical.W3Cogen.binPowData GroupIso.Classical.W3Cogen.sqAct
  GroupIso.Classical.W3Cogen.matAct GroupIso.Classical.W3Cogen.binPow_isRep
  GroupIso.Classical.W3Cogen.isoAdd_binaryTargetModel_pow

-- `Cogen/PowModelPres`: powers of presented target models.
#assert_proved GroupIso.Classical.W3Cogen.ampCast GroupIso.Classical.W3Cogen.ampCast_trans
  GroupIso.Classical.W3Cogen.ampCast_self GroupIso.Classical.W3Cogen.ampCast_fam
  GroupIso.Classical.W3Cogen.repCast₁ GroupIso.Classical.W3Cogen.repCast₂
  GroupIso.Classical.W3Cogen.sAct GroupIso.Classical.W3Cogen.ampCast_sAct
  GroupIso.Classical.W3Cogen.ampCast_fam_sAct GroupIso.Classical.W3Cogen.ampCast_unflat
  GroupIso.Classical.W3Cogen.mem_num_cast GroupIso.Classical.W3Cogen.mem_den_cast
  GroupIso.Classical.W3Cogen.mem_scalar_cast GroupIso.Classical.W3Cogen.isBasicRep₁_cast
  GroupIso.Classical.W3Cogen.isBasicRep₂_cast GroupIso.Classical.W3Cogen.basicOK₁_cast
  GroupIso.Classical.W3Cogen.basicOK₂_cast GroupIso.Classical.W3Cogen.kindOK_cast
  GroupIso.Classical.W3Cogen.sqOK_cast GroupIso.Classical.W3Cogen.vget_blk
  GroupIso.Classical.W3Cogen.idx_lt GroupIso.Classical.W3Cogen.unflat_blk
  GroupIso.Classical.W3Cogen.powModel_s GroupIso.Classical.W3Cogen.powModel_dim
  GroupIso.Classical.W3Cogen.pos_of_powModel GroupIso.Classical.W3Cogen.mσ
  GroupIso.Classical.W3Cogen.mκ GroupIso.Classical.W3Cogen.mJ GroupIso.Classical.W3Cogen.mS
  GroupIso.Classical.W3Cogen.mσ_J GroupIso.Classical.W3Cogen.mκ_J GroupIso.Classical.W3Cogen.mJ_κσ
  GroupIso.Classical.W3Cogen.mS' GroupIso.Classical.W3Cogen.off_mJ
  GroupIso.Classical.W3Cogen.off_add_size_le GroupIso.Classical.W3Cogen.modelPow
  GroupIso.Classical.W3Cogen.modelPow_get GroupIso.Classical.W3Cogen.modelPow_sub_pi
  GroupIso.Classical.W3Cogen.get_unflat GroupIso.Classical.W3Cogen.unflat_zero

-- `Cogen/PowInst`: powers of presented subquotients.
#assert_proved GroupIso.Classical.W3Cogen.numOf_powQ GroupIso.Classical.W3Cogen.denOf_powQ
  GroupIso.Classical.W3Cogen.matMap_apply GroupIso.Classical.W3Cogen.blkGet_matMap
  GroupIso.Classical.W3Cogen.matRepZ_apply GroupIso.Classical.W3Cogen.blkGL_isRep
  GroupIso.Classical.W3Cogen.decMat_nil GroupIso.Classical.W3Cogen.decMat_powQ_act
  GroupIso.Classical.W3Cogen.presRep_powQ

-- `Cogen/PowModelOK`: the explicit target model of a power.
#assert_proved GroupIso.Classical.W3Cogen.powρ₁ GroupIso.Classical.W3Cogen.powρ₂
  GroupIso.Classical.W3Cogen.modelPow_isRep GroupIso.Classical.W3Cogen.modelPow_put_unflat
  GroupIso.Classical.W3Cogen.modelPow_num GroupIso.Classical.W3Cogen.modelPow_denPi
  GroupIso.Classical.W3Cogen.modelPow_relSub GroupIso.Classical.W3Cogen.modelPow_den
  GroupIso.Classical.W3Cogen.modelPow_sigma GroupIso.Classical.W3Cogen.modelOK_pow

-- `Cogen/PowMain`: the specification apart from `ι` passes to powers.
#assert_proved GroupIso.Classical.W3Cogen.length_flatMap_range
  GroupIso.Classical.W3Cogen.getElem_flatMap_range GroupIso.Classical.W3Cogen.kerSum
  GroupIso.Classical.W3Cogen.kerSum_apply GroupIso.Classical.W3Cogen.kerSum_range
  GroupIso.Classical.W3Cogen.exists_kerSum_iff GroupIso.Classical.W3Cogen.gKer
  GroupIso.Classical.W3Cogen.kerEmb_gKer GroupIso.Classical.W3Cogen.kerEmb_gKer_fin
  GroupIso.Classical.W3Cogen.kerEmb_cast GroupIso.Classical.W3Cogen.kerPow
  GroupIso.Classical.W3Cogen.length_kerPow GroupIso.Classical.W3Cogen.kJ
  GroupIso.Classical.W3Cogen.getElem_kerPow GroupIso.Classical.W3Cogen.kJ_surj
  GroupIso.Classical.W3Cogen.kerDim_kJ GroupIso.Classical.W3Cogen.mem_kerPow
  GroupIso.Classical.W3Cogen.kerSum_pow GroupIso.Classical.W3Cogen.kerSum_range_pow
  GroupIso.Classical.W3Cogen.kerPow_indep GroupIso.Classical.W3Cogen.matMap_blockDiagL_blkPut
  GroupIso.Classical.W3Cogen.kerPow_mapsAdd GroupIso.Classical.W3Cogen.kerPow_pi
  GroupIso.Classical.W3Cogen.powQ_dim GroupIso.Classical.W3Cogen.blkMat_scalarRect
  GroupIso.Classical.W3Cogen.specCore_powOut

-- The odd case apart from the construction, modulo `family:odd-whole-hom`.
#assert_proved_modulo GroupIso.Classical.W3Cogen.specCore_of_oddModelFacts
  [GroupIso.Classical.family_odd_whole_hom]

-- Step 1 of `family:representation-reduction`, reduced to the construction of the cogenerator.
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_odd
  [GroupIso.Classical.W3Cogen.reprRed_oddModel_alg, GroupIso.Classical.family_odd_whole_hom]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_two
  [GroupIso.Classical.W3Cogen.reprRed_twoModel_alg]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.Classical.W3Cogen.reprRed_oddModel_alg, GroupIso.Classical.W3Cogen.reprRed_twoModel_alg,
    GroupIso.Classical.family_odd_whole_hom]

end GroupIso.Verification
