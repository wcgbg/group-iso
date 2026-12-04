import GroupIso.Deg2.Cl.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 5, key `Cl`:

* Steps C3–C4 of the classical solver, the ambient matrix step `Deg2.W3Cl.cl_ambient`
  (Subsubsection `family:projected-equation-construction`), reduced in
  `Deg2/W5Cl/Glue.lean` (`W5Cl.cl_ambient_of_steps`) using three component algorithms:
  `W5Cl.cl_ambient_two` (characteristic `2`, algorithmic sub-step), `W5Cl.odd_shifts` (the
  scalar-shift tuples in odd characteristic, `family:projected-equation-construction`, algorithmic sub-step) and
  `W5Cl.matrix_tuple_coset_odd` (the paper's matrix tuple congruence coset over `F_p`, `p` odd,
  `linear:framework-reduction`, `linear:represented-algebra-outputs`, `W5Cl/OddMTC.lean`).
* The fixed-shift branch in odd characteristic, `W5Cl.odd_fixed` (`family:projected-equation-construction`), is proved
  from `W5Cl.matrix_tuple_coset_odd`: matrix tuple congruence on `W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p`
  whose tuple lists a basis of the forms preserved by `D` and the images of the two points under a
  basis of the `D`-equivariant maps from each summand of the target model.
* Proved: the index of `D` in the ambient group `gInv` in odd characteristic, `W5Cl.gInv_index`
  (`family:derived-filter-construction`, with `family:classical-characters`), in `Deg2/W5Cl/Index.lean`.
  It uses the odd-characteristic description of `Ω(Q)` (`Cited.taylor92_omega_odd`, already on
  `GroupIso.headline`) and the multiplicativity of the spinor norm (`Cited.taylor92_spinor_mul`),
  which `GroupIso.headline` now depends on.
-/

namespace GroupIso.Verification

-- `W5Cl/Defs`: the space `W⁺`, the action `gamM`, the ambient group `gInv` (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.WIdx GroupIso.W5Cl.pairBlk GroupIso.W5Cl.pairBlk_one
  GroupIso.W5Cl.pairBlk_mul GroupIso.W5Cl.gamM GroupIso.W5Cl.gamM_mul_inv GroupIso.W5Cl.gamM_inv_mul
  GroupIso.W5Cl.Pres GroupIso.W5Cl.DInv GroupIso.W5Cl.gInv GroupIso.W5Cl.grp_le_gInv
  GroupIso.W5Cl.ModelActs GroupIso.W5Cl.cast_val_add GroupIso.W5Cl.encStepIn

-- `W5Cl/WMat`: the pairing, the block projectors and `struct_of_pres` (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.lab GroupIso.W5Cl.Jm GroupIso.W5Cl.Cm GroupIso.W5Cl.Jm_mul_Jm
  GroupIso.W5Cl.Jm_transpose GroupIso.W5Cl.pres_Jm GroupIso.W5Cl.gamM_apply_ne
  GroupIso.W5Cl.Cm_comm_gamM GroupIso.W5Cl.pres_CmJm GroupIso.W5Cl.comm_of_pres
  GroupIso.W5Cl.apply_eq_zero_of_comm GroupIso.W5Cl.blkV GroupIso.W5Cl.blkD
  GroupIso.W5Cl.eq_fromBlocks_of_comm GroupIso.W5Cl.blk_Jm GroupIso.W5Cl.struct_of_pres
  GroupIso.W5Cl.dimL GroupIso.W5Cl.posL GroupIso.W5Cl.ιL GroupIso.W5Cl.blkL
  GroupIso.W5Cl.posL_injective GroupIso.W5Cl.lab_posL GroupIso.W5Cl.gamM_posL
  GroupIso.W5Cl.gamM_mul_ιL GroupIso.W5Cl.single GroupIso.W5Cl.gamM_single
  GroupIso.W5Cl.single_apply GroupIso.W5Cl.single_ne_zero

-- `W5Cl/Embed`: matrices over an extension field as forms over the prime field (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.dotForm GroupIso.W5Cl.dotForm_injective GroupIso.W5Cl.pairOf
  GroupIso.W5Cl.eq_zero_of_tau GroupIso.W5Cl.pairOf_injective GroupIso.W5Cl.pairOf_bijective
  GroupIso.W5Cl.dotForm_bijective GroupIso.W5Cl.alphaOf GroupIso.W5Cl.alphaOf_spec
  GroupIso.W5Cl.alphaOf_surjective GroupIso.W5Cl.alphaOf_intertwine GroupIso.W5Cl.betaOf
  GroupIso.W5Cl.tau_embed

-- `W5Cl/Coord`: prime-field coordinates of a summand of the target model.
#assert_proved GroupIso.W5Cl.cvec GroupIso.W5Cl.presCoord_eq GroupIso.W5Cl.Coord GroupIso.W5Cl.colS
  GroupIso.W5Cl.rowS GroupIso.W5Cl.divNat_fpf GroupIso.W5Cl.modNat_fpf
  GroupIso.W5Cl.fpf_divNat_modNat GroupIso.W5Cl.Coord_apply_col GroupIso.W5Cl.Coord_apply_row
  GroupIso.W5Cl.RcolM GroupIso.W5Cl.RrowM GroupIso.W5Cl.idx3 GroupIso.W5Cl.idx3_apply
  GroupIso.W5Cl.sum_idx3 GroupIso.W5Cl.sum_fpf GroupIso.W5Cl.colS_RcolM GroupIso.W5Cl.rowS_RrowM
  GroupIso.W5Cl.Coord_RcolM GroupIso.W5Cl.Coord_RrowM

-- `W5Cl/Rhat`: the action of `D` on a summand in prime-field coordinates.
#assert_proved GroupIso.W5Cl.castM GroupIso.W5Cl.gsM GroupIso.W5Cl.Cmat GroupIso.W5Cl.Rhat
  GroupIso.W5Cl.cvec_eq_flat GroupIso.W5Cl.castv_injective GroupIso.W5Cl.cvec_injective
  GroupIso.W5Cl.cvec_add GroupIso.W5Cl.Coord_injective GroupIso.W5Cl.castM_mulVec
  GroupIso.W5Cl.decMat_mulVec_cast GroupIso.W5Cl.natCard_K GroupIso.W5Cl.Cmat_spec
  GroupIso.W5Cl.Coord_Rhat GroupIso.W5Cl.matrix_ext_mulVec GroupIso.W5Cl.Rhat_mul
  GroupIso.W5Cl.Rhat_one

-- `W5Cl/Joint`: equivariant maps separate the points of a summand (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.natGL_of_lt GroupIso.W5Cl.blkL_some GroupIso.W5Cl.single_add
  GroupIso.W5Cl.row_mul_transpose GroupIso.W5Cl.col_mul GroupIso.W5Cl.presLin
  GroupIso.W5Cl.Coord_add GroupIso.W5Cl.Coord_zero GroupIso.W5Cl.exists_equivariant

-- `W5Cl/FixedAlg`: the list algorithm of the fixed-shift branch (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.defS GroupIso.W5Cl.sumN GroupIso.W5Cl.dN GroupIso.W5Cl.offV
  GroupIso.W5Cl.wN GroupIso.W5Cl.blkEnt GroupIso.W5Cl.gamStep GroupIso.W5Cl.gamEnt
  GroupIso.W5Cl.invsL GroupIso.W5Cl.gamL GroupIso.W5Cl.sysInvEnt GroupIso.W5Cl.sysInv
  GroupIso.W5Cl.reshapeL GroupIso.W5Cl.invForms GroupIso.W5Cl.degL GroupIso.W5Cl.transL
  GroupIso.W5Cl.cmatL GroupIso.W5Cl.rcolEnt GroupIso.W5Cl.rrowEnt GroupIso.W5Cl.rcolL
  GroupIso.W5Cl.rrowL GroupIso.W5Cl.ractL GroupIso.W5Cl.sysHomA GroupIso.W5Cl.sysHomB
  GroupIso.W5Cl.sysHomEnt GroupIso.W5Cl.sysHom GroupIso.W5Cl.homKer GroupIso.W5Cl.applyStep
  GroupIso.W5Cl.applyEnt GroupIso.W5Cl.applyHom GroupIso.W5Cl.sliceL GroupIso.W5Cl.offM
  GroupIso.W5Cl.dataPair GroupIso.W5Cl.dataS GroupIso.W5Cl.mtcInst GroupIso.W5Cl.prL
  GroupIso.W5Cl.fixedAlg

-- `W5Cl/FixedPolyTime`: its polynomial-time certificate.
#assert_proved GroupIso.W5Cl.o_model GroupIso.W5Cl.o_toModel GroupIso.W5Cl.m_summands
  GroupIso.W5Cl.dN_polyTime GroupIso.W5Cl.dN_polyTime' GroupIso.W5Cl.sumN_polyTime'
  GroupIso.W5Cl.offV_polyTime GroupIso.W5Cl.offV_polyTime' GroupIso.W5Cl.wN_polyTime'
  GroupIso.W5Cl.encBlk GroupIso.W5Cl.blkEnt_polyTime GroupIso.W5Cl.blkEnt_polyTime'
  GroupIso.W5Cl.gamStepQ GroupIso.W5Cl.gamStepQ_polyTime GroupIso.W5Cl.gamFold_polyTime
  GroupIso.W5Cl.gamEnt_eq GroupIso.W5Cl.gamEnt_polyTime GroupIso.W5Cl.gamEnt_polyTime'
  GroupIso.W5Cl.invsL_polyTime GroupIso.W5Cl.invsL_polyTime' GroupIso.W5Cl.gamL_polyTime
  GroupIso.W5Cl.gamL_polyTime' GroupIso.W5Cl.sysInvEnt_polyTime GroupIso.W5Cl.sysInvEnt_polyTime'
  GroupIso.W5Cl.sysInv_polyTime GroupIso.W5Cl.reshapeL_polyTime GroupIso.W5Cl.reshapeL_polyTime'
  GroupIso.W5Cl.kernel_polyTime' GroupIso.W5Cl.invForms_polyTime GroupIso.W5Cl.transL_polyTime
  GroupIso.W5Cl.transL_polyTime' GroupIso.W5Cl.cmatL_polyTime GroupIso.W5Cl.cmatL_polyTime'
  GroupIso.W5Cl.rcolEnt_polyTime GroupIso.W5Cl.rrowEnt_polyTime GroupIso.W5Cl.rcolEnt_polyTime'
  GroupIso.W5Cl.rrowEnt_polyTime' GroupIso.W5Cl.rcolL_polyTime GroupIso.W5Cl.rrowL_polyTime
  GroupIso.W5Cl.rcolL_polyTime' GroupIso.W5Cl.rrowL_polyTime' GroupIso.W5Cl.sumPres_tup
  GroupIso.W5Cl.sp_a' GroupIso.W5Cl.sp_b' GroupIso.W5Cl.sp_deg' GroupIso.W5Cl.sp_src₁'
  GroupIso.W5Cl.sp_coord₁' GroupIso.W5Cl.sp_src₂' GroupIso.W5Cl.sp_coord₂'
  GroupIso.W5Cl.ractL_polyTime GroupIso.W5Cl.ractL_polyTime' GroupIso.W5Cl.sysHomA_polyTime
  GroupIso.W5Cl.sysHomB_polyTime GroupIso.W5Cl.sysHomA_polyTime' GroupIso.W5Cl.sysHomB_polyTime'
  GroupIso.W5Cl.sysHomEnt_polyTime GroupIso.W5Cl.sysHomEnt_polyTime' GroupIso.W5Cl.homKer_polyTime
  GroupIso.W5Cl.homKer_polyTime' GroupIso.W5Cl.applyStepQ GroupIso.W5Cl.encApp
  GroupIso.W5Cl.applyStepQ_polyTime GroupIso.W5Cl.applyEnt_polyTime GroupIso.W5Cl.applyEnt_polyTime'
  GroupIso.W5Cl.applyHom_polyTime GroupIso.W5Cl.applyHom_polyTime' GroupIso.W5Cl.sliceL_polyTime
  GroupIso.W5Cl.sliceL_polyTime' GroupIso.W5Cl.sizeS_polyTime GroupIso.W5Cl.offM_polyTime
  GroupIso.W5Cl.offM_polyTime' GroupIso.W5Cl.dataPair_polyTime GroupIso.W5Cl.dataPair_polyTime'
  GroupIso.W5Cl.encDataIn GroupIso.W5Cl.dataS_polyTime GroupIso.W5Cl.prL_polyTime
  GroupIso.W5Cl.mtcInst_polyTime GroupIso.W5Cl.fixedAlg_polyTime

-- `W5Cl/FixedIdx`: the list coordinates of `W⁺` and the decoding of the generator action.
#assert_proved GroupIso.W5Cl.sumN_eq GroupIso.W5Cl.sumN_take_succ GroupIso.W5Cl.offV_succ
  GroupIso.W5Cl.offV_of_le GroupIso.W5Cl.offV_le_succ GroupIso.W5Cl.offV_mono
  GroupIso.W5Cl.offV_le_total GroupIso.W5Cl.block_unique GroupIso.W5Cl.block_lt GroupIso.W5Cl.eW
  GroupIso.W5Cl.eW_lt GroupIso.W5Cl.eW_injective GroupIso.W5Cl.card_WIdx GroupIso.W5Cl.eWEquiv
  GroupIso.W5Cl.eWEquiv_apply GroupIso.W5Cl.inV_iff GroupIso.W5Cl.inD_iff GroupIso.W5Cl.eW_inr_ne
  GroupIso.W5Cl.blkEnt_eW GroupIso.W5Cl.gamFold_cast GroupIso.W5Cl.decFp_elt
  GroupIso.W5Cl.gamEnt_decode

-- `W5Cl/FixedDecode`: decoding of the linear systems.
#assert_proved GroupIso.W5Cl.reshapeM GroupIso.W5Cl.ggM GroupIso.W5Cl.reshapeM_ggM
  GroupIso.W5Cl.reshapeM_injective GroupIso.W5Cl.reshapeM_add GroupIso.W5Cl.reshapeM_smul
  GroupIso.W5Cl.reshapeE GroupIso.W5Cl.reshapeE_apply GroupIso.W5Cl.cast_sub_md
  GroupIso.W5Cl.cast_pred GroupIso.W5Cl.beq_cast GroupIso.W5Cl.sysInv_entry GroupIso.W5Cl.sysInv_ker
  GroupIso.W5Cl.phiM GroupIso.W5Cl.sysHom_entry GroupIso.W5Cl.sysHom_ker
  GroupIso.W5Cl.applyFold_cast GroupIso.W5Cl.applyHom_decode GroupIso.W5Cl.reshapeL_decode

-- `W5Cl/FixedData`: decoding of the action on a summand.
#assert_proved GroupIso.W5Cl.dim_eq_of_basicOK GroupIso.W5Cl.coordMat_isUnit
  GroupIso.W5Cl.transL_decode GroupIso.W5Cl.castM_eq GroupIso.W5Cl.cmatL_decode
  GroupIso.W5Cl.rcolL_decode GroupIso.W5Cl.rrowL_decode GroupIso.W5Cl.ractL_decode

-- `W5Cl/FixedSpec`: the preserved forms and the structure of the solutions.
#assert_proved GroupIso.W5Cl.Γw GroupIso.W5Cl.Γw_mul GroupIso.W5Cl.Γw_one GroupIso.W5Cl.Γw_inv
  GroupIso.W5Cl.toσ GroupIso.W5Cl.toW GroupIso.W5Cl.toσ_toW GroupIso.W5Cl.toW_toσ
  GroupIso.W5Cl.toσ_mul GroupIso.W5Cl.toσ_transpose GroupIso.W5Cl.toσ_Γw GroupIso.W5Cl.toσ_smul
  GroupIso.W5Cl.toσ_injective GroupIso.W5Cl.pres_toσ_iff GroupIso.W5Cl.gamL_decode
  GroupIso.W5Cl.genElt GroupIso.W5Cl.genElt_apply GroupIso.W5Cl.genElt_mem
  GroupIso.W5Cl.grp_induction GroupIso.W5Cl.pres_inv GroupIso.W5Cl.Γw_isUnit
  GroupIso.W5Cl.pres_of_gens GroupIso.W5Cl.gamsL GroupIso.W5Cl.gamsL_decode GroupIso.W5Cl.genSet_iff
  GroupIso.W5Cl.reshapeM_kernel GroupIso.W5Cl.invForms_pres GroupIso.W5Cl.pres_of_invForms
  GroupIso.W5Cl.dinv_toW GroupIso.W5Cl.sol_struct

-- `W5Cl/FixedHom`: the computed equivariant maps and the data equations of a summand.
#assert_proved GroupIso.W5Cl.rect_ext GroupIso.W5Cl.toW_mul GroupIso.W5Cl.homKerS
  GroupIso.W5Cl.racts_decode GroupIso.W5Cl.homKer_equivariant GroupIso.W5Cl.homKer_separates
  GroupIso.W5Cl.data_iff

-- `W5Cl/FixedMain`: the target model summand by summand; solutions of the instance.
#assert_proved GroupIso.W5Cl.offM_eq GroupIso.W5Cl.off_add_size_le GroupIso.W5Cl.sliceL_getD
  GroupIso.W5Cl.unflat_fst GroupIso.W5Cl.rep_iff GroupIso.W5Cl.append_iff GroupIso.W5Cl.pairs_iff
  GroupIso.W5Cl.formsL GroupIso.W5Cl.dataL GroupIso.W5Cl.solSet_iff GroupIso.W5Cl.autSet_iff

-- `W5Cl/FixedFinal`: correctness of the fixed-shift branch (`fixedAlg_spec`).
#assert_proved GroupIso.W5Cl.mem_dataL GroupIso.W5Cl.dataPair_decode GroupIso.W5Cl.smul_pres
  GroupIso.W5Cl.data_cond_iff GroupIso.W5Cl.StrF GroupIso.W5Cl.hOf GroupIso.W5Cl.εOf
  GroupIso.W5Cl.hOf_spec GroupIso.W5Cl.Γw_T GroupIso.W5Cl.Γw_injective GroupIso.W5Cl.smul_Γw_unique
  GroupIso.W5Cl.strF_mul GroupIso.W5Cl.hOf_mul GroupIso.W5Cl.strF_Γw GroupIso.W5Cl.hOf_Γw
  GroupIso.W5Cl.strF_one GroupIso.W5Cl.hOf_one GroupIso.W5Cl.prL_decode GroupIso.W5Cl.wf_reshapeL
  GroupIso.W5Cl.mtcInst_valid GroupIso.W5Cl.forall₂_and_mem GroupIso.W5Cl.solSet_autSet
  GroupIso.W5Cl.solSet_mul GroupIso.W5Cl.ΓwU GroupIso.W5Cl.strF_inv GroupIso.W5Cl.hOf_inv
  GroupIso.W5Cl.fixedAlg_spec

-- `W5Cl/OddMTC`: validity of the odd-characteristic matrix tuple congruence instances.
#assert_proved GroupIso.W5Cl.ValidFpOdd

-- `W5Cl/Index`: the index of `D` in `gInv`, odd characteristic (`family:derived-filter-construction`).
#assert_proved GroupIso.W5Cl.addMat GroupIso.W5Cl.addMat_mulVec GroupIso.W5Cl.addBil
  GroupIso.W5Cl.addGram GroupIso.W5Cl.addGram_apply GroupIso.W5Cl.matrix_eq_of_form
  GroupIso.W5Cl.matrix_eq_of_mulVec GroupIso.W5Cl.mulVec_dotProduct' GroupIso.W5Cl.form_mulVec
  GroupIso.W5Cl.single_injective GroupIso.W5Cl.pres_single_iff GroupIso.W5Cl.pres_comm_iff
  GroupIso.W5Cl.pres_form_iff GroupIso.W5Cl.bform GroupIso.W5Cl.bform_add_left
  GroupIso.W5Cl.bform_add_right GroupIso.W5Cl.bform_full GroupIso.W5Cl.mem_full_of_bform
  GroupIso.W5Cl.index_le_of_fun' GroupIso.W5Cl.index_derived_full_odd
  GroupIso.W5Cl.eq_zero_of_forall_addHom GroupIso.W5Cl.tAct GroupIso.W5Cl.tAct_add
  GroupIso.W5Cl.tAct_mul GroupIso.W5Cl.tAct_one GroupIso.W5Cl.Inter GroupIso.W5Cl.act_of_mem
  GroupIso.W5Cl.mulHom GroupIso.W5Cl.formHom GroupIso.W5Cl.dInv_mul GroupIso.W5Cl.dInv_form
  GroupIso.W5Cl.tAct_smul GroupIso.W5Cl.tAct_bform GroupIso.W5Cl.two_ne_zero_of_charP
  GroupIso.W5Cl.exists_full GroupIso.W5Cl.two_card_le GroupIso.W5Cl.gInv_index_of_valid
#assert_proved GroupIso.W5Cl.gInv_index

-- `W5Cl/Steps`: the fixed-shift branch in odd characteristic, from `matrix_tuple_coset_odd`.
#assert_proved_modulo GroupIso.W5Cl.odd_fixed [GroupIso.W5Cl.matrix_tuple_coset_odd]

-- `W5Cl/Glue`: accessors and helpers of the reduction of `cl_ambient`.
#assert_proved GroupIso.W5Cl.sizeL GroupIso.W5Cl.sizeL_polyTime GroupIso.W5Cl.mdimL
  GroupIso.W5Cl.mdimL_eq GroupIso.W5Cl.mdimL_polyTime GroupIso.W5Cl.modelVec GroupIso.W5Cl.vget_add
  GroupIso.W5Cl.unflat_add GroupIso.W5Cl.unflat_neg GroupIso.W5Cl.isoVia_iff
  GroupIso.W5Cl.den_eq_relSub GroupIso.W5Cl.snd_eq_zero_of_num GroupIso.W5Cl.snd_eq_zero_of_sigma
  GroupIso.W5Cl.branches_union GroupIso.W5Cl.oddAm GroupIso.W5Cl.oddAm_polyTime

-- The reduction of the ambient matrix step.
#assert_proved_modulo GroupIso.W5Cl.cl_ambient_of_steps
  [GroupIso.W5Cl.cl_ambient_two, GroupIso.W5Cl.odd_shifts, GroupIso.W5Cl.matrix_tuple_coset_odd]
#assert_proved_modulo GroupIso.Deg2.W3Cl.cl_ambient
  [GroupIso.W5Cl.cl_ambient_two, GroupIso.W5Cl.odd_shifts, GroupIso.W5Cl.matrix_tuple_coset_odd]
#assert_proved_modulo GroupIso.Deg2.W3Cl.cl_projected_mat
  [GroupIso.W5Cl.cl_ambient_two, GroupIso.W5Cl.odd_shifts, GroupIso.W5Cl.matrix_tuple_coset_odd]
#assert_proved_modulo GroupIso.Deg2.Cl.cl_projected
  [GroupIso.W5Cl.cl_ambient_two, GroupIso.W5Cl.odd_shifts, GroupIso.W5Cl.matrix_tuple_coset_odd]

end GroupIso.Verification
