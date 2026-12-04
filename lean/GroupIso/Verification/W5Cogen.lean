import GroupIso.Classical.Alg.Cogen.W5.CrossProof
import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Classical.OddChainInj
import GroupIso.Classical.Alg.Cogen.W5.OddAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 5, key `Cogen`: step 1 of `family:representation-reduction`
(`family:representation-reduction`), the explicit injective cogenerator, odd characteristic.
`W3Cogen.oddModel_of_fieldData` is reduced to the embeddings of the chain injectives in the
universal model (`W5Cogen.univEmb_chain`, proved in wave 6): the universal model is
computed in polynomial time and is an odd-characteristic target model in explicit coordinates
containing `M` (`W5Cogen.oddModel_univ_alg` modulo `univEmb_chain`, `Cogen/W5/Univ*`), and the
cogeneration of `Q = N/P` by a model containing the universal model is proved (`Classical/Alg/Cogen/W5/`) from `family:odd-image` and the chain
injectives of `family:chain-injectives`. The elementary sub-step `W4OddR.crossFactor_semisimple`
(products of basic modules of distinct factors are semisimple, used by `W4OddR.homSum_decomp`) is
proved (`Cogen/W5/CrossSep`, `Cogen/W5/CrossProof`), so `family:chain-injectives` is proved.
The characteristic-two model is assembled in `Classical/Alg/ReprRedCogen.lean`.
-/

namespace GroupIso.Verification

-- `Cogen/W5/Univ`: detection by the universal model, for a decomposed `HomSum`.
#assert_proved GroupIso.Classical.W4OddR.divSet GroupIso.Classical.W4OddR.divIdx
  GroupIso.Classical.W4OddR.divIdx_injective GroupIso.Classical.W4OddR.divIdx_dvd
  GroupIso.Classical.W4OddR.exists_divIdx GroupIso.Classical.W4OddR.UnivDetect
  GroupIso.Classical.W4OddR.univ_of_decomp

-- `Cogen/W5/MHom`, `Cogen/W5/MSum`: the input module as a `HomSum` (`family:representation-reduction`).
#assert_proved GroupIso.Classical.W5Cogen.compOff GroupIso.Classical.W5Cogen.compOff_zero
  GroupIso.Classical.W5Cogen.compOff_cons_succ GroupIso.Classical.W5Cogen.shapeDim_cons
  GroupIso.Classical.W5Cogen.compOff_add_lt GroupIso.Classical.W5Cogen.vget_castAdd
  GroupIso.Classical.W5Cogen.vget_natAdd GroupIso.Classical.W5Cogen.blockSum_mulVec_castAdd
  GroupIso.Classical.W5Cogen.blockSum_mulVec_natAdd GroupIso.Classical.W5Cogen.shapeMat_mulVec_blk
  GroupIso.Classical.W5Cogen.kron_mulVec_finProd GroupIso.Classical.W5Cogen.kron_apply_finProd'
  GroupIso.Classical.W5Cogen.kron_one_mulVec GroupIso.Classical.W5Cogen.kron_kron_mulVec
  GroupIso.Classical.W5Cogen.natGL_apply' GroupIso.Classical.W5Cogen.facRep
  GroupIso.Classical.W5Cogen.cA GroupIso.Classical.W5Cogen.cB GroupIso.Classical.W5Cogen.compY
  GroupIso.Classical.W5Cogen.compX GroupIso.Classical.W5Cogen.compDim_eq
  GroupIso.Classical.W5Cogen.factorMat_eq GroupIso.Classical.W5Cogen.compMat_mulVec
  GroupIso.Classical.W5Cogen.exists_blk GroupIso.Classical.W5Cogen.sum_fin_getElem
  GroupIso.Classical.W5Cogen.isBasicRep_natGL GroupIso.Classical.W5Cogen.isBasicRep_facRep
  GroupIso.Classical.W5Cogen.isBasicRep_compY GroupIso.Classical.W5Cogen.isBasicRep_compX
  GroupIso.Classical.W5Cogen.mHomSum GroupIso.Classical.W5Cogen.mFun
  GroupIso.Classical.W5Cogen.length_le_two GroupIso.Classical.W5Cogen.idx_lt
  GroupIso.Classical.W5Cogen.mFun_injective GroupIso.Classical.W5Cogen.card_B
  GroupIso.Classical.W5Cogen.mEquiv GroupIso.Classical.W5Cogen.mEquiv_apply
  GroupIso.Classical.W5Cogen.mEquiv_repM

-- `Cogen/W5/Glue`: generators, matrices of additive maps.
#assert_proved GroupIso.Classical.W5Cogen.IsGen GroupIso.Classical.W5Cogen.UnivEmb
  GroupIso.Classical.W5Cogen.exists_mat_of_addHom GroupIso.Classical.W5Cogen.exists_isGen

-- `Cogen/W5/CrossSep`: commuting semisimple actions over a finite field (separability elements).
#assert_proved GroupIso.Classical.W5Cogen.HasSep GroupIso.Classical.W5Cogen.HasSep.of_algEquiv
  GroupIso.Classical.W5Cogen.HasSep.pi GroupIso.Classical.W5Cogen.HasSep.matrix
  GroupIso.Classical.W5Cogen.hasSep_field GroupIso.Classical.W5Cogen.hasSep_of_isSemisimpleRing
  GroupIso.Classical.W5Cogen.exists_compl_of_hasSep
  GroupIso.Classical.W5Cogen.isSemisimpleRing_of_subalgebra
  GroupIso.Classical.W5Cogen.mem_of_adjoin GroupIso.Classical.W5Cogen.comm_of_adjoin
  GroupIso.Classical.W5Cogen.isSemisimpleModule_adjoin
  GroupIso.Classical.W5Cogen.exists_compl_of_commuting
  GroupIso.Classical.W5Cogen.splits_of_commuting' GroupIso.Classical.W5Cogen.splits_of_commuting

-- `Cogen/W5/CrossProof`: products of basic modules of distinct factors are semisimple
-- (`family:odd-image`), hence the decomposition of a `HomSum` and
-- `family:chain-injectives` (`family:matrix-enveloping-algebras-injective-quotients`).
#assert_proved GroupIso.Classical.W5Cogen.sumSimple_rect_basic
  GroupIso.Classical.W5Cogen.crossFactor_ss GroupIso.Classical.W4OddR.crossFactor_semisimple
  GroupIso.Classical.W4OddR.summand_decomp GroupIso.Classical.W4OddR.homSum_decomp
  GroupIso.Classical.W4OddR.embeds_of_odd_image GroupIso.Classical.chain_injectives_embedding
  GroupIso.Classical.family_chain_injectives

-- Detection and cogeneration by the universal model (`family:matrix-enveloping-algebras-injective-quotients`, `family:representation-reduction`).
#assert_proved GroupIso.Classical.W4OddR.univ_detect
  GroupIso.Classical.W5Cogen.cogenerates_of_univEmb

-- `Cogen/W5/UnivDefs`: the universal model as lists (`family:representation-reduction`, `family:odd-target-models`, `family:chain-injectives`).
#assert_proved GroupIso.Classical.W5Cogen.chainZ GroupIso.Classical.W5Cogen.chainT
  GroupIso.Classical.W5Cogen.extShape GroupIso.Classical.W5Cogen.idxL
  GroupIso.Classical.W5Cogen.dualL GroupIso.Classical.W5Cogen.cAL GroupIso.Classical.W5Cogen.cBL
  GroupIso.Classical.W5Cogen.src1L GroupIso.Classical.W5Cogen.src2L
  GroupIso.Classical.W5Cogen.compDimL GroupIso.Classical.W5Cogen.colOffL
  GroupIso.Classical.W5Cogen.placeL GroupIso.Classical.W5Cogen.fdE
  GroupIso.Classical.W5Cogen.shapeSumL GroupIso.Classical.W5Cogen.chainSumL
  GroupIso.Classical.W5Cogen.shapeTL GroupIso.Classical.W5Cogen.chainEntry
  GroupIso.Classical.W5Cogen.chainRow GroupIso.Classical.W5Cogen.chainTL
  GroupIso.Classical.W5Cogen.thetaL GroupIso.Classical.W5Cogen.sumsL
  GroupIso.Classical.W5Cogen.tblksL GroupIso.Classical.W5Cogen.pairsL
  GroupIso.Classical.W5Cogen.dimIL GroupIso.Classical.W5Cogen.numVecsL
  GroupIso.Classical.W5Cogen.vecPowL GroupIso.Classical.W5Cogen.vecPowCL
  GroupIso.Classical.W5Cogen.vecScalL GroupIso.Classical.W5Cogen.addVL
  GroupIso.Classical.W5Cogen.powVecsL GroupIso.Classical.W5Cogen.den1L
  GroupIso.Classical.W5Cogen.den2L GroupIso.Classical.W5Cogen.den3L
  GroupIso.Classical.W5Cogen.denVecsL GroupIso.Classical.W5Cogen.placeRowsL
  GroupIso.Classical.W5Cogen.toModelL GroupIso.Classical.W5Cogen.mulVecRL
  GroupIso.Classical.W5Cogen.modelL GroupIso.Classical.W5Cogen.modIL
  GroupIso.Classical.W5Cogen.univOut

-- `Cogen/W5/UnivPoly`: the universal model in polynomial time.
#assert_proved GroupIso.Classical.W5Cogen.encF3 GroupIso.Classical.W5Cogen.encFE
  GroupIso.Classical.W5Cogen.idxL_polyTime GroupIso.Classical.W5Cogen.dualL_polyTime
  GroupIso.Classical.W5Cogen.fdE_polyTime GroupIso.Classical.W5Cogen.unitVec_polyTime''
  GroupIso.Classical.W5Cogen.idxL_polyTime' GroupIso.Classical.W5Cogen.dualL_polyTime'
  GroupIso.Classical.W5Cogen.fdE_polyTime' GroupIso.Classical.W5Cogen.unitVec_polyTime'''
  GroupIso.Classical.W5Cogen.cAL_polyTime GroupIso.Classical.W5Cogen.cBL_polyTime
  GroupIso.Classical.W5Cogen.src1L_polyTime GroupIso.Classical.W5Cogen.src2L_polyTime
  GroupIso.Classical.W5Cogen.chainEntry_polyTime GroupIso.Classical.W5Cogen.cAL_polyTime'
  GroupIso.Classical.W5Cogen.cBL_polyTime' GroupIso.Classical.W5Cogen.src1L_polyTime'
  GroupIso.Classical.W5Cogen.src2L_polyTime' GroupIso.Classical.W5Cogen.chainEntry_polyTime'
  GroupIso.Classical.W5Cogen.chainRow_polyTime' GroupIso.Classical.W5Cogen.compDimL_polyTime
  GroupIso.Classical.W5Cogen.compDimL_polyTime' GroupIso.Classical.W5Cogen.colOffL_polyTime
  GroupIso.Classical.W5Cogen.placeL_polyTime GroupIso.Classical.W5Cogen.shapeSumL_tuple
  GroupIso.Classical.W5Cogen.chainSumL_tuple GroupIso.Classical.W5Cogen.sumPres_symm_polyTime
  GroupIso.Classical.W5Cogen.colOffL_polyTime' GroupIso.Classical.W5Cogen.placeL_polyTime'
  GroupIso.Classical.W5Cogen.sumPres_symm_polyTime' GroupIso.Classical.W5Cogen.shapeSumL_polyTime
  GroupIso.Classical.W5Cogen.chainSumL_polyTime GroupIso.Classical.W5Cogen.shapeTL_polyTime
  GroupIso.Classical.W5Cogen.chainTL_polyTime GroupIso.Classical.W5Cogen.thetaL_polyTime
  GroupIso.Classical.W5Cogen.vecPowL_polyTime GroupIso.Classical.W5Cogen.vecPowCL_polyTime
  GroupIso.Classical.W5Cogen.vecScalL_polyTime GroupIso.Classical.W5Cogen.addVL_polyTime
  GroupIso.Classical.W5Cogen.mulVecRL_polyTime GroupIso.Classical.W5Cogen.modelMk_polyTime
  GroupIso.Classical.W5Cogen.shapeSumL_polyTime' GroupIso.Classical.W5Cogen.chainSumL_polyTime'
  GroupIso.Classical.W5Cogen.shapeTL_polyTime' GroupIso.Classical.W5Cogen.chainTL_polyTime'
  GroupIso.Classical.W5Cogen.thetaL_polyTime' GroupIso.Classical.W5Cogen.vecPowL_polyTime'
  GroupIso.Classical.W5Cogen.vecPowCL_polyTime' GroupIso.Classical.W5Cogen.vecScalL_polyTime'
  GroupIso.Classical.W5Cogen.addVL_polyTime' GroupIso.Classical.W5Cogen.mulVecRL_polyTime'
  GroupIso.Classical.W5Cogen.modelMk_polyTime' GroupIso.Classical.W5Cogen.UIn
  GroupIso.Classical.W5Cogen.encUIn GroupIso.Classical.W5Cogen.extShape_polyTime
  GroupIso.Classical.W5Cogen.extShape_polyTime' GroupIso.Classical.W5Cogen.sumsL_polyTime
  GroupIso.Classical.W5Cogen.tblksL_polyTime GroupIso.Classical.W5Cogen.pairsL_polyTime
  GroupIso.Classical.W5Cogen.dimIL_polyTime GroupIso.Classical.W5Cogen.sumsL_polyTime'
  GroupIso.Classical.W5Cogen.tblksL_polyTime' GroupIso.Classical.W5Cogen.pairsL_polyTime'
  GroupIso.Classical.W5Cogen.dimIL_polyTime' GroupIso.Classical.W5Cogen.numVecsL_polyTime
  GroupIso.Classical.W5Cogen.powVecsL_polyTime GroupIso.Classical.W5Cogen.powVecsL_polyTime'
  GroupIso.Classical.W5Cogen.den1L_polyTime GroupIso.Classical.W5Cogen.den2L_polyTime
  GroupIso.Classical.W5Cogen.den3L_polyTime GroupIso.Classical.W5Cogen.placeRowsL_polyTime
  GroupIso.Classical.W5Cogen.den1L_polyTime' GroupIso.Classical.W5Cogen.den2L_polyTime'
  GroupIso.Classical.W5Cogen.den3L_polyTime' GroupIso.Classical.W5Cogen.placeRowsL_polyTime'
  GroupIso.Classical.W5Cogen.denVecsL_polyTime GroupIso.Classical.W5Cogen.toModelL_polyTime
  GroupIso.Classical.W5Cogen.modelL_polyTime GroupIso.Classical.W5Cogen.univOutT
  GroupIso.Classical.W5Cogen.univOutT_polyTime GroupIso.Classical.W5Cogen.equivTuple_univOut
  GroupIso.Classical.W5Cogen.univOut_polyTime

-- `Cogen/W5/UnivBlock`: block calculus, decoding, explicit isomorphisms from exact maps.
#assert_proved GroupIso.Classical.W5Cogen.compOff_succ GroupIso.Classical.W5Cogen.compOff_mono
  GroupIso.Classical.W5Cogen.compOff_add_le GroupIso.Classical.W5Cogen.compOff_length
  GroupIso.Classical.W5Cogen.blkV GroupIso.Classical.W5Cogen.placeV
  GroupIso.Classical.W5Cogen.vget_of_lt GroupIso.Classical.W5Cogen.vget_of_le
  GroupIso.Classical.W5Cogen.vget_add GroupIso.Classical.W5Cogen.vget_sub
  GroupIso.Classical.W5Cogen.vget_zero GroupIso.Classical.W5Cogen.vget_smul
  GroupIso.Classical.W5Cogen.vget_sum GroupIso.Classical.W5Cogen.blkV_placeV
  GroupIso.Classical.W5Cogen.ext_blkV GroupIso.Classical.W5Cogen.blkV_add
  GroupIso.Classical.W5Cogen.blkV_zero GroupIso.Classical.W5Cogen.blkV_smul
  GroupIso.Classical.W5Cogen.blkHom GroupIso.Classical.W5Cogen.placeV_add
  GroupIso.Classical.W5Cogen.placeV_zero GroupIso.Classical.W5Cogen.placeV_smul
  GroupIso.Classical.W5Cogen.placeHom GroupIso.Classical.W5Cogen.blkV_shapeMat
  GroupIso.Classical.W5Cogen.decFp_nil GroupIso.Classical.W5Cogen.decVec_placeL
  GroupIso.Classical.W5Cogen.decFp_getD_of_length_le GroupIso.Classical.W5Cogen.decFp_cast
  GroupIso.Classical.W5Cogen.decVec_addVL GroupIso.Classical.W5Cogen.decVec_mulVecRL
  GroupIso.Classical.W5Cogen.sum_range_add_le GroupIso.Classical.W5Cogen.getD_flatMap_range
  GroupIso.Classical.W5Cogen.length_flatMap_range GroupIso.Classical.W5Cogen.isoVia_of_exact

-- `Cogen/W5/UnivInst`: the extended instance (shape `M ⊕ chainZ t`).
#assert_proved GroupIso.Classical.W5Cogen.cAL_toT GroupIso.Classical.W5Cogen.cBL_toT
  GroupIso.Classical.W5Cogen.compDimL_toT GroupIso.Classical.W5Cogen.extZ
  GroupIso.Classical.W5Cogen.shapeT_chainZ GroupIso.Classical.W5Cogen.extShape_eq
  GroupIso.Classical.W5Cogen.length_extZ GroupIso.Classical.W5Cogen.mem_chainZ
  GroupIso.Classical.W5Cogen.extZ_getElem_shape GroupIso.Classical.W5Cogen.extZ_getElem_chain
  GroupIso.Classical.W5Cogen.length_le_two_extZ GroupIso.Classical.W5Cogen.factors_extZ
  GroupIso.Classical.W5Cogen.colOffL_eq GroupIso.Classical.W5Cogen.dimIL_eq
  GroupIso.Classical.W5Cogen.spanVecs_nil GroupIso.Classical.W5Cogen.extInst
  GroupIso.Classical.W5Cogen.extInst_valid GroupIso.Classical.W5Cogen.extInst_D
  GroupIso.Classical.W5Cogen.genMatsL_ext GroupIso.Classical.W5Cogen.rhoExt
  GroupIso.Classical.W5Cogen.rhoExt_apply GroupIso.Classical.W5Cogen.rhoExt_gen
  GroupIso.Classical.W5Cogen.rhoN GroupIso.Classical.W5Cogen.rhoN_val

-- `Cogen/W5/UnivSum`: coordinate representations, the facts of a summand, the presented prime field.
#assert_proved GroupIso.Classical.W5Cogen.canonRep GroupIso.Classical.W5Cogen.basicOK_unique
  GroupIso.Classical.W5Cogen.canonRep_eq GroupIso.Classical.W5Cogen.basicOK_canonRep
  GroupIso.Classical.W5Cogen.psiS GroupIso.Classical.W5Cogen.ιP
  GroupIso.Classical.W5Cogen.factPrimeP GroupIso.Classical.W5Cogen.factIrrPrime
  GroupIso.Classical.W5Cogen.ιP_surjective GroupIso.Classical.W5Cogen.ιP_injective
  GroupIso.Classical.W5Cogen.deg_prime GroupIso.Classical.W5Cogen.root_prime
  GroupIso.Classical.W5Cogen.decMat_idMatL_apply GroupIso.Classical.W5Cogen.presCoord_prime
  GroupIso.Classical.W5Cogen.presCoord_prime_bijective GroupIso.Classical.W5Cogen.mapGL
  GroupIso.Classical.W5Cogen.mapGL_val

-- `Cogen/W5/UnivShape`: the summands of the components of `M` (`family:representation-reduction`).
#assert_proved GroupIso.Classical.W5Cogen.toFp_ιP GroupIso.Classical.W5Cogen.ιPEquiv
  GroupIso.Classical.W5Cogen.fin_deg_prime GroupIso.Classical.W5Cogen.isBasicRep_mapGL
  GroupIso.Classical.W5Cogen.decMat_shapeT_apply GroupIso.Classical.W5Cogen.psiS_prime
  GroupIso.Classical.W5Cogen.shapeRho1 GroupIso.Classical.W5Cogen.shapeRho2
  GroupIso.Classical.W5Cogen.mapGL_mulVec GroupIso.Classical.W5Cogen.facRep_val
  GroupIso.Classical.W5Cogen.basicOK_fac GroupIso.Classical.W5Cogen.basicOK_shape1
  GroupIso.Classical.W5Cogen.basicOK_shape2 GroupIso.Classical.W5Cogen.shapeSum_basic
  GroupIso.Classical.W5Cogen.shapeFacts_aux GroupIso.Classical.W5Cogen.shapeSum_facts

-- `Cogen/W5/UnivChain`: the summands of the chain components: coordinates over `L_i` (`family:chain-injectives`).
#assert_proved GroupIso.Classical.W5Cogen.vget_decMat_mulVec GroupIso.Classical.W5Cogen.decFp_entry
  GroupIso.Classical.W5Cogen.d_eq_mul GroupIso.Classical.W5Cogen.presCoord_vget
  GroupIso.Classical.W5Cogen.isUnit_iE GroupIso.Classical.W5Cogen.iE_mul_invL
  GroupIso.Classical.W5Cogen.presCoord_invL GroupIso.Classical.W5Cogen.unitD
  GroupIso.Classical.W5Cogen.vget_unitD GroupIso.Classical.W5Cogen.lt_mul_deg
  GroupIso.Classical.W5Cogen.equiv_symm_single GroupIso.Classical.W5Cogen.conjE
  GroupIso.Classical.W5Cogen.linMat_apply' GroupIso.Classical.W5Cogen.unvecM
  GroupIso.Classical.W5Cogen.chainBlk GroupIso.Classical.W5Cogen.decMat_chainBlk_lt
  GroupIso.Classical.W5Cogen.decMat_chainBlk_ge GroupIso.Classical.W5Cogen.div_mod_aux
  GroupIso.Classical.W5Cogen.vget_chainBlk GroupIso.Classical.W5Cogen.vget_chainBlk_ge
  GroupIso.Classical.W5Cogen.psiS_chain GroupIso.Classical.W5Cogen.fdE_fieldData
  GroupIso.Classical.W5Cogen.chainSumL_eq GroupIso.Classical.W5Cogen.chainTL_eq
  GroupIso.Classical.W5Cogen.numChain GroupIso.Classical.W5Cogen.chainSum_basic
  GroupIso.Classical.W5Cogen.linMat_mul3 GroupIso.Classical.W5Cogen.dualHom_val_transpose
  GroupIso.Classical.W5Cogen.natRep_val GroupIso.Classical.W5Cogen.natGL_theta
  GroupIso.Classical.W5Cogen.chainFacts_aux

-- `Cogen/W5/UnivGlue`: the explicit isomorphism from the summand facts.
#assert_proved GroupIso.Classical.W5Cogen.castval_add GroupIso.Classical.W5Cogen.SumPres.unflat_add'
  GroupIso.Classical.W5Cogen.SumPres.unflat_zero' GroupIso.Classical.W5Cogen.ModelPres.unflat_add'
  GroupIso.Classical.W5Cogen.ModelPres.unflat_zero'
  GroupIso.Classical.W5Cogen.SumPres.mem_num_of_kind GroupIso.Classical.W5Cogen.SumPres.den_of_kind
  GroupIso.Classical.W5Cogen.ModelPres.den_of_kind GroupIso.Classical.W5Cogen.blkV_sum
  GroupIso.Classical.W5Cogen.eq_sum_placeV GroupIso.Classical.W5Cogen.blkV_sum_placeV
  GroupIso.Classical.W5Cogen.fModel GroupIso.Classical.W5Cogen.repC
  GroupIso.Classical.W5Cogen.glue_equiv GroupIso.Classical.W5Cogen.glue_inv
  GroupIso.Classical.W5Cogen.glue_isoVia

-- `Cogen/W5/UnivRows`: the rows of `toModel`.
#assert_proved GroupIso.Classical.W5Cogen.sum_placeL GroupIso.Classical.W5Cogen.sumsL_length
  GroupIso.Classical.W5Cogen.sumsL_getElem_shape GroupIso.Classical.W5Cogen.sumsL_getElem_chain
  GroupIso.Classical.W5Cogen.tblksL_getD_shape GroupIso.Classical.W5Cogen.tblksL_getD_chain
  GroupIso.Classical.W5Cogen.length_shapeTL GroupIso.Classical.W5Cogen.length_chainTL
  GroupIso.Classical.W5Cogen.length_tblksL GroupIso.Classical.W5Cogen.rowLength_tblksL
  GroupIso.Classical.W5Cogen.sum_take_map_eq GroupIso.Classical.W5Cogen.SumPres.unflat_congr
  GroupIso.Classical.W5Cogen.univM GroupIso.Classical.W5Cogen.univM_s
  GroupIso.Classical.W5Cogen.univTb GroupIso.Classical.W5Cogen.univM_off
  GroupIso.Classical.W5Cogen.toModelL_row GroupIso.Classical.W5Cogen.univ_hT

-- `Cogen/W5/UnivNum`: the numerator of the universal model.
#assert_proved GroupIso.Classical.W5Cogen.addSubgroup_smul_mem
  GroupIso.Classical.W5Cogen.span_le_addSubgroup
  GroupIso.Classical.W5Cogen.span_toAddSubgroup_eq_closure GroupIso.Classical.W5Cogen.extShape_getD
  GroupIso.Classical.W5Cogen.cAL_ext GroupIso.Classical.W5Cogen.cBL_ext
  GroupIso.Classical.W5Cogen.compDim_ext GroupIso.Classical.W5Cogen.univN
  GroupIso.Classical.W5Cogen.pairsL_getD_shape GroupIso.Classical.W5Cogen.pairsL_getD_chain
  GroupIso.Classical.W5Cogen.mem_univN_iff GroupIso.Classical.W5Cogen.placeL_decVec
  GroupIso.Classical.W5Cogen.univNI GroupIso.Classical.W5Cogen.length_interBasis
  GroupIso.Classical.W5Cogen.mem_numVecsL GroupIso.Classical.W5Cogen.univ_hNI1
  GroupIso.Classical.W5Cogen.univ_hNI2

-- `Cogen/W5/UnivDen`: decoding the denominator vectors.
#assert_proved GroupIso.Classical.W5Cogen.vecU GroupIso.Classical.W5Cogen.unvecM_vecU
  GroupIso.Classical.W5Cogen.vecU_unvecM GroupIso.Classical.W5Cogen.decode_vecPowL
  GroupIso.Classical.W5Cogen.decode_vecPowCL GroupIso.Classical.W5Cogen.decode_vecScalL

-- `Cogen/W5/UnivSums`: the summands of the universal model by index.
#assert_proved GroupIso.Classical.W5Cogen.univ_idx GroupIso.Classical.W5Cogen.univS_shape
  GroupIso.Classical.W5Cogen.univS_chain GroupIso.Classical.W5Cogen.univTb_shape
  GroupIso.Classical.W5Cogen.univTb_chain GroupIso.Classical.W5Cogen.extZ_idx
  GroupIso.Classical.W5Cogen.univComp GroupIso.Classical.W5Cogen.univC
  GroupIso.Classical.W5Cogen.univ_hρ GroupIso.Classical.W5Cogen.univ_basic
  GroupIso.Classical.W5Cogen.univNj GroupIso.Classical.W5Cogen.univ_facts

-- `Cogen/W5/UnivScal`: scalar matrices in the chain components.
#assert_proved GroupIso.Classical.W5Cogen.linMat_pow GroupIso.Classical.W5Cogen.linMat_smul_one
  GroupIso.Classical.W5Cogen.linMat_sub GroupIso.Classical.W5Cogen.jm
  GroupIso.Classical.W5Cogen.univComp_jm GroupIso.Classical.W5Cogen.compDim_jm
  GroupIso.Classical.W5Cogen.univNj_jm GroupIso.Classical.W5Cogen.univC_jm
  GroupIso.Classical.W5Cogen.blkV_placeV_self GroupIso.Classical.W5Cogen.blkV_placeV_ne
  GroupIso.Classical.W5Cogen.placedX GroupIso.Classical.W5Cogen.placedX_mem
  GroupIso.Classical.W5Cogen.placedX_fixed

-- `Cogen/W5/UnivGood`: the denominator: fixed scalar relations (`family:odd-target-models`).
#assert_proved GroupIso.Classical.W5Cogen.univ_hchar GroupIso.Classical.W5Cogen.univ_hkind
  GroupIso.Classical.W5Cogen.univTm GroupIso.Classical.W5Cogen.univPI GroupIso.Classical.W5Cogen.fU
  GroupIso.Classical.W5Cogen.fU_apply GroupIso.Classical.W5Cogen.psiS_zero
  GroupIso.Classical.W5Cogen.scalar_mem_scalarSub GroupIso.Classical.W5Cogen.placedX_scalar
  GroupIso.Classical.W5Cogen.goodSub GroupIso.Classical.W5Cogen.compOff_extZ_shape
  GroupIso.Classical.W5Cogen.placedX_zero_M GroupIso.Classical.W5Cogen.placedX_good
  GroupIso.Classical.W5Cogen.theta_commute GroupIso.Classical.W5Cogen.decVec_placed
  GroupIso.Classical.W5Cogen.den_good GroupIso.Classical.W5Cogen.univPI_le_good

-- `Cogen/W5/UnivFacts`: the universal model is an odd target model in explicit coordinates.
#assert_proved GroupIso.Classical.W5Cogen.univ_hPR GroupIso.Classical.W5Cogen.kindOK_of_kind
  GroupIso.Classical.W5Cogen.idMatL_scalarRect GroupIso.Classical.W5Cogen.univ_instP
  GroupIso.Classical.W5Cogen.univ_instIrr GroupIso.Classical.W5Cogen.univ_hNI1'
  GroupIso.Classical.W5Cogen.univ_hNI2' GroupIso.Classical.W5Cogen.univOut_oddModelFacts

-- `Cogen/W5/UnivEmbM`: `M` inside the universal model (`family:representation-reduction`).
#assert_proved GroupIso.Classical.W5Cogen.vget_shapeMat_append
  GroupIso.Classical.W5Cogen.vget_shapeMat_append_ge GroupIso.Classical.W5Cogen.embM
  GroupIso.Classical.W5Cogen.embM_apply GroupIso.Classical.W5Cogen.D_le
  GroupIso.Classical.W5Cogen.vget_embM GroupIso.Classical.W5Cogen.embM_mem
  GroupIso.Classical.W5Cogen.embM_equiv GroupIso.Classical.W5Cogen.embM_inj

-- `Cogen/W5/OddAlg`: the explicit universal model; `M` is its first part.
#assert_proved GroupIso.Classical.W5Cogen.univEmb_M

-- The explicit universal model and the odd construction given the field data, reduced to the
-- embeddings of the chain injectives (`W5Cogen.univEmb_chain`, elementary sub-step).
#assert_proved_modulo GroupIso.Classical.W5Cogen.oddModel_univ_alg
  [GroupIso.Classical.W5Cogen.univEmb_chain]
#assert_proved_modulo GroupIso.Classical.W3Cogen.oddModel_of_fieldData
  [GroupIso.Classical.W5Cogen.univEmb_chain]
#assert_proved_modulo GroupIso.Classical.W3Cogen.reprRed_oddModel_alg
  [GroupIso.Classical.W5Cogen.univEmb_chain]

end GroupIso.Verification
