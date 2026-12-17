import GroupIso.Deg2.W5Cl.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 6, key `Cl`:

* `W5Cl.odd_shifts` (the scalar-shift tuples in odd characteristic, `family:projected-equation-construction`, with
  `family:scalar-shifts`) is proved, by the algorithm `W6Cl.shiftAlg` (a
  factor-by-factor search over the candidate shifts of the active summands of the target model,
  keeping the paths with a nonzero common solution in the double commutant of `D` on `V_i`), its
  polynomial time and its correctness. The count of `family:scalar-shifts` (at most `n_i² ≤ d_i²`
  realized tuples per factor) is proved for summands over different subfields of the defining
  field by splitting an `F_p`-linear solution into Frobenius-semilinear parts (`W6Cl.countOK`).
* `W5Cl.cl_ambient_two` and `W5Cl.matrix_tuple_coset_odd` are proved in
  `W7ClTwo/Glue.lean` and `W5Cl/OddMTC.lean`.
-/

namespace GroupIso.Verification

-- `W6Cl/TraceDual`: trace-dual bases and semilinear parts (for the count of
-- `family:scalar-shifts`).
#assert_proved GroupIso.W6Cl.KLin GroupIso.W6Cl.tdual GroupIso.W6Cl.trace_tdual_mul
  GroupIso.W6Cl.repr_eq_trace GroupIso.W6Cl.tdual_repr_eq_trace GroupIso.W6Cl.sum_trace_smul
  GroupIso.W6Cl.sum_trace_smul_tdual GroupIso.W6Cl.sum_tdual_mul GroupIso.W6Cl.semiPart
  GroupIso.W6Cl.semiPart_add GroupIso.W6Cl.semiPart_zero GroupIso.W6Cl.semiPart_add_map
  GroupIso.W6Cl.semiHom GroupIso.W6Cl.semiPart_smul GroupIso.W6Cl.semiPart_id_of_linear
  GroupIso.W6Cl.semiPart_comp GroupIso.W6Cl.semiPart_comp_left GroupIso.W6Cl.semiPart_comp_right
  GroupIso.W6Cl.frob_fix GroupIso.W6Cl.sum_semiPart_frob

-- `W6Cl/Semilin`: the semilinear decomposition of `F_p`-linear intertwiners; eigen-tuple
-- independence.
#assert_proved GroupIso.W6Cl.algebraMap_zmod_smul GroupIso.W6Cl.klin_zmod
  GroupIso.W6Cl.exists_semilinear GroupIso.W6Cl.eigen_linearIndependent GroupIso.W6Cl.eigen_card_le

-- `W6Cl/Core`: matrices of `K`-linear maps over `F_p`, the trace-dual identification.
#assert_proved GroupIso.W6Cl.addMatK GroupIso.W6Cl.addMatK_mulVec GroupIso.W6Cl.matrix_eq_of_mulVec
  GroupIso.W6Cl.kcore GroupIso.W6Cl.exists_traceDual

-- `W6Cl/Bridge`: the prime-field scalar-shift equation of a summand and its defining-field form.
#assert_proved GroupIso.W6Cl.DComm GroupIso.W6Cl.SemEq GroupIso.W6Cl.zmat GroupIso.W6Cl.presHom
  GroupIso.W6Cl.exists_ne_one_of_irred GroupIso.W6Cl.dcomm_comm GroupIso.W6Cl.zmat_mulVec
  GroupIso.W6Cl.single1 GroupIso.W6Cl.nat_single1_same GroupIso.W6Cl.nat_single1_ne
  GroupIso.W6Cl.factor_two_le GroupIso.W6Cl.factor_irr GroupIso.W6Cl.natGL_one_of_rho
  GroupIso.W6Cl.natGL_psi GroupIso.W6Cl.comm_of_comm GroupIso.W6Cl.dcomm_klin
  GroupIso.W6Cl.bridge_summand

-- `W6Cl/ShiftAlg`: the algorithm `shiftAlg` (`family:projected-equation-construction`).
#assert_proved GroupIso.W6Cl.matSubP GroupIso.W6Cl.matAddP GroupIso.W6Cl.isNZv GroupIso.W6Cl.commEnt
  GroupIso.W6Cl.commSys GroupIso.W6Cl.commVecs GroupIso.W6Cl.dcommVecs GroupIso.W6Cl.thetaPow
  GroupIso.W6Cl.lmulEnt GroupIso.W6Cl.lmulMat GroupIso.W6Cl.xEnt GroupIso.W6Cl.xMat
  GroupIso.W6Cl.scalMat GroupIso.W6Cl.uMat GroupIso.W6Cl.trIf GroupIso.W6Cl.resid
  GroupIso.W6Cl.solSys GroupIso.W6Cl.newB GroupIso.W6Cl.embedVec GroupIso.W6Cl.zeroV
  GroupIso.W6Cl.candL GroupIso.W6Cl.mdimS GroupIso.W6Cl.relHit GroupIso.W6Cl.activeS
  GroupIso.W6Cl.isJob GroupIso.W6Cl.candsS GroupIso.W6Cl.pickS GroupIso.W6Cl.stepS
  GroupIso.W6Cl.searchStep GroupIso.W6Cl.factorSearch GroupIso.W6Cl.forcedL GroupIso.W6Cl.trivStep
  GroupIso.W6Cl.trivVec GroupIso.W6Cl.combStep GroupIso.W6Cl.combineL GroupIso.W6Cl.shiftAlg

-- `W6Cl/ShiftPolyTime`: polynomial time of `shiftAlg`.
#assert_proved GroupIso.W6Cl.matSubP_polyTime GroupIso.W6Cl.matSubP_polyTime'
  GroupIso.W6Cl.matAddP_polyTime GroupIso.W6Cl.matAddP_polyTime' GroupIso.W6Cl.isNZv_polyTime
  GroupIso.W6Cl.isNZv_polyTime' GroupIso.W6Cl.commEnt_polyTime GroupIso.W6Cl.commEnt_polyTime'
  GroupIso.W6Cl.kernel_polyTime' GroupIso.W6Cl.commVecs_polyTime GroupIso.W6Cl.commVecs_polyTime'
  GroupIso.W6Cl.dcommVecs_polyTime GroupIso.W6Cl.dcommVecs_polyTime' GroupIso.W6Cl.thetaPow_polyTime
  GroupIso.W6Cl.thetaPow_polyTime' GroupIso.W6Cl.lmulEnt_polyTime GroupIso.W6Cl.lmulEnt_polyTime'
  GroupIso.W6Cl.lmulMat_polyTime GroupIso.W6Cl.lmulMat_polyTime' GroupIso.W6Cl.xMat_polyTime
  GroupIso.W6Cl.xMat_polyTime' GroupIso.W6Cl.scalMat_polyTime GroupIso.W6Cl.scalMat_polyTime'
  GroupIso.W6Cl.uMat_polyTime GroupIso.W6Cl.uMat_polyTime' GroupIso.W6Cl.trIf_polyTime
  GroupIso.W6Cl.trIf_polyTime' GroupIso.W6Cl.resid_polyTime GroupIso.W6Cl.resid_polyTime'
  GroupIso.W6Cl.newB_polyTime GroupIso.W6Cl.newB_polyTime' GroupIso.W6Cl.embedVec_polyTime
  GroupIso.W6Cl.embedVec_polyTime' GroupIso.W6Cl.zeroV_polyTime GroupIso.W6Cl.zeroV_polyTime'
  GroupIso.W6Cl.candL_polyTime GroupIso.W6Cl.candL_polyTime' GroupIso.W6Cl.mdimS_polyTime
  GroupIso.W6Cl.mdimS_polyTime' GroupIso.W6Cl.relHit_polyTime GroupIso.W6Cl.relHit_polyTime'
  GroupIso.W6Cl.activeS_polyTime GroupIso.W6Cl.activeS_polyTime' GroupIso.W6Cl.isJob_polyTime
  GroupIso.W6Cl.isJob_polyTime' GroupIso.W6Cl.candsS_polyTime GroupIso.W6Cl.candsS_polyTime'
  GroupIso.W6Cl.encSt GroupIso.W6Cl.pickS_polyTime GroupIso.W6Cl.pickS_polyTime'
  GroupIso.W6Cl.stepS_polyTime GroupIso.W6Cl.stepS_polyTime' GroupIso.W6Cl.GoodV
  GroupIso.W6Cl.goodV_map_range GroupIso.W6Cl.goodV_zeroV GroupIso.W6Cl.goodV_vecAddP
  GroupIso.W6Cl.foldl_le_of_step GroupIso.W6Cl.mod_max_le GroupIso.W6Cl.goodV_combo
  GroupIso.W6Cl.goodV_of_wf GroupIso.W6Cl.length_kernel_le' GroupIso.W6Cl.length_encFVec_good
  GroupIso.W6Cl.goodV_normVecP GroupIso.W6Cl.GoodSt GroupIso.W6Cl.newB_good GroupIso.W6Cl.stepS_good
  GroupIso.W6Cl.searchStep_good GroupIso.W6Cl.factorSearch_good GroupIso.W6Cl.stBound
  GroupIso.W6Cl.length_encSt_good GroupIso.W6Cl.encFS GroupIso.W6Cl.searchStep_polyTime
  GroupIso.W6Cl.factorSearch_polyTime GroupIso.W6Cl.forcedL_polyTime GroupIso.W6Cl.encTV
  GroupIso.W6Cl.trivStep_polyTime GroupIso.W6Cl.goodV_trivVec GroupIso.W6Cl.trivVec_polyTime
  GroupIso.W6Cl.encCL GroupIso.W6Cl.combStep_polyTime GroupIso.W6Cl.GoodCL
  GroupIso.W6Cl.combineL_good GroupIso.W6Cl.combineL_polyTime GroupIso.W6Cl.shiftAlg_polyTime

-- `W6Cl/ShiftDec`: decoding the equation matrices of a summand (`semEq_iff`).
#assert_proved GroupIso.W6Cl.castv GroupIso.W6Cl.castv_injective GroupIso.W6Cl.decMat_cast_mulVec
  GroupIso.W6Cl.castv_decMat_mulVec GroupIso.W6Cl.cast_md_of_eq GroupIso.W6Cl.iota
  GroupIso.W6Cl.iota_apply GroupIso.W6Cl.cvec_iota GroupIso.W6Cl.dec_eq_coef
  GroupIso.W6Cl.length_mulE GroupIso.W6Cl.dec_thetaPow GroupIso.W6Cl.iota_natCast
  GroupIso.W6Cl.cvec_lmulMat GroupIso.W6Cl.coordD_isUnit GroupIso.W6Cl.presCoord_eq_castv
  GroupIso.W6Cl.presCoord_uMat GroupIso.W6Cl.presCoord_add GroupIso.W6Cl.trIf_decode
  GroupIso.W6Cl.semEq_iff

-- `W6Cl/ShiftSpan`: solution spaces and the double commutant in coordinates.
#assert_proved GroupIso.W6Cl.vm GroupIso.W6Cl.spanM GroupIso.W6Cl.decMat_matSubP
  GroupIso.W6Cl.decMat_matAddP GroupIso.W6Cl.decMat_resid GroupIso.W6Cl.vm_apply
  GroupIso.W6Cl.vm_combo GroupIso.W6Cl.vm_normVecP GroupIso.W6Cl.comboL GroupIso.W6Cl.comboL_apply
  GroupIso.W6Cl.spanM_eq_range GroupIso.W6Cl.spanM_map_combo GroupIso.W6Cl.div_mod_lt
  GroupIso.W6Cl.solSys_entry GroupIso.W6Cl.newB_span GroupIso.W6Cl.flatM GroupIso.W6Cl.vm_eq_flatM
  GroupIso.W6Cl.spanM_eq_map GroupIso.W6Cl.fpf_div GroupIso.W6Cl.fpf_mod GroupIso.W6Cl.commSys_entry
  GroupIso.W6Cl.idx_lt GroupIso.W6Cl.idx_div GroupIso.W6Cl.div_lt_of_lt_mul'
  GroupIso.W6Cl.pos_of_lt_mul' GroupIso.W6Cl.commVecs_span GroupIso.W6Cl.spanM_normVecP
  GroupIso.W6Cl.dcomm_span GroupIso.W6Cl.isNZv_ne_zero GroupIso.W6Cl.isNZv_of_ne_zero

-- `W6Cl/ShiftSearch`: the factor search: paths, invariant, `factorSearch_mem`.
#assert_proved GroupIso.W6Cl.extendVecs_nodup GroupIso.W6Cl.allVecs_nodup
  GroupIso.W6Cl.mem_allVecs_digit GroupIso.W6Cl.mem_candL GroupIso.W6Cl.candL_nodup
  GroupIso.W6Cl.candL_complete GroupIso.W6Cl.dlt GroupIso.W6Cl.embJ GroupIso.W6Cl.cOf
  GroupIso.W6Cl.Umat GroupIso.W6Cl.Mmat GroupIso.W6Cl.initB GroupIso.W6Cl.EqOK GroupIso.W6Cl.StRel
  GroupIso.W6Cl.jobsOf GroupIso.W6Cl.cOf_append GroupIso.W6Cl.CountOK GroupIso.W6Cl.extG
  GroupIso.W6Cl.map_fst_extG GroupIso.W6Cl.stRel_extG GroupIso.W6Cl.nodup_extG
  GroupIso.W6Cl.exists_isNZv_of_mem GroupIso.W6Cl.searchInv GroupIso.W6Cl.factorSearch_mem

-- `W6Cl/ShiftCount`: the count of `family:scalar-shifts` for the factor search (`countOK`).
#assert_proved GroupIso.W6Cl.isJob_spec GroupIso.W6Cl.decMat_scalMat
  GroupIso.W6Cl.dec_injective_coef GroupIso.W6Cl.dcomm_of_initB GroupIso.W6Cl.zmat_eq_zero
  GroupIso.W6Cl.n_le_d GroupIso.W6Cl.semEq_of_eqOK GroupIso.W6Cl.countOK

-- `W6Cl/ShiftReal`: the realized shifts (`family:projected-equation-construction`).
#assert_proved GroupIso.W6Cl.idR GroupIso.W6Cl.idR_mul_transpose GroupIso.W6Cl.idR_transpose_mul
  GroupIso.W6Cl.scalarRect_eq_smul GroupIso.W6Cl.conj_of_shift GroupIso.W6Cl.semEq_of_conj

-- `W6Cl/ShiftModel`: shift vectors in the flattened target model.
#assert_proved GroupIso.W6Cl.off_succ GroupIso.W6Cl.off_mono GroupIso.W6Cl.off_disjoint
  GroupIso.W6Cl.off_s GroupIso.W6Cl.mdimS_eq GroupIso.W6Cl.offM_getD GroupIso.W6Cl.vget_add'
  GroupIso.W6Cl.unflat_add' GroupIso.W6Cl.unflat_zero' GroupIso.W6Cl.idx_first_lt
  GroupIso.W6Cl.idx_second_lt GroupIso.W6Cl.idx_second_ge GroupIso.W6Cl.div_first
  GroupIso.W6Cl.vget_decVec GroupIso.W6Cl.vel_embedVec GroupIso.W6Cl.cast_val_natCast
  GroupIso.W6Cl.embJ_eq GroupIso.W6Cl.unflat_embJ_self GroupIso.W6Cl.unflat_embJ_ne
  GroupIso.W6Cl.unflat_cOf GroupIso.W6Cl.coef_eq_zero_of_sum GroupIso.W6Cl.decomp3
  GroupIso.W6Cl.off_ge GroupIso.W6Cl.exists_summand GroupIso.W6Cl.unflat_injective

-- `W6Cl/ShiftSpec`: the correlated scalar subspace in coordinates; the combination bound.
#assert_proved GroupIso.W6Cl.unflatHom GroupIso.W6Cl.unflat_mem_relSub
  GroupIso.W6Cl.exists_span_of_relSub GroupIso.W6Cl.sum_component GroupIso.W6Cl.mF
  GroupIso.W6Cl.length_factorSearch GroupIso.W6Cl.prod_range_mono GroupIso.W6Cl.combineL_mem
  GroupIso.W6Cl.prod_range_pow GroupIso.W6Cl.prod_mF_le

-- `W6Cl/ShiftFacts`: facts on the odd target models (`family:odd-target-models`).
#assert_proved GroupIso.W6Cl.basicOK_unique' GroupIso.W6Cl.mul_idR_transpose_apply
  GroupIso.W6Cl.decMat_xMat GroupIso.W6Cl.dec_forcedL GroupIso.W6Cl.fst_zero_of_inactive
  GroupIso.W6Cl.exists_rel_ne_of_active GroupIso.W6Cl.mem_sigma_iff' GroupIso.W6Cl.natGL_mem_initB

-- `W6Cl/ShiftMain`: the specification of `shiftAlg`.
#assert_proved GroupIso.W6Cl.foldl_trivStep GroupIso.W6Cl.sum_range_ite GroupIso.W6Cl.lamOf
  GroupIso.W6Cl.length_lamOf GroupIso.W6Cl.lt_of_mem_lamOf GroupIso.W6Cl.dec_lamOf
  GroupIso.W6Cl.rep_apply_fst GroupIso.W6Cl.trivP GroupIso.W6Cl.trivVec_eq
  GroupIso.W6Cl.unflat_foldl_add GroupIso.W6Cl.sum_embJ_apply GroupIso.W6Cl.list_sum_apply
  GroupIso.W6Cl.gMat GroupIso.W6Cl.shiftAlg_listed GroupIso.W6Cl.shiftAlg_realized

-- The target: the scalar-shift tuples in odd characteristic (`family:projected-equation-construction`).
#assert_proved GroupIso.W5Cl.odd_shifts

end GroupIso.Verification
