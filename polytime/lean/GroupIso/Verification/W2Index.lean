import GroupIso.Deg2.R2b.SelSplit
import GroupIso.Deg2.R2.Selected
import GroupIso.Verification.Audit

/-! Axiom audit for wave 2 of step P5, key `Index`: `GroupIso.Deg2.R2b.selected_index`
(`lem:multiplicity-bound` with `κ = 1`, `lem:multiplicity-bound`, proof of `lem:multiplicity-bound`), proved in
`Deg2/R2b/Index*.lean` from the cited axioms `kleidmanLiebeck90_classical_quasisimple` and
`steinberg60_out_classical`, with the irreducibility of the natural modules of the classical
groups (`GroupIso.Deg2.R2bIndex.classical_natural_irreducible`, `thm:large-component`) proved without
citation. -/

namespace GroupIso.Verification

-- The commutant of a semisimple action with large constituents (`Deg2/R2b/IndexModule.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.resAct_apply GroupIso.Deg2.R2bIndex.invar_sSup
  GroupIso.Deg2.R2bIndex.invar_inf GroupIso.Deg2.R2bIndex.SimpleSub.irred
  GroupIso.Deg2.R2bIndex.card_range_resAct_le GroupIso.Deg2.R2bIndex.card_range_le_card_range_resAct
  GroupIso.Deg2.R2bIndex.finrank_eqvMaps_mul_le GroupIso.Deg2.R2bIndex.finrank_eqvMaps_le
  GroupIso.Deg2.R2bIndex.exists_direct_family GroupIso.Deg2.R2bIndex.commutant_card_le

-- The image of a product of quasisimple groups (`Deg2/R2b/IndexGroup.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.ker_le_center_of_range_ne_bot
  GroupIso.Deg2.R2bIndex.centerQuotEquiv GroupIso.Deg2.R2bIndex.quasisimple_range
  GroupIso.Deg2.R2bIndex.factorQ_commute GroupIso.Deg2.R2bIndex.range_eq_iSup_factorQ
  GroupIso.Deg2.R2bIndex.mem_nontrivFactors GroupIso.Deg2.R2bIndex.index_range_le

-- Irreducibility of the natural modules: common tools, `SL`, `Sp`
-- (`Deg2/R2b/IndexIrredBasic.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.mem_of_shift GroupIso.Deg2.R2bIndex.eq_sum_single
  GroupIso.Deg2.R2bIndex.eq_top_of_single GroupIso.Deg2.R2bIndex.exists_coord_ne_zero
  GroupIso.Deg2.R2bIndex.transvGL GroupIso.Deg2.R2bIndex.transvGL_mulVec
  GroupIso.Deg2.R2bIndex.det_transvGL GroupIso.Deg2.R2bIndex.sl_irreducible
  GroupIso.Deg2.R2bIndex.exists_hf_ne_zero GroupIso.Deg2.R2bIndex.hproj
  GroupIso.Deg2.R2bIndex.hf_f_e GroupIso.Deg2.R2bIndex.hf_e_hproj
  GroupIso.Deg2.R2bIndex.hf_f_hproj GroupIso.Deg2.R2bIndex.hf_hproj_left
  GroupIso.Deg2.R2bIndex.hproj_decomp GroupIso.Deg2.R2bIndex.eq_top_of_hyp
  GroupIso.Deg2.R2bIndex.sp_transv_mulVec GroupIso.Deg2.R2bIndex.sp_irreducible

-- `SU` and `Ω` (`Deg2/R2b/IndexIrredSU.lean`, `Deg2/R2b/IndexIrredOmega.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.su_transv_mulVec GroupIso.Deg2.R2bIndex.su_irreducible
  GroupIso.Deg2.R2bIndex.RootClosed GroupIso.Deg2.R2bIndex.omega_root_mem
  GroupIso.Deg2.R2bIndex.stepF GroupIso.Deg2.R2bIndex.all_of_e GroupIso.Deg2.R2bIndex.caseB
  GroupIso.Deg2.R2bIndex.omega_irreducible

-- Natural and dual modules (`Deg2/R2b/IndexIrred.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.natRep_apply GroupIso.Deg2.R2bIndex.natRep_eq_one
  GroupIso.Deg2.R2bIndex.isClassicalMatrixGroup_le GroupIso.Deg2.R2bIndex.smul_mem_simpleY
  GroupIso.Deg2.R2bIndex.classical_natural_irreducible GroupIso.Deg2.R2bIndex.natRep_irreducible
  GroupIso.Deg2.R2bIndex.sSup_simpleY GroupIso.Deg2.R2bIndex.fixer_le_center
  GroupIso.Deg2.R2bIndex.summand_mem_sSup

-- Factors, summands and blocks, and the index bound (`Deg2/R2b/IndexMain.lean`).
#assert_proved GroupIso.Deg2.R2bIndex.natCard_fieldPres GroupIso.Deg2.R2bIndex.blk_apply
  GroupIso.Deg2.R2bIndex.blk_mul GroupIso.Deg2.R2bIndex.finrank_actV
  GroupIso.Deg2.R2bIndex.sum_active_eq GroupIso.Deg2.R2bIndex.finite_fieldPres
  GroupIso.Deg2.R2bIndex.lt_dim_sq GroupIso.Deg2.R2bIndex.quasisimple_factor
  GroupIso.Deg2.R2bIndex.outCard_factor_le GroupIso.Deg2.R2bIndex.sum_factor_dims_le
  GroupIso.Deg2.R2bIndex.centralizer_card_le GroupIso.Deg2.R2bIndex.selected_index_aux

-- The target.
#assert_proved GroupIso.Deg2.R2b.selected_index

-- Its consumer, reduced to the other sub-step of `Deg2/R2b/SelSplit.lean`.
#assert_proved_modulo GroupIso.Deg2.R2.selected_classical
  [GroupIso.Deg2.R2b.selected_structure]

-- The cited axioms of the index bound, exactly.
#assert_axioms GroupIso.Deg2.R2b.selected_index
  [propext, Classical.choice, Quot.sound,
    GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple,
    GroupIso.Cited.steinberg60_out_classical]

end GroupIso.Verification
