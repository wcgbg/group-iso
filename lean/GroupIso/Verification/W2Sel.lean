import GroupIso.MatrixGroup.LC.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for item 3 of `thm:large-component` (proof of `thm:large-component`): the
elementary steps `LC.selected_normal` and `LC.selected_covers` and their lemmas
(`GroupIso/MatrixGroup/LC/Sel*.lean`), and the nonalternation predicate moved to
`GroupIso/MatrixGroup/Nonalt/Defs.lean`.
-/

namespace GroupIso.Verification

-- The predicate `IsNonalternating`, moved unchanged from `GroupIso.Deg2.Basic`.
#assert_proved GroupIso.Deg2.IsNonalternating

-- The classical groups of natural dimension at least 64 are not alternating (`thm:large-component`).
#assert_proved GroupIso.MatrixGroup.LCSel.involution_eq_of_finite
  GroupIso.MatrixGroup.LCSel.classical_nonalt_of_ge

-- Group theory: central quotients, conjugation, simple sections of permutation groups.
#assert_proved GroupIso.MatrixGroup.LCSel.CQ GroupIso.MatrixGroup.LCSel.CQIso
  GroupIso.MatrixGroup.LCSel.CQNonalt GroupIso.MatrixGroup.LCSel.CQIso.symm
  GroupIso.MatrixGroup.LCSel.CQIso.trans GroupIso.MatrixGroup.LCSel.centralQuotCard_eq_card
  GroupIso.MatrixGroup.LCSel.CQIso.card_eq GroupIso.MatrixGroup.LCSel.CQIso.nonalt
  GroupIso.MatrixGroup.LCSel.nonempty_centerQuot_congr
  GroupIso.MatrixGroup.LCSel.nonempty_centerQuot_equiv GroupIso.MatrixGroup.LCSel.cqIso_of_sup
  GroupIso.MatrixGroup.LCSel.cqIso_map_conj GroupIso.MatrixGroup.LCSel.cqNonalt_of_mulEquiv
  GroupIso.MatrixGroup.LCSel.not_cqNonalt_of_alt
  GroupIso.MatrixGroup.LCSel.card_lt_three_pow_of_perm
  GroupIso.MatrixGroup.LCSel.factor_conj_eq_mod

-- The permutation action on the blocks and `t ≤ d`.
#assert_proved GroupIso.MatrixGroup.LCSel.finrank_add_le_of_decomp
  GroupIso.MatrixGroup.LCSel.t_le_d GroupIso.MatrixGroup.LCSel.exists_blockIdx
  GroupIso.MatrixGroup.LCSel.exists_U_map GroupIso.MatrixGroup.LCSel.blockSet
  GroupIso.MatrixGroup.LCSel.mem_blockSet GroupIso.MatrixGroup.LCSel.card_blockSet_le
  GroupIso.MatrixGroup.LCSel.map_mem_blockSet GroupIso.MatrixGroup.LCSel.blockAction
  GroupIso.MatrixGroup.LCSel.blockPerm GroupIso.MatrixGroup.LCSel.blockPerm_apply
  GroupIso.MatrixGroup.LCSel.mem_nblk_of_blockPerm GroupIso.MatrixGroup.LCSel.nblk_le_stab
  GroupIso.MatrixGroup.LCSel.nblk_conj

-- Classical and alternating local components.
#assert_proved GroupIso.MatrixGroup.LCSel.glin_ext_mulVec
  GroupIso.MatrixGroup.LCSel.nonempty_mulEquiv_of_faithful
  GroupIso.MatrixGroup.LCSel.mem_blockKer_of_coordRep GroupIso.MatrixGroup.LCSel.localS_some
  GroupIso.MatrixGroup.LCSel.cqNonalt_of_classical
  GroupIso.MatrixGroup.LCSel.isClassicalLocal_of_cqNonalt

-- `D ⊴ G` and the large classical components (`thm:large-component`).
#assert_proved GroupIso.MatrixGroup.LCSel.opc_le GroupIso.MatrixGroup.LCSel.iSup_factorQ_eq
  GroupIso.MatrixGroup.LCSel.factorQ_le GroupIso.MatrixGroup.LCSel.opc_conj
  GroupIso.MatrixGroup.LCSel.opc_subgroupOf_normal GroupIso.MatrixGroup.LCSel.opc_map_conj
  GroupIso.MatrixGroup.LCSel.isQuasisimpleMod_localS
  GroupIso.MatrixGroup.LCSel.factor_block_cqIso GroupIso.MatrixGroup.LCSel.factor_cqNonalt
  GroupIso.MatrixGroup.LCSel.factor_classical GroupIso.MatrixGroup.LCSel.factor_conj_mem
  GroupIso.MatrixGroup.LCSel.isSelected_conj GroupIso.MatrixGroup.LCSel.selectedD_conj
  GroupIso.MatrixGroup.LCSel.finite_glin GroupIso.MatrixGroup.LCSel.localS_le_nblk_sup
  GroupIso.MatrixGroup.LCSel.centralC_not_le_blockKer
  GroupIso.MatrixGroup.LCSel.exists_selected_of_classical

-- The targets: item 3 of `thm:large-component`.
#assert_proved GroupIso.MatrixGroup.LC.selected_normal GroupIso.MatrixGroup.LC.selected_covers
#assert_axioms GroupIso.MatrixGroup.LC.selected_normal [propext, Classical.choice, Quot.sound]
-- [GMP17, Prop 6.1] (depends on CFSG), as in the paper (`thm:large-component`).
#assert_axioms GroupIso.MatrixGroup.LC.selected_covers
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.gmp17_simpleSection_bound]

end GroupIso.Verification
