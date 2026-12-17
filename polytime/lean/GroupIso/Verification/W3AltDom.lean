import GroupIso.MatrixGroup.AltDom.Main
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, `thm:alternating-dominant-actions` (proof of `thm:alternating-dominant-actions`): the sub-step statements (`MatrixGroup/AltDom/Steps.lean`), the section bounds
(`MatrixGroup/AltDom/Sections.lean`), the permutation actions on blocks and factors
(`MatrixGroup/AltDom/Perms.lean`), item 1 (`MatrixGroup/AltDom/Item1.lean`), the regular action of
`N_blk/C` (`MatrixGroup/AltDom/Coset*.lean`, `MatrixGroup/AltDom/Regular.lean`) and the assembly
(`MatrixGroup/AltDom/Main.lean`). -/

namespace GroupIso.Verification

-- The vocabulary of the sub-steps.
#assert_proved GroupIso.MatrixGroup.W3AltDom.encAltPart GroupIso.MatrixGroup.W3AltDom.AltBlockOK
  GroupIso.MatrixGroup.W3AltDom.AltActionsSpec

-- The section bounds and the dimension bound (`thm:alternating-dominant-actions`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.sectionBound_mono
  GroupIso.MatrixGroup.W3AltDom.three_pow_le GroupIso.MatrixGroup.W3AltDom.sectionBound_chain
  GroupIso.MatrixGroup.W3AltDom.sectionBound_permProd GroupIso.MatrixGroup.W3AltDom.two_le_p
  GroupIso.MatrixGroup.W3AltDom.dim_le_d GroupIso.MatrixGroup.W3AltDom.pow_dim_le
  GroupIso.MatrixGroup.W3AltDom.blockKer_normal
  GroupIso.MatrixGroup.W3AltDom.blockSectionBound_bounded
  GroupIso.MatrixGroup.W3AltDom.blockSectionBound_classical
  GroupIso.MatrixGroup.W3AltDom.d_eq_zero_of_t GroupIso.MatrixGroup.W3AltDom.mem_H_of_nblk
  GroupIso.MatrixGroup.W3AltDom.sectionBound_nblk
  GroupIso.MatrixGroup.W3AltDom.sectionBound_blockPerm
  GroupIso.MatrixGroup.W3AltDom.factors_length_le
  GroupIso.MatrixGroup.W3AltDom.sectionBound_factorPerm
  GroupIso.MatrixGroup.W3AltDom.one_le_m_of_presentation
  GroupIso.MatrixGroup.W3AltDom.sectionBound_altBlock GroupIso.MatrixGroup.W3AltDom.altTotal_le

-- The permutation actions on blocks and factors (`thm:alternating-dominant-actions`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.facDflt GroupIso.MatrixGroup.W3AltDom.inSupp
  GroupIso.MatrixGroup.W3AltDom.facImg GroupIso.MatrixGroup.W3AltDom.facPerm
  GroupIso.MatrixGroup.W3AltDom.permsAlg GroupIso.MatrixGroup.W3AltDom.tuple_polyTime
  GroupIso.MatrixGroup.W3AltDom.base_polyTime GroupIso.MatrixGroup.W3AltDom.comp_polyTime
  GroupIso.MatrixGroup.W3AltDom.fac_polyTime GroupIso.MatrixGroup.W3AltDom.gens_polyTime
  GroupIso.MatrixGroup.W3AltDom.inSupp_polyTime GroupIso.MatrixGroup.W3AltDom.facImg_polyTime
  GroupIso.MatrixGroup.W3AltDom.facPerm_polyTime GroupIso.MatrixGroup.W3AltDom.permsAlg_polyTime
  GroupIso.MatrixGroup.W3AltDom.decPerm_eq' GroupIso.MatrixGroup.W3AltDom.inSupp_iff
  GroupIso.MatrixGroup.W3AltDom.map_map_inv GroupIso.MatrixGroup.W3AltDom.L_eq_of_map
  GroupIso.MatrixGroup.W3AltDom.eq_of_mem_supp GroupIso.MatrixGroup.W3AltDom.conj_factor
  GroupIso.MatrixGroup.W3AltDom.blkPerm_spec GroupIso.MatrixGroup.W3AltDom.facPerm_spec
  GroupIso.MatrixGroup.W3AltDom.permsAlg_spec

-- Item 1: the item-1 blocks and `N_blk` (`thm:alternating-dominant-actions`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.locGet GroupIso.MatrixGroup.W3AltDom.coordGet
  GroupIso.MatrixGroup.W3AltDom.item1Dec GroupIso.MatrixGroup.W3AltDom.item1Alg
  GroupIso.MatrixGroup.W3AltDom.not_alt_of_classical
  GroupIso.MatrixGroup.W3AltDom.classical_of_not_alt
  GroupIso.MatrixGroup.W3AltDom.coords_isSome_iff GroupIso.MatrixGroup.W3AltDom.item1Dec_iff
  GroupIso.MatrixGroup.W3AltDom.item1Alg_spec
  GroupIso.MatrixGroup.W3AltDom.locGet_isSome_polyTime
  GroupIso.MatrixGroup.W3AltDom.coordGet_isSome_polyTime
  GroupIso.MatrixGroup.W3AltDom.item1Dec_polyTime GroupIso.MatrixGroup.W3AltDom.item1Alg_polyTime
  GroupIso.MatrixGroup.W3AltDom.linksOf GroupIso.MatrixGroup.W3AltDom.nblkLifts
  GroupIso.MatrixGroup.W3AltDom.linksOf_polyTime GroupIso.MatrixGroup.W3AltDom.nblkLifts_polyTime
  GroupIso.MatrixGroup.W3AltDom.nblkLifts_spec

-- The assembled algorithm.
#assert_proved GroupIso.MatrixGroup.W3AltDom.bitsOf GroupIso.MatrixGroup.W3AltDom.altDomAlg
  GroupIso.MatrixGroup.W3AltDom.bitsOf_polyTime GroupIso.MatrixGroup.W3AltDom.altDomAlg_polyTime
  GroupIso.MatrixGroup.W3AltDom.altDomAlg_spec

-- Membership in `C` through the graded action (`thm:alternating-dominant-actions`, `app:matrix-operations`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.gN GroupIso.MatrixGroup.W3AltDom.gOff
  GroupIso.MatrixGroup.W3AltDom.grL GroupIso.MatrixGroup.W3AltDom.gOff_zero
  GroupIso.MatrixGroup.W3AltDom.gOff_succ GroupIso.MatrixGroup.W3AltDom.grL_zero
  GroupIso.MatrixGroup.W3AltDom.grL_succ GroupIso.MatrixGroup.W3AltDom.permRep_cast
  GroupIso.MatrixGroup.W3AltDom.pow_cBas_le GroupIso.MatrixGroup.W3AltDom.blkH
  GroupIso.MatrixGroup.W3AltDom.blkH_of_lt GroupIso.MatrixGroup.W3AltDom.Psi
  GroupIso.MatrixGroup.W3AltDom.grL_rep GroupIso.MatrixGroup.W3AltDom.blkH_eq_one_iff
  GroupIso.MatrixGroup.W3AltDom.Psi_eq_one_iff_blocks GroupIso.MatrixGroup.W3AltDom.Psi_eq_one_iff
  GroupIso.MatrixGroup.W3AltDom.cLifts GroupIso.MatrixGroup.W3AltDom.cGrp
  GroupIso.MatrixGroup.W3AltDom.memC GroupIso.MatrixGroup.W3AltDom.centralC_eq
  GroupIso.MatrixGroup.W3AltDom.opc_le_nblk' GroupIso.MatrixGroup.W3AltDom.MembOK
  GroupIso.MatrixGroup.W3AltDom.memC_iff GroupIso.MatrixGroup.W3AltDom.gOff_polyTime'
  GroupIso.MatrixGroup.W3AltDom.grL_polyTime' GroupIso.MatrixGroup.W3AltDom.memC_polyTime'

-- The coset enumeration of `N_blk/C`, its polynomial time (`thm:alternating-dominant-actions`).
#assert_proved GroupIso.MatrixGroup.W3AltDom.memJ GroupIso.MatrixGroup.W3AltDom.mulJ
  GroupIso.MatrixGroup.W3AltDom.invJ GroupIso.MatrixGroup.W3AltDom.isNew
  GroupIso.MatrixGroup.W3AltDom.cands GroupIso.MatrixGroup.W3AltDom.bfsDone
  GroupIso.MatrixGroup.W3AltDom.bfsStep GroupIso.MatrixGroup.W3AltDom.bfsInit
  GroupIso.MatrixGroup.W3AltDom.bfsFuel GroupIso.MatrixGroup.W3AltDom.cosetReps
  GroupIso.MatrixGroup.W3AltDom.cosetIdx GroupIso.MatrixGroup.W3AltDom.regOf
  GroupIso.MatrixGroup.W3AltDom.regAlg GroupIso.MatrixGroup.W3AltDom.jp_polyTime'
  GroupIso.MatrixGroup.W3AltDom.jd_polyTime' GroupIso.MatrixGroup.W3AltDom.jbd_polyTime'
  GroupIso.MatrixGroup.W3AltDom.jo_polyTime' GroupIso.MatrixGroup.W3AltDom.memJ_polyTime'
  GroupIso.MatrixGroup.W3AltDom.mulJ_polyTime' GroupIso.MatrixGroup.W3AltDom.invJ_polyTime'
  GroupIso.MatrixGroup.W3AltDom.isNew_polyTime' GroupIso.MatrixGroup.W3AltDom.cands_polyTime'
  GroupIso.MatrixGroup.W3AltDom.bfsDone_polyTime GroupIso.MatrixGroup.W3AltDom.bfsStep_polyTime
  GroupIso.MatrixGroup.W3AltDom.bfsInit_polyTime GroupIso.MatrixGroup.W3AltDom.bfsFuel_polyTime
  GroupIso.MatrixGroup.W3AltDom.BfsSize GroupIso.MatrixGroup.W3AltDom.bfsStep_size
  GroupIso.MatrixGroup.W3AltDom.cosetReps_polyTime GroupIso.MatrixGroup.W3AltDom.cosetIdx_polyTime'
  GroupIso.MatrixGroup.W3AltDom.regAlg_polyTime

-- Correctness of the coset enumeration, and `nblk_regular`.
#assert_proved GroupIso.MatrixGroup.W3AltDom.isLift_mul GroupIso.MatrixGroup.W3AltDom.isLift_inv
  GroupIso.MatrixGroup.W3AltDom.isLift_one GroupIso.MatrixGroup.W3AltDom.cn_normal
  GroupIso.MatrixGroup.W3AltDom.memJ_iff GroupIso.MatrixGroup.W3AltDom.BfsSem
  GroupIso.MatrixGroup.W3AltDom.bfsInit_sem GroupIso.MatrixGroup.W3AltDom.bfsStep_sem
  GroupIso.MatrixGroup.W3AltDom.cosets_surj GroupIso.MatrixGroup.W3AltDom.nblkJ
  GroupIso.MatrixGroup.W3AltDom.cnJ GroupIso.MatrixGroup.W3AltDom.regAlg_spec
  GroupIso.MatrixGroup.W3AltDom.nblk_regular

-- `thm:alternating-dominant-actions` is proved from the block action of `thm:large-component`
-- and two algorithmic sub-steps (wave 3). Since wave 4, `LC.block_action` and `alt_recognize`
-- are proved, and the theorem rests on `alternating_actions` alone (`Verification/W4AltDom.lean`).
#assert_proved_modulo GroupIso.MatrixGroup.thm_alternating_dominant_actions
  [GroupIso.MatrixGroup.LC.block_action, GroupIso.MatrixGroup.W3AltDom.alt_recognize,
    GroupIso.MatrixGroup.W3AltDom.alternating_actions]

end GroupIso.Verification
