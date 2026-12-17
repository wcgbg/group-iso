import GroupIso.Deg2.Alg.Deg3Bridge
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key `Bridge`: the two steps of the local step of the cubic recursion
template on call states (`thm:deg3`, `sec:deg2`).

* `GroupIso.Deg2.W3Bridge.natural_modules` is proved: the algorithm `W4Bridge.nmAlg` decomposes
  every active factor into simple `H_D`-submodules and lists the matrices of the generators on
  them; its correctness uses the irreducibility of the natural modules over `F_p`
  (`W4Bridge.natRep_addIrreducible`, root elements with a parameter) and the similarity calculus
  for tensor modules (`W4Bridge.SimFam`).
* `GroupIso.Deg2.W3Bridge.normal_core` was proved modulo `W4Bridge.classical_gens_normal_gap`,
  the case `C_* < c` with `C_*` small, outside the regime of the paper; `normal_core_large` and
  `Alg.deg3_local_bridge_large` (used by `Alg.deg3_recursion_of_template`) are proved without it.
  Since wave 8, `normal_core`, `W4Bridge.classical_gens_normal` and `Alg.deg3_local_bridge` are
  stated for every `C_* ≥ C₂`, `classical_gens_normal_gap` is deleted, and the three are checked
  as fully proved in `Verification/W8Gap.lean`.
-/

namespace GroupIso.Verification

-- The normal classical core (`Deg2/W4Bridge/NormalCore.lean`, `Deg2/Alg/BridgeSteps.lean`).
#assert_proved GroupIso.Deg2.W3R4.selAlg_spec_wit_eq GroupIso.W4Bridge.ClassGensN
  GroupIso.W4Bridge.ClassGensN.classGens GroupIso.W4Bridge.selAlg_specN_of_index
  GroupIso.W4Bridge.selAlg_specN GroupIso.W4Bridge.selAlg_specN_large
  GroupIso.W4Bridge.classical_gens_normal_large GroupIso.W4Bridge.jgOf_genGroup_N
  GroupIso.W4Bridge.jgOf_normal GroupIso.W4Bridge.jgOf_ker_le
  GroupIso.Deg2.W3Bridge.normalCore_jgOf GroupIso.Deg2.W3Bridge.normal_core_large
  GroupIso.Deg2.Alg.deg3_local_bridge_of GroupIso.Deg2.Alg.deg3_local_bridge_large

-- Similarity of matrix families and tensor modules (`Deg2/W4Bridge/SimFam.lean`, `Blocks.lean`).
#assert_proved GroupIso.W4Bridge.SimFam GroupIso.W4Bridge.SimFam.refl GroupIso.W4Bridge.SimFam.symm
  GroupIso.W4Bridge.SimFam.trans GroupIso.W4Bridge.SimFam.of_reindex GroupIso.W4Bridge.SimFam.kron
  GroupIso.W4Bridge.SimFam.blockSum GroupIso.W4Bridge.SimFam.kron_assoc
  GroupIso.W4Bridge.SimFam.kron_blockSum_left GroupIso.W4Bridge.SimFam.kron_blockSum_right
  GroupIso.W4Bridge.SimFam.blockSum_assoc GroupIso.W4Bridge.kron_shapeMat_prodC
  GroupIso.W4Bridge.compMat_expC GroupIso.W4Bridge.shapeMat_expShape
  GroupIso.W4Bridge.degree_expShape GroupIso.W4Bridge.idx_expShape
  GroupIso.W4Bridge.simFam_blocks GroupIso.W4Bridge.SimFam.dual
  GroupIso.W4Bridge.simFam_dualSingles GroupIso.W4Bridge.simFam_one_replicate

-- Semisimple modules of a cover (`Deg2/W4Bridge/Isotypic.lean`).
#assert_proved GroupIso.W4Bridge.summand_simple GroupIso.W4Bridge.socle_eq_top
  GroupIso.W4Bridge.simple_iso

-- Irreducibility of the natural modules over `F_p` (`Deg2/W4Bridge/NatIrredRoot.lean`,
-- `NatIrred.lean`).
#assert_proved GroupIso.W4Bridge.eq_top_of_line GroupIso.W4Bridge.exists_not_mem_of_ne_bot
  GroupIso.W4Bridge.sl_addIrred GroupIso.W4Bridge.sp_addIrred GroupIso.W4Bridge.su_addIrred
  GroupIso.W4Bridge.omega_addIrred GroupIso.W4Bridge.natural_addIrred
  GroupIso.W4Bridge.dual_addIrred GroupIso.W4Bridge.natRep_addIrreducible
  GroupIso.W4Bridge.natActD_addIrreducible

-- The natural modules: algorithm and correctness (`Deg2/W4Bridge/Nat*.lean`).
#assert_proved GroupIso.W4Bridge.nmAlg GroupIso.W4Bridge.nmAlg_polyTime
  GroupIso.W4Bridge.restrictHom GroupIso.W4Bridge.matOn_eq_restrictHom
  GroupIso.W4Bridge.ginv_iff_invariant_gen GroupIso.W4Bridge.wf_matOn GroupIso.W4Bridge.blkOf_li
  GroupIso.W4Bridge.blkOf_simple GroupIso.W4Bridge.sum_length_blkOf GroupIso.W4Bridge.iSup_blkOf
  GroupIso.W4Bridge.mem_natBlocks GroupIso.W4Bridge.natBlocks_filter
  GroupIso.W4Bridge.map_blkIdxOf GroupIso.W4Bridge.blockRep GroupIso.W4Bridge.blockIso
  GroupIso.W4Bridge.decMat_elemData GroupIso.W4Bridge.coverRel_core
  GroupIso.W4Bridge.decomp_active GroupIso.W4Bridge.natBlock_facts GroupIso.W4Bridge.natBlockRep
  GroupIso.W4Bridge.natRepOKp_N GroupIso.W4Bridge.homOnGens_eq_monoid
  GroupIso.W4Bridge.natRepOKp_unique GroupIso.W4Bridge.natReps_wf GroupIso.W4Bridge.natReps_len
  GroupIso.W4Bridge.natBlockRep' GroupIso.W4Bridge.iSup_blkIdxOf
  GroupIso.W4Bridge.sum_ndK_blkIdxOf GroupIso.W4Bridge.natFaithful GroupIso.W4Bridge.natBudget
  GroupIso.W4Bridge.natClassical GroupIso.W4Bridge.natShape_degree GroupIso.W4Bridge.natShape_idx
  GroupIso.W4Bridge.natFactor_sim GroupIso.W4Bridge.natFixedCopies
  GroupIso.Deg2.W3Bridge.natOK_nmAlg GroupIso.Deg2.W3Bridge.natural_modules

-- The targets: `natural_modules` is proved (above); `normal_core` and the local step on call
-- states are proved (since wave 8, checked in `Verification/W8Gap.lean`).

end GroupIso.Verification
