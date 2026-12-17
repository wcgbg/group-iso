import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-! Axiom audit for wave 9, key `Cubic`: the partition `2 + 1` of `cubic:detection` (proof of `cubic:detection`; the partition at `cubic:independent-factors`). `W8Cubic.fp_detect_two_one` is
proved (`ThreeTensor/Alg3/W9Cubic/*.lean`): two positions of the prime-field cubic module on one
factor of the central product and the third on another. It uses the new cited axiom
`Cited.steinberg_cubic_witness_two_one` (derived form of [SteinbergLectures, Thms 41 and 43] with
the square constituents of [GuralnickTiep2005, §3.2], `cubic:detection`: actual submodules with
one composition type outside degree two, stated over `F_p` because the two factors may have
different defining fields), the socle argument (`cubic:socle-witness`), and the socle exclusion of
`tensor:insertion-support` (ii) for this target (`tensor:insertion-support`), proved from
`Classical.tensor_insertion_support` for two copies of the repeated factor and prime-field
descent (`tensor:insertion-support`). Hence the whole detection property of `cubic:detection`, the cubic
head `Alg3.head_cubic` and the local step of `thm:deg3` are proved.

Wave 10 removed the axiom `Cited.steinberg_cubic_witness_two_one`: its statement is now the theorem
`W10Ax.cubic_witness_two_one`, proved from `W10Ax.square_witness` (see
`Verification/W10Ax.lean`). -/

namespace GroupIso.Verification

-- `Cited/Structural/SteinbergCubicMixed.lean`: the predicates of the new axiom.
#assert_proved GroupIso.Cited.natMatC GroupIso.Cited.IsNatFp GroupIso.Cited.OccursDeg2Fp

-- `W9Cubic/Square.lean`: the square socle exclusion, over the defining field and over `F_p`.
#assert_proved GroupIso.W9Cubic.coord_mem GroupIso.W9Cubic.mem_of_coord
  GroupIso.W9Cubic.rTensor_map_id GroupIso.W9Cubic.comm_map_id GroupIso.W9Cubic.natAct_of
  GroupIso.W9Cubic.sq_pullback GroupIso.W9Cubic.sq_hom_K GroupIso.W9Cubic.trace_dual_K
  GroupIso.W9Cubic.addHom_algebraMap GroupIso.W9Cubic.trace_klin GroupIso.W9Cubic.fv_fv
  GroupIso.W9Cubic.square_descent GroupIso.W9Cubic.square_hom_inv

-- `W9Cubic/TwoOne.lean`: the socle of `T/J(T)` and the socle argument for the partition `2 + 1`.
#assert_proved GroupIso.W9Cubic.sgl GroupIso.W9Cubic.jSub GroupIso.W9Cubic.mem_jSub_iff
  GroupIso.W9Cubic.symm_equiv GroupIso.W9Cubic.jSub_inv GroupIso.W9Cubic.mem_invariants_of_dep
  GroupIso.W9Cubic.mem_jSub_of_fix_left GroupIso.W9Cubic.mem_jSub_of_fix_right
  GroupIso.W9Cubic.mem_jSub_of_nat_map GroupIso.W9Cubic.sq_comap GroupIso.W9Cubic.fix_of_sqIso
  GroupIso.W9Cubic.isq_iff GroupIso.W9Cubic.nat_in_sq GroupIso.W9Cubic.depOn_tprod
  GroupIso.W9Cubic.tensorComm_equiv GroupIso.W9Cubic.jSub_sq GroupIso.W9Cubic.deg_of_sqIso
  GroupIso.W9Cubic.soc_not_deg2 GroupIso.W9Cubic.core_detect GroupIso.W9Cubic.sb_pair
  GroupIso.W9Cubic.detect_three GroupIso.W9Cubic.detect_two GroupIso.W9Cubic.detect_one
  GroupIso.W9Cubic.two_one_detect

-- `W8Cubic/FpCover.lean`: the target and the multi-factor detection.
#assert_proved GroupIso.W8Cubic.not_occursDeg2Fp_of_kills GroupIso.W8Cubic.fp_detect_two_one
  GroupIso.W8Cubic.fp_detect_multi GroupIso.W8Cubic.fp_detect

-- The consumers, now proved: `cubic:detection`, the cubic head and the local step of `thm:deg3`.
#assert_proved GroupIso.W8Cubic.tgt_detect GroupIso.W4Cubic.target_simple_detect
  GroupIso.W4Cubic.cubic_targets_detect GroupIso.W4Cubic.targets_detect
  GroupIso.ThreeTensor.W3Cubic.cubic_detection GroupIso.ThreeTensor.W3Cubic.detected_equations
  GroupIso.ThreeTensor.Alg3.head_cubic GroupIso.ThreeTensor.Alg3.head_solve_nontrivial
  GroupIso.ThreeTensor.Alg3.head_solve GroupIso.ThreeTensor.Alg3.deg3_cover_solve_alg
  GroupIso.ThreeTensor.Alg.deg3_cover_solve GroupIso.ThreeTensor.Alg.deg3_coset_solve
  GroupIso.ThreeTensor.Alg.deg3_local_step

end GroupIso.Verification
