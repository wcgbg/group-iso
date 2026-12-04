import GroupIso.ThreeTensor.Alg3.HeadSolve
import GroupIso.ThreeTensor.Alg2.Steps
import GroupIso.Verification.Audit

/-! Axiom audit for wave 3 of step P5, `Alg3.head_cubic` (the detected part of the equation on
`M`, `tensor:completing-equation-m`): the common definitions (`ThreeTensor/Alg3/CubicDefs.lean`),
the successive pairing equations (`ThreeTensor/Alg3/CubicSucc.lean`), the statement of the cubic
targets (`ThreeTensor/Alg3/CubicDetect.lean`), the detected equations (`ThreeTensor/Alg3/CubicHom*.lean`)
and the two steps (`ThreeTensor/Alg3/CubicSteps.lean`). `head_cubic` is proved modulo the
algorithmic sub-step `W3Cubic.cubic_detection` (`cubic:detection`). -/

namespace GroupIso.Verification

-- `CubicDefs`: common definitions.
#assert_proved GroupIso.ThreeTensor.W3Cubic.withGroup GroupIso.ThreeTensor.W3Cubic.PTr
  GroupIso.ThreeTensor.W3Cubic.PTrG GroupIso.ThreeTensor.W3Cubic.transOutSpec_congr'

-- `CubicDetect`: the definitions of the cubic targets.
#assert_proved GroupIso.ThreeTensor.W3Cubic.tgtOf GroupIso.ThreeTensor.W3Cubic.HomOK

-- `CubicSucc`: the successive pairing equations.
#assert_proved GroupIso.ThreeTensor.W3Cubic.restY GroupIso.ThreeTensor.W3Cubic.restPI
  GroupIso.ThreeTensor.W3Cubic.zero_cocycle GroupIso.ThreeTensor.W3Cubic.rep_unique
  GroupIso.ThreeTensor.W3Cubic.rest_repOK GroupIso.ThreeTensor.W3Cubic.rest_rep_eq
  GroupIso.ThreeTensor.W3Cubic.rest_y GroupIso.ThreeTensor.W3Cubic.rest_valid
  GroupIso.ThreeTensor.W3Cubic.rest_trans GroupIso.ThreeTensor.W3Cubic.permRep_pmul_of_permMul
  GroupIso.ThreeTensor.W3Cubic.transOutSpec_normalize GroupIso.ThreeTensor.W3Cubic.round_valid
  GroupIso.ThreeTensor.W3Cubic.round_spec GroupIso.ThreeTensor.W3Cubic.SState
  GroupIso.ThreeTensor.W3Cubic.encSState GroupIso.ThreeTensor.W3Cubic.SIn
  GroupIso.ThreeTensor.W3Cubic.encSIn GroupIso.ThreeTensor.W3Cubic.dummyPI
  GroupIso.ThreeTensor.W3Cubic.sDone GroupIso.ThreeTensor.W3Cubic.sStep
  GroupIso.ThreeTensor.W3Cubic.sInit GroupIso.ThreeTensor.W3Cubic.sFinal
  GroupIso.ThreeTensor.W3Cubic.sAns GroupIso.ThreeTensor.W3Cubic.sAlg
  GroupIso.ThreeTensor.W3Cubic.TrPre GroupIso.ThreeTensor.W3Cubic.SValid
  GroupIso.ThreeTensor.W3Cubic.sBound GroupIso.ThreeTensor.W3Cubic.SInv
  GroupIso.ThreeTensor.W3Cubic.sMeasure GroupIso.ThreeTensor.W3Cubic.length_encPermL_le'
  GroupIso.ThreeTensor.W3Cubic.length_pmul_le' GroupIso.ThreeTensor.W3Cubic.length_range_le'
  GroupIso.ThreeTensor.W3Cubic.trPre_anti GroupIso.ThreeTensor.W3Cubic.trPre_succ
  GroupIso.ThreeTensor.W3Cubic.sInv_init GroupIso.ThreeTensor.W3Cubic.sStep_decrease
  GroupIso.ThreeTensor.W3Cubic.sInv_step GroupIso.ThreeTensor.W3Cubic.trPre_length
  GroupIso.ThreeTensor.W3Cubic.sAns_spec GroupIso.ThreeTensor.W3Cubic.encPT
  GroupIso.ThreeTensor.W3Cubic.ptup_polyTime GroupIso.ThreeTensor.W3Cubic.ptupSymm_polyTime
  GroupIso.ThreeTensor.W3Cubic.pbase_polyTime GroupIso.ThreeTensor.W3Cubic.pforms_polyTime
  GroupIso.ThreeTensor.W3Cubic.wgT GroupIso.ThreeTensor.W3Cubic.withGroup_eq
  GroupIso.ThreeTensor.W3Cubic.withGroup_polyTime GroupIso.ThreeTensor.W3Cubic.restY_polyTime
  GroupIso.ThreeTensor.W3Cubic.restT GroupIso.ThreeTensor.W3Cubic.restPI_eq
  GroupIso.ThreeTensor.W3Cubic.encRestIn GroupIso.ThreeTensor.W3Cubic.restPI_polyTime
  GroupIso.ThreeTensor.W3Cubic.sStep_polyTime GroupIso.ThreeTensor.W3Cubic.successive_pairing_alg

-- `CubicSteps`: the successive step.
#assert_proved GroupIso.ThreeTensor.W3Cubic.successive_pairing

-- `CubicHomDefs`: the list-level detected equations.
#assert_proved GroupIso.ThreeTensor.W3Cubic.outerV GroupIso.ThreeTensor.W3Cubic.vecSubP
  GroupIso.ThreeTensor.W3Cubic.tmatVecP GroupIso.ThreeTensor.W3Cubic.rowF
  GroupIso.ThreeTensor.W3Cubic.colF GroupIso.ThreeTensor.W3Cubic.fMV
  GroupIso.ThreeTensor.W3Cubic.fTV GroupIso.ThreeTensor.W3Cubic.homRowsP
  GroupIso.ThreeTensor.W3Cubic.bPairsP GroupIso.ThreeTensor.W3Cubic.bOfP
  GroupIso.ThreeTensor.W3Cubic.funcsP GroupIso.ThreeTensor.W3Cubic.coefRowsP
  GroupIso.ThreeTensor.W3Cubic.comboP GroupIso.ThreeTensor.W3Cubic.n2P
  GroupIso.ThreeTensor.W3Cubic.lzs GroupIso.ThreeTensor.W3Cubic.lts GroupIso.ThreeTensor.W3Cubic.piT
  GroupIso.ThreeTensor.W3Cubic.homFs GroupIso.ThreeTensor.W3Cubic.bOf
  GroupIso.ThreeTensor.W3Cubic.eqPI GroupIso.ThreeTensor.W3Cubic.tgtEqs
  GroupIso.ThreeTensor.W3Cubic.tgtFuncs GroupIso.ThreeTensor.W3Cubic.detAlg

-- `CubicHomPoly`: their polynomial time.
#assert_proved GroupIso.ThreeTensor.W3Cubic.kernel_polyTime₄
  GroupIso.ThreeTensor.W3Cubic.spanBasis_polyTime₄ GroupIso.ThreeTensor.W3Cubic.outerV_polyTime
  GroupIso.ThreeTensor.W3Cubic.outerV_polyTime' GroupIso.ThreeTensor.W3Cubic.vecSubP_polyTime
  GroupIso.ThreeTensor.W3Cubic.vecSubP_polyTime' GroupIso.ThreeTensor.W3Cubic.tmatVecP_polyTime
  GroupIso.ThreeTensor.W3Cubic.tmatVecP_polyTime' GroupIso.ThreeTensor.W3Cubic.rowF_polyTime
  GroupIso.ThreeTensor.W3Cubic.rowF_polyTime' GroupIso.ThreeTensor.W3Cubic.colF_polyTime
  GroupIso.ThreeTensor.W3Cubic.colF_polyTime' GroupIso.ThreeTensor.W3Cubic.fMV_polyTime
  GroupIso.ThreeTensor.W3Cubic.fMV_polyTime' GroupIso.ThreeTensor.W3Cubic.fTV_polyTime
  GroupIso.ThreeTensor.W3Cubic.fTV_polyTime' GroupIso.ThreeTensor.W3Cubic.encHomIn
  GroupIso.ThreeTensor.W3Cubic.homRowsP_polyTime GroupIso.ThreeTensor.W3Cubic.bPairsP_polyTime
  GroupIso.ThreeTensor.W3Cubic.bOfP_polyTime GroupIso.ThreeTensor.W3Cubic.funcsP_polyTime
  GroupIso.ThreeTensor.W3Cubic.coefRowsP_polyTime GroupIso.ThreeTensor.W3Cubic.comboP_polyTime
  GroupIso.ThreeTensor.W3Cubic.n2P_polyTime GroupIso.ThreeTensor.W3Cubic.qgens_polyTime
  GroupIso.ThreeTensor.W3Cubic.qdims_polyTime GroupIso.ThreeTensor.W3Cubic.qreps_polyTime
  GroupIso.ThreeTensor.W3Cubic.qP_polyTime GroupIso.ThreeTensor.W3Cubic.qN_polyTime
  GroupIso.ThreeTensor.W3Cubic.qc_polyTime GroupIso.ThreeTensor.W3Cubic.encYT
  GroupIso.ThreeTensor.W3Cubic.lmsP GroupIso.ThreeTensor.W3Cubic.lmsP_polyTime
  GroupIso.ThreeTensor.W3Cubic.lzs_polyTime GroupIso.ThreeTensor.W3Cubic.ybase_polyTime
  GroupIso.ThreeTensor.W3Cubic.tbase_polyTime GroupIso.ThreeTensor.W3Cubic.lts_polyTime
  GroupIso.ThreeTensor.W3Cubic.piT_polyTime GroupIso.ThreeTensor.W3Cubic.homFs_polyTime
  GroupIso.ThreeTensor.W3Cubic.bOf_polyTime GroupIso.ThreeTensor.W3Cubic.eqT
  GroupIso.ThreeTensor.W3Cubic.eqPI_eq GroupIso.ThreeTensor.W3Cubic.eqPI_polyTime
  GroupIso.ThreeTensor.W3Cubic.tgtEqs_polyTime GroupIso.ThreeTensor.W3Cubic.tgtFuncs_polyTime
  GroupIso.ThreeTensor.W3Cubic.detAlg_polyTime

-- `CubicHomDec`: decoding the list arithmetic.
#assert_proved GroupIso.ThreeTensor.W3Cubic.unflatM GroupIso.ThreeTensor.W3Cubic.flatM
  GroupIso.ThreeTensor.W3Cubic.unflatM_flatM GroupIso.ThreeTensor.W3Cubic.unflatLin
  GroupIso.ThreeTensor.W3Cubic.sum_finProd GroupIso.ThreeTensor.W3Cubic.finProd_div
  GroupIso.ThreeTensor.W3Cubic.finProd_mod GroupIso.ThreeTensor.W3Cubic.decVec_outerV
  GroupIso.ThreeTensor.W3Cubic.outerV_dot GroupIso.ThreeTensor.W3Cubic.decVec_vecSubP
  GroupIso.ThreeTensor.W3Cubic.decVec_tmatVecP GroupIso.ThreeTensor.W3Cubic.vel_rowF
  GroupIso.ThreeTensor.W3Cubic.vel_colF GroupIso.ThreeTensor.W3Cubic.decVec_fMV
  GroupIso.ThreeTensor.W3Cubic.decVec_fTV GroupIso.ThreeTensor.W3Cubic.fTV_dot
  GroupIso.ThreeTensor.W3Cubic.decVec_comboP GroupIso.ThreeTensor.W3Cubic.coefRow_dot
  GroupIso.ThreeTensor.W3Cubic.coefRowsP_mulVec_eq_zero

-- `CubicHomMath`: equivariance and coboundaries on generators.
#assert_proved GroupIso.ThreeTensor.W3Cubic.genGroup_ind GroupIso.ThreeTensor.W3Cubic.EquivAt
  GroupIso.ThreeTensor.W3Cubic.equiv_one GroupIso.ThreeTensor.W3Cubic.equiv_mul
  GroupIso.ThreeTensor.W3Cubic.equiv_inv GroupIso.ThreeTensor.W3Cubic.CobAt
  GroupIso.ThreeTensor.W3Cubic.cob_one GroupIso.ThreeTensor.W3Cubic.cob_mul
  GroupIso.ThreeTensor.W3Cubic.cob_inv

-- `CubicHomGen`: generic correctness.
#assert_proved GroupIso.ThreeTensor.W3Cubic.genL_dec GroupIso.ThreeTensor.W3Cubic.dotP_lt'
  GroupIso.ThreeTensor.W3Cubic.pairs_mulVec_iff GroupIso.ThreeTensor.W3Cubic.comboLin
  GroupIso.ThreeTensor.W3Cubic.spanVecs_eq_range GroupIso.ThreeTensor.W3Cubic.n2P_mem
  GroupIso.ThreeTensor.W3Cubic.n2P_len GroupIso.ThreeTensor.W3Cubic.n2P_wf

-- `CubicHomSpec`: correctness for one target.
#assert_proved GroupIso.ThreeTensor.W3Cubic.hD_eq GroupIso.ThreeTensor.W3Cubic.hDT_eq
  GroupIso.ThreeTensor.W3Cubic.piT_eq GroupIso.ThreeTensor.W3Cubic.mem_J_iff
  GroupIso.ThreeTensor.W3Cubic.rowsD GroupIso.ThreeTensor.W3Cubic.homFs_eq
  GroupIso.ThreeTensor.W3Cubic.lzs_get GroupIso.ThreeTensor.W3Cubic.lts_get
  GroupIso.ThreeTensor.W3Cubic.SysOK GroupIso.ThreeTensor.W3Cubic.rows_iff
  GroupIso.ThreeTensor.W3Cubic.sysOK_iff_homOK GroupIso.ThreeTensor.W3Cubic.homFs_homOK
  GroupIso.ThreeTensor.W3Cubic.homOK_apply_mem

-- `CubicHomMain`: the detected equations.
#assert_proved GroupIso.ThreeTensor.W3Cubic.valid_setPoints GroupIso.ThreeTensor.W3Cubic.fMat
  GroupIso.ThreeTensor.W3Cubic.bOf_eq GroupIso.ThreeTensor.W3Cubic.bPairs_iff
  GroupIso.ThreeTensor.W3Cubic.bOf_gen GroupIso.ThreeTensor.W3Cubic.funcs_iff
  GroupIso.ThreeTensor.W3Cubic.mem_n2_iff GroupIso.ThreeTensor.W3Cubic.eqPI_valid
  GroupIso.ThreeTensor.W3Cubic.eqPI_x GroupIso.ThreeTensor.W3Cubic.eqPI_y

-- The two steps and the target, modulo the cubic targets.
#assert_proved_modulo GroupIso.ThreeTensor.W3Cubic.detected_equations
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.head_cubic
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.head_solve_nontrivial
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.head_solve
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg3.deg3_cover_solve_alg
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_cover_solve
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_coset_solve
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]
#assert_proved_modulo GroupIso.ThreeTensor.Alg.deg3_local_step
  [GroupIso.ThreeTensor.W3Cubic.cubic_detection]

end GroupIso.Verification
