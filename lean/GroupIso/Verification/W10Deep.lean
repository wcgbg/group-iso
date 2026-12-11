import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 10, key `Deep`: the input condition of Step G7 of `tensor:algorithm`
(`tensor:G7`: `c_h ∈ J(Z)` for every `h ∈ H`) is proved from the solvability of the system
of Step G6 (`GroupIso/ThreeTensor/TTI2/Deep/G6/Joint.lean`, `Pair.lean`, `JInv.lean`):

* the joint matrix group of the current group on the three arguments is the image of `H`, the
  lifts of generators of the selected classical product `D` (`thm:large-component`(3)) are joint
  matrices of elements of `H` (`GroupIso.W10Deep.lift_blocks`, `tensor:pairing-map-its-parameters`), and
  `O_p(H)` acts trivially on the irreducible arguments (`GroupIso.W10Deep.opc_blocks`, `tensor:pairing-map-its-parameters`);
* the invariant pairings `B_i = (V_j ⊗ V_l)^D` are preserved by `H`
  (`GroupIso.W10Deep.bSp_inv`, `tensor:pairing-map-its-parameters`), so the pairing submodule `J(Z)` is
  `H`-invariant (`GroupIso.W10Deep.jSpan_inv`, `tensor:pairing-map-its-parameters`);
* the cocycle identity extends `c_s^b ∈ J(Z)` from the listed generators to all of `H`
  (`GroupIso.W10Deep.tCall_cocycle_mem`, `tensor:change-origin-h`), hence the input condition of
  Step G7 (`GroupIso.W10Deep.g7Input_of`).

`GroupIso.ThreeTensor.W3Deep.deep_steps_g7` is proved from these and the remaining sub-step
`GroupIso.ThreeTensor.W3Deep.deep_steps_g8` (the solvability of the system of Step G6,
`tensor:affine-normalization`; Steps G2 (presentation), G7 and T0–T4 under the input condition of
Step G7; and the cost bound of the candidate lists).
-/

namespace GroupIso.Verification

open GroupIso.W10Deep in
-- `G6/Joint`: the joint action of `H` and the lifts of generators of `D`.
#assert_proved shapeDim_sum3 jSz mv_jMatZ mv_kron_one mv_compMat_single offJ_add_le mv_jMatZ_blk
  shapeMat_sum3_congr decMat_congr_dim decMat_jMat decMat_blkJ jHom_apply GJ_eq rhoJ_apply
  rhoJ_blocks decMat_jGen mem_jInst_iff rhoJ_mem opc_blocks dims3 jInst_valid jLC_valid
  lcAlg_spec dG_normal lift_blocks dG_mem

open GroupIso.W10Deep in
-- `G6/Pair`: the invariant pairings are preserved by `H`.
#assert_proved tensorMatP_pair_ais blks_getD decMat_kronJ mulVec_decMat_eq_zero_iff
  subId_row_dot mem_bSp_iff bSp_inv

open GroupIso.W10Deep in
-- `G6/JInv`: the pairing submodule is `H`-invariant, and after Step G6 every translation lies in
-- it.
#assert_proved kron_mulVec_apply mulVec_ins0 mulVec_ins1 mulVec_ins2 tri_arith eG_lt decFp_vel
  decVec_insG0 decVec_insG1 decVec_insG2 gen_mem0 gen_mem1 gen_mem2 L_insV_mem0 L_insV_mem1
  L_insV_mem2 jSpan_inv cocycle_mem_of_gens decVec_eq_zero_of_allZero tCall_gen_mem
  tCall_cocycle_mem g7Input_of

-- Steps G2 (presentation), G7 and T0–T4 after the origin update, reduced to the sub-step with the
-- input condition of Step G7.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g7
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g8]
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps_g6
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g8]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_steps_g8]

end GroupIso.Verification
