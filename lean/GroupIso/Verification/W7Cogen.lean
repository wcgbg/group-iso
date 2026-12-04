import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 7, key `Cogen`: step 1 of `family:representation-reduction` in
characteristic two (`family:representation-reduction`). The kernel presentation (`family:representation-reduction`:
intertwining equations for `Hom_D(U, ker π)` for the trivial, natural and dual types, simplicity of
these types over `F_p`, and the greedy choice of maps whose images are not in the sum already
constructed) is proved in `Classical/Alg/Cogen/W7/` (`W7Cogen.kerPres_alg`), with its
polynomial-time certificate. `W3Cogen.twoModel_of_fieldData` is proved from it and the remaining
algorithmic sub-step `W7Cogen.twoModel_core` (the construction apart from the kernel presentation,
`family:representation-reduction`). No new cited axiom.
-/

namespace GroupIso.Verification

-- `Cogen/W7/KerDefs`: the algorithm.
#assert_proved GroupIso.W7Cogen.annL GroupIso.W7Cogen.trL GroupIso.W7Cogen.rmulW
  GroupIso.W7Cogen.pqCoef GroupIso.W7Cogen.pqRow GroupIso.W7Cogen.pqRows GroupIso.W7Cogen.solMats
  GroupIso.W7Cogen.condsOf GroupIso.W7Cogen.qsTriv GroupIso.W7Cogen.qsNat GroupIso.W7Cogen.qsDual
  GroupIso.W7Cogen.itemsOf GroupIso.W7Cogen.kerItemsT GroupIso.W7Cogen.kerStep
  GroupIso.W7Cogen.kerAlgT GroupIso.W7Cogen.kerAlg

-- `Cogen/W7/KerPolyTime`: polynomial time.
#assert_proved GroupIso.W7Cogen.annL_polyTime GroupIso.W7Cogen.trL_polyTime
  GroupIso.W7Cogen.rmulW_polyTime GroupIso.W7Cogen.pqCoef_polyTime GroupIso.W7Cogen.annL_polyTime'
  GroupIso.W7Cogen.trL_polyTime' GroupIso.W7Cogen.rmulW_polyTime' GroupIso.W7Cogen.pqCoef_polyTime'
  GroupIso.W7Cogen.pqRow_polyTime GroupIso.W7Cogen.pqRow_polyTime' GroupIso.W7Cogen.pqRows_polyTime
  GroupIso.W7Cogen.solMats_polyTime GroupIso.W7Cogen.solMats_polyTime'
  GroupIso.W7Cogen.condsOf_polyTime GroupIso.W7Cogen.qsTriv_polyTime GroupIso.W7Cogen.qsNat_polyTime
  GroupIso.W7Cogen.qsDual_polyTime GroupIso.W7Cogen.itemsOf_polyTime
  GroupIso.W7Cogen.condsOf_polyTime' GroupIso.W7Cogen.qsTriv_polyTime'
  GroupIso.W7Cogen.qsNat_polyTime' GroupIso.W7Cogen.qsDual_polyTime'
  GroupIso.W7Cogen.itemsOf_polyTime' GroupIso.W7Cogen.kerItemsT_polyTime
  GroupIso.W7Cogen.kerStep_polyTime GroupIso.W7Cogen.length_enc_kerStep_le
  GroupIso.W7Cogen.kerAlgT_polyTime GroupIso.W7Cogen.kerArgs GroupIso.W7Cogen.kerArgs_polyTime
  GroupIso.W7Cogen.kerAlg_polyTime

-- `Cogen/W7/KerLin`: the linear systems.
#assert_proved GroupIso.W7Cogen.rmulW_dec GroupIso.W7Cogen.length_rmulW GroupIso.W7Cogen.trL_dec
  GroupIso.W7Cogen.decMat_nil GroupIso.W7Cogen.decMat_mulVec_apply
  GroupIso.W7Cogen.mem_spanVecs_iff_annL GroupIso.W7Cogen.annL_mul_eq_iff GroupIso.W7Cogen.pqRow_dot
  GroupIso.W7Cogen.mem_pqRows_iff GroupIso.W7Cogen.CondHolds GroupIso.W7Cogen.mem_pqRows_ker
  GroupIso.W7Cogen.solMats_sol GroupIso.W7Cogen.mem_span_solMats GroupIso.W7Cogen.condsOf_iff
  GroupIso.W7Cogen.genCond_iff

-- `Cogen/W7/KerSimple`: the kernel types are simple over `F_p`.
#assert_proved GroupIso.W7Cogen.fin_one_simple GroupIso.W7Cogen.nat_simple
  GroupIso.W7Cogen.dual_simple GroupIso.W7Cogen.kerType_simple

-- `Cogen/W7/KerHom`: maps from the kernel types.
#assert_proved GroupIso.W7Cogen.kron_one_apply GroupIso.W7Cogen.cpy GroupIso.W7Cogen.sum_fpe
  GroupIso.W7Cogen.kron_one_mulVec_cpy GroupIso.W7Cogen.copyMat GroupIso.W7Cogen.mulVec_cpy
  GroupIso.W7Cogen.mulVec_eq_sum_copyMat GroupIso.W7Cogen.e1 GroupIso.W7Cogen.kron_one_one_mulVec
  GroupIso.W7Cogen.exists_gen GroupIso.W7Cogen.grp_induction GroupIso.W7Cogen.uM GroupIso.W7Cogen.rM
  GroupIso.W7Cogen.rM_mul GroupIso.W7Cogen.rM_inv_mul GroupIso.W7Cogen.uM_mul
  GroupIso.W7Cogen.uM_mul_inv GroupIso.W7Cogen.HomK GroupIso.W7Cogen.equiv_of_gens

-- `Cogen/W7/KerSol`: the solutions of the listed systems.
#assert_proved GroupIso.W7Cogen.NAo GroupIso.W7Cogen.NEo GroupIso.W7Cogen.NIo GroupIso.W7Cogen.NEpio
  GroupIso.W7Cogen.NIAo GroupIso.W7Cogen.restTy GroupIso.W7Cogen.condsTy
  GroupIso.W7Cogen.mem_kerItemsT GroupIso.W7Cogen.rest_iff GroupIso.W7Cogen.qTy
  GroupIso.W7Cogen.restTy_eq GroupIso.W7Cogen.SolTy GroupIso.W7Cogen.solTy_iff
  GroupIso.W7Cogen.natGL_of_gen GroupIso.W7Cogen.genCond_iff_equiv GroupIso.W7Cogen.solTy_iff_homK
  GroupIso.W7Cogen.decMat_mul_one_mulVec GroupIso.W7Cogen.EntryOK GroupIso.W7Cogen.entryOK_of_homK
  GroupIso.W7Cogen.homK_copy

-- `Cogen/W7/KerGreedy`: the greedy choice.
#assert_proved GroupIso.W7Cogen.Rng GroupIso.W7Cogen.Indep GroupIso.W7Cogen.mem_rng_nil
  GroupIso.W7Cogen.sum_cons GroupIso.W7Cogen.consFam GroupIso.W7Cogen.mem_rng_cons
  GroupIso.W7Cogen.indep_nil GroupIso.W7Cogen.indep_cons GroupIso.W7Cogen.Inv
  GroupIso.W7Cogen.den_le_rng GroupIso.W7Cogen.rng_inv GroupIso.W7Cogen.colOfR_mem_of_all
  GroupIso.W7Cogen.spanVecs_append GroupIso.W7Cogen.mem_spanVecs_cols GroupIso.W7Cogen.kerStep_inv
  GroupIso.W7Cogen.fold_inv

-- `Cogen/W7/KerMain`: the kernel presentation.
#assert_proved GroupIso.W7Cogen.kerAlg_spec GroupIso.W7Cogen.kerPres_alg
  GroupIso.W7Cogen.setKer_polyTime

-- The characteristic-two construction rests only on the construction apart from the kernel
-- presentation.
#assert_proved_modulo GroupIso.Classical.W3Cogen.twoModel_of_fieldData
  [GroupIso.W7Cogen.twoModel_core]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.W7Cogen.twoModel_core]

end GroupIso.Verification
