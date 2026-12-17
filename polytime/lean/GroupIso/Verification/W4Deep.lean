import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4, key `Deep`: Step G1 of `tensor:algorithm` (`tensor:G1`, with
`tensor:flag-comparison`, `tensor:flag-layer-inputs`, `thm:group-1`(1) and `transport:fiber`) is
constructed and proved in `ThreeTensor/TTI2/Deep/G1/` (`GroupIso.W4Deep.g1_spec`: the algorithm
`g1A` with the fibre builder `fib1A membA` meets `TTI2.G1Spec`), and
`GroupIso.ThreeTensor.W3Deep.deep_steps` is proved from it and the sub-step
`GroupIso.ThreeTensor.W3Deep.deep_rest` (the other steps and the cost bound, for the dispatcher
with this Step G1).
-/

namespace GroupIso.Verification

open GroupIso.W4Deep in
-- `G1/Coord`: coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` and box selections.
#assert_proved shapeDim_root eG mulVec_root shapeMat_root_congr selT_injective exists_selT selL
  sel_mulVec selL_inj supp_mulVec compF_mul_of' blkHom conjHom

open GroupIso.W4Deep in
-- `G1/Child`, `G1/ChildRep`, `G1/ChildAct`, `G1/ChildOK`: the layer comparisons.
#assert_proved childInst unfl_eG decVec_boxVec decMat_selMatL Tm_mul Tm_injective decVec_cvec
  rhoC repOK_rhoC Phi_L_top Phi_L_bot supp_L_bot supp_of_top child_valid child_top child_bot

open GroupIso.W4Deep in
-- `G1/Basis`, `G1/Fib`: the invariant subspace, the adapted basis and the bottom layer of `N`.
#assert_proved inv_of_gens subK_spec irred_iff colsK_spec bK_isUnit bK_mul_biK triK_of span_fibF

open GroupIso.W4Deep in
-- `G1/Call`, `G1/Quot`, `G1/Fibre`, `G1/Spec`: the children of Step G1 and its correctness.
#assert_proved findK_none_iff tinv_childCall carries_childCall SplitData.q_props
  SplitData.fibIn SplitData.fib_props g1_correct

open GroupIso.W4Deep in
-- `G1/PolyBox`, `G1/PolyG1`, `G1/Main`: polynomial time, and Step G1 meets `G1Spec`.
#assert_proved childInst_polyTime g1A_polyTime fib1A_polyTime g1_spec

-- The steps, reduced to Step G1 (proved) and the remaining sub-step.
#assert_proved_modulo GroupIso.ThreeTensor.W3Deep.deep_steps
  [GroupIso.ThreeTensor.W3Deep.deep_rest]
#assert_proved_modulo GroupIso.ThreeTensor.TTI2.tensor_deep
  [GroupIso.ThreeTensor.W3Deep.deep_rest]

end GroupIso.Verification
