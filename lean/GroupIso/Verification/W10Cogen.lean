import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 10, key `Cogen`: step 1 of `family:representation-reduction` in
characteristic two (`family:representation-reduction`). `W9Cogen.twoEnvCover_alg` is proved
(`Classical/Alg/Cogen/W10/`) from the degree-one case, where the target is the zero module
(`family:representation-reduction`: the whole cogenerator is `I_lin` and `π_lin = 0`; `D(A_ρ)` is a quotient
of `M^{dim M}`, `family:cogenerators`), and the remaining algorithmic sub-step
`W9Cogen.twoEnvCover_alg_sq` (the same computation for an ambient module of degree two). No new
cited axiom.
-/

namespace GroupIso.Verification

-- `Cogen/W10/LinSpan`: degree-one tensor modules are spanned by type images.
#assert_proved GroupIso.W10Cogen.closure_typeImgs_map GroupIso.W10Cogen.mrep
  GroupIso.W10Cogen.mrep_apply GroupIso.W10Cogen.inlV GroupIso.W10Cogen.inrV
  GroupIso.W10Cogen.blockSum_mulVec_inlV GroupIso.W10Cogen.blockSum_mulVec_inrV
  GroupIso.W10Cogen.inlV_add_inrV GroupIso.W10Cogen.kronOneV GroupIso.W10Cogen.kron_one_mulVec
  GroupIso.W10Cogen.shRep GroupIso.W10Cogen.repM_eq GroupIso.W10Cogen.factorMat_eq
  GroupIso.W10Cogen.shRep_cons GroupIso.W10Cogen.shape_span_cons GroupIso.W10Cogen.shape_lin_span

-- `Cogen/W10/LinDual`: `D(A_ρ)` is a quotient of `M^{dim M}`.
#assert_proved GroupIso.W10Cogen.liftB GroupIso.W10Cogen.liftB_apply
  GroupIso.W10Cogen.liftB_equivariant GroupIso.W10Cogen.dualA_eq_sum_liftB
  GroupIso.W10Cogen.dualA_mem_closure_of_lin

-- `Cogen/W10/LinOut`, `Cogen/W10/LinAlg`: the empty answer and the degree-one test.
#assert_proved GroupIso.W10Cogen.mem_of_subsingleton GroupIso.W10Cogen.emptyOut
  GroupIso.W10Cogen.emptyBTM GroupIso.W10Cogen.twoTargetFacts_emptyOut
  GroupIso.W10Cogen.envCover_emptyOut GroupIso.W10Cogen.linT GroupIso.W10Cogen.linT_polyTime
  GroupIso.W10Cogen.linB GroupIso.W10Cogen.linB_iff GroupIso.W10Cogen.linB_polyTime
  GroupIso.W10Cogen.degree_eq_two_of_not_linB

-- `twoEnvCover_alg` and its consumers rest only on the sub-step `twoEnvCover_alg_sq`.
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg [GroupIso.W9Cogen.twoEnvCover_alg_sq]
#assert_proved_modulo GroupIso.W8Cogen.twoTarget_alg [GroupIso.W9Cogen.twoEnvCover_alg_sq]
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.W9Cogen.twoEnvCover_alg_sq]

end GroupIso.Verification
