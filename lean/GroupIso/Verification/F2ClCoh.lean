import GroupIso.Classical.F2ClCoh.InsertionDescentGen
import GroupIso.Classical.F2ClCoh.InsMain
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 2, key `ClCoh`. The parts of `tensor:insertion-support` and
`tensor:cubic-cohomology` left open in wave 1 are stated and proved:

* `tensor:insertion-support`, (iii), algorithmic clause (`tensor:insertion-support`):
  `tensor_insertion_support_alg` (a polynomial-time algorithm over a presented `F_q` returning
  bases of `B_i`, the matrix of `𝒥_T`, bases of `J(T)` and of `ker 𝒥_T`, bases of `Hom_D(U, T_i)`
  and `Hom_D(U, T)`, and the maps `κ_{i,η} ∘ f`, with their specification `InsSpec`) and
  `tensor_insertion_support_alg_full` (for `D = KProd` in the stable range and slot modules, the
  computed kernel is empty)
  (`Classical/F2ClCoh/InsMain.lean`);
* `tensor:insertion-support` and `tensor:cubic-cohomology`, prime-field descent for positions of different natural dimensions:
  `tensor_insertion_support_descent_gen` and `tensor_cubic_cohomology_descent_gen`
  (`Classical/F2ClCoh/InsertionDescentGen.lean`).

No new cited axiom; `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

-- `tensor:insertion-support` (iii), the algorithmic clause.
#assert_proved GroupIso.Classical.tensor_insertion_support_alg
  GroupIso.Classical.tensor_insertion_support_alg_full GroupIso.Classical.insSpec_kprod
  GroupIso.Classical.kerList_nil GroupIso.Classical.finrank_pB_eq
  GroupIso.F2ClCoh.insAlg_spec GroupIso.F2ClCoh.insAlg_polyTime
  GroupIso.F2ClCoh.inv_spec GroupIso.F2ClCoh.hom_spec
  GroupIso.F2ClCoh.mem_spanVecs_invQ GroupIso.F2ClCoh.mem_spanVecs_homQ
  GroupIso.F2ClCoh.decMat_kronQ GroupIso.F2ClCoh.decVec_col1 GroupIso.F2ClCoh.decVec_col2
  GroupIso.F2ClCoh.decVec_col3 GroupIso.F2ClCoh.kap1_decode GroupIso.F2ClCoh.kap2_decode
  GroupIso.F2ClCoh.kap3_decode GroupIso.F2ClCoh.kronE_symm_map GroupIso.F2ClCoh.kronE3_symm_map
  GroupIso.F2ClCoh.kronE3_symm_kappa₂ GroupIso.F2ClCoh.kronE3_symm_kappa₃
  GroupIso.F2ClCoh.invariant_of_gens GroupIso.F2ClCoh.intertwines_of_gens
  GroupIso.F2ClCoh.kronQ_polyTime GroupIso.F2ClCoh.invRows_polyTime
  GroupIso.F2ClCoh.hRows_polyTime GroupIso.F2ClCoh.jCols_polyTime
  GroupIso.F2ClCoh.colMat_polyTime GroupIso.F2ClCoh.kapAll_polyTime

-- `tensor:insertion-support` / `tensor:cubic-cohomology`, prime-field descent, any dimensions.
#assert_proved GroupIso.Classical.tensor_insertion_support_descent_gen
  GroupIso.Classical.tensor_cubic_cohomology_descent_gen
  GroupIso.F2ClCoh.triMapG_bijective GroupIso.F2ClCoh.triMapG_equivariant
  GroupIso.F2ClCoh.mem_pairingSubG_iff GroupIso.F2ClCoh.h0_descentG GroupIso.F2ClCoh.h1_descentG
  GroupIso.F2ClCoh.pairMapG_bijective GroupIso.F2ClCoh.exists_pairG_invariant

end GroupIso.Verification
