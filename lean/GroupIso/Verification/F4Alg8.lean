import GroupIso.Classical.F4Alg8.PrimMain
import GroupIso.Classical.F4Alg8.InsSum
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 4, key `Alg8` (algorithmic clauses of section 8 lemmas whose
mathematics was already proved):

* `tensor:cubic-cohomology`, the clause "a cocycle … specified by its values
  on the generators has a unique `b` …, computable by solving these linear equations on
  generators": `Classical.tensor_cubic_cohomology_alg` (`Classical/F4Alg8/PrimMain.lean`).
* `tensor:insertion-support`, "These assertions apply componentwise with fixed
  multiplicities": `Classical.tensor_insertion_support_sum` (`Classical/F4Alg8/InsSum.lean`),
  clauses (i) and (ii) for a finite direct sum of cubic products of slot modules (repetitions
  allowed) with `J(T) = ⊕_l J(T_l)`.

-/

namespace GroupIso.Verification

-- `tensor:cubic-cohomology`, the computation of the primitive `b`.
#assert_proved GroupIso.Classical.tensor_cubic_cohomology_alg
  GroupIso.F4Alg8.primAlg_spec GroupIso.F4Alg8.primAlg_polyTime GroupIso.F4Alg8.prim_glue
  GroupIso.F4Alg8.fixedMod_of_gens GroupIso.F4Alg8.PrimInst.eqs_iff
  GroupIso.F4Alg8.mem_spanVecs_iff_perp GroupIso.F4Alg8.eqRow_dot GroupIso.F4Alg8.sys_iff
  GroupIso.F4Alg8.eqsL_polyTime

-- `tensor:insertion-support`, componentwise with fixed multiplicities.
#assert_proved GroupIso.Classical.tensor_insertion_support_sum GroupIso.F4Alg8.projSubquot
  GroupIso.F4Alg8.simpleSubquot_proj

end GroupIso.Verification
