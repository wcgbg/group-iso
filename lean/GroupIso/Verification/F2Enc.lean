import GroupIso.Deg2.Enc.Sym
import GroupIso.Verification.Audit

/-! Axiom audit for faithfulness wave 2, key `Enc`.

* `GroupIso.Deg2.thm_deg2_symEnc` (**`thm:deg2`**, `thm:deg2`) and
  `GroupIso.MTC.thm_deg1_symEnc_prime` (**`thm:deg1`**, `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`, for `q = p` prime)
  for groups in the original encoding of `prelim:group-encoding` with a nontrivial additive kernel
  `A = ker π` (`QTMTSymInst`, `GroupIso/Deg2/Enc/SymDefs.lean`), from the generic reduction
  `F2Enc.sym_of_perm_Fp` (`GroupIso/Deg2/Enc/Sym.lean`, `GroupIso/F2Enc/*.lean`).
* The steps of the reduction: the kernel of the visible action from a presentation
  (`F2Enc.basis_spec`, `prelim:homomorphism-kernels`, `transport:local-size`), the span closure
  (`F2Enc.kerB_spec`), the instance for the visible image (`F2Enc.jinst_validOver`), the lifting
  of answers (`F2Enc.fixE_spec`, `F2Enc.kerGensC_spec`, `prelim:translations-from-linear-kernel`), correctness
  (`F2Enc.symAlg_specFp`) and polynomial time (`F2Enc.symAlg_polyTime`).

No new cited axioms: the reduction uses `Cited.sims71_membership` and `Cited.kl90_presentation`
(already cited at `prelim:permutation-model`, `prelim:quotient-model`), besides the axioms of `thm_deg2`.
`GroupIso.headline` does not depend on these declarations. -/

namespace GroupIso.Verification

-- The targets.
#assert_proved GroupIso.Deg2.thm_deg2_symEnc GroupIso.MTC.thm_deg1_symEnc_prime
  GroupIso.F2Enc.sym_of_perm_Fp

-- The steps of the reduction.
#assert_proved GroupIso.F2Enc.symAlg_specFp GroupIso.F2Enc.symAlg_polyTime
  GroupIso.F2Enc.basis_spec GroupIso.F2Enc.kerB_spec GroupIso.F2Enc.jinst_validOver
  GroupIso.F2Enc.fixE_spec GroupIso.F2Enc.kerGensC_spec GroupIso.F2Enc.sel_span
  GroupIso.F2Enc.phi_iterate_fixed GroupIso.F2Enc.kerSub_normal
  GroupIso.F2Enc.mem_closure_of_spanOf GroupIso.F2Enc.cEval_rel GroupIso.F2Enc.cWord_rel
  GroupIso.F2Enc.lamGens_rep GroupIso.F2Enc.lam_ker GroupIso.F2Enc.jGroup_eq_range
  GroupIso.F2Enc.L_mem_Wp GroupIso.F2Enc.chJ_cocycleOK GroupIso.F2Enc.rhoJ_unique
  GroupIso.F2Enc.liftE_spec GroupIso.F2Enc.memTJ GroupIso.F2Enc.prod_iff
  GroupIso.F2Enc.kerB_polyTime GroupIso.F2Enc.cEval_polyTime GroupIso.F2Enc.cComb_polyTime

end GroupIso.Verification
