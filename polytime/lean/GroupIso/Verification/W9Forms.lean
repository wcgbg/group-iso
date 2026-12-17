import GroupIso.Deg2.W5Cl.Glue
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 9, key `Forms`:

* `W8ClTwo.two_forms` (the form equations of one fixed-shift branch of Steps C3–C4 of the
  classical solver in characteristic `2`, with the additive data of the `I_0` coordinates;
  `family:projected-equation-construction`) is proved (`Deg2/W8ClTwo/Forms.lean`, from `Deg2/W9Forms/`): the list
  algorithm `W9Forms.formsCore` builds one instance of `cor:form-tuples-char2` on
  `W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p` whose matrix tuples are the `D`-invariant forms and the exactly
  matched data of the summands and whose quadratic tuples are the `D`-invariant quadratic forms
  and the quadratic data of the `T/A` and `I_0` summands; it then lists the values
  `δ(s) = ℓ(sY - Y)` on the generators and the target `ℓ(Y' - aY)`. It uses
  `MTC.cor_form_tuples_char2`, whose cited axioms (`Cited.ron90_quotient`,
  `Cited.ron90_unitGenerators`, `Cited.sims71_succinctGens`, `Cited.sims71_transporter`) are
  already among the axioms of `GroupIso.headline`; no new cited axiom.
* Hence `W8ClTwo.two_branch` is proved, and the characteristic-two ambient step rests only on the
  scalar shifts `W8ClTwo.two_shifts`.
* The answer format `W8ClTwo.FormsOut`, `encFormsOut`, `FormsSpec` moved unchanged to
  `Deg2/W8ClTwo/FormsDefs.lean`.
-/

namespace GroupIso.Verification

-- The target and the step it completes.
#assert_proved GroupIso.W8ClTwo.two_forms GroupIso.W8ClTwo.two_branch

-- The algorithm, its polynomial time and its correctness.
#assert_proved GroupIso.W9Forms.formsCore GroupIso.W9Forms.formsCore_polyTime
  GroupIso.W9Forms.formsCore_spec GroupIso.W9Forms.formInst_validFq GroupIso.W9Forms.sol_iff
  GroupIso.W9Forms.loc_iff GroupIso.W9Forms.model_facts

-- The mathematics of the quadratic data and of `ℓ`.
#assert_proved GroupIso.W9Forms.polyComp_qPoly GroupIso.W9Forms.qPoly_add_transpose
  GroupIso.W9Forms.alt_of_qf_eq_zero GroupIso.W9Forms.specOver_of_ringEquiv_q
  GroupIso.W9Forms.sqB_intertwine GroupIso.W9Forms.mem_altSub_of_qf_sqB
  GroupIso.W9Forms.exists_linA GroupIso.W9Forms.linA_form GroupIso.W9Forms.ellMat_conj
  GroupIso.W9Forms.quad_imp GroupIso.W9Forms.quad_iff GroupIso.W9Forms.ellL_decode
  GroupIso.W9Forms.sysQ_ker GroupIso.W9Forms.homKerT_mem GroupIso.W9Forms.presQ_of_invQuad
  GroupIso.W9Forms.invQuad_pres GroupIso.W9Forms.solSet_mul' GroupIso.W9Forms.solSet_autSet'

-- The characteristic-two ambient step now rests only on the scalar shifts.
#assert_proved_modulo GroupIso.W8ClTwo.two_model_ambient_of_steps [GroupIso.W8ClTwo.two_shifts]
#assert_proved_modulo GroupIso.W7ClTwo.two_model_ambient [GroupIso.W8ClTwo.two_shifts]
#assert_proved_modulo GroupIso.W5Cl.cl_ambient_two [GroupIso.W8ClTwo.two_shifts]

end GroupIso.Verification
