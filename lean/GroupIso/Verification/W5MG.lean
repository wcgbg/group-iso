import GroupIso.MatrixGroup.LC.Form
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key `MG`: `LC.classical_form`, the classical type and form of a block
in natural coordinates (`thm:large-component`, item 4; `matrix:local-structural-input-its-construction`).

`classical_form` is proved, with no cited axiom (`MatrixGroup/W5MG/Form*.lean`). The algorithm
`W5MG.formAlg` solves linear systems over the defining field for invariant upper triangular
quadratic forms, bilinear forms and (for even degree) sesquilinear forms of the listed natural
matrices (`FormAlg.lean`, polynomial time in `FormPolyTime.lean`, decoding in `FormSpec.lean`).
Correctness (`W5MG.formCore_spec`, `FormMain.lean`) rests on the scalar centraliser
`LCLink.classical_centralizer_scalar` (uniqueness of invariant forms, `W5MG.form_unique`) and on:
`SL` preserves no bilinear or sesquilinear form (`sl_form_zero`), `SU` no bilinear form
(`su_bilin_zero`), `Sp` no quadratic form with nondegenerate polar form (`sp_quad_false`), and the
invariant quadratic forms of `Ω(Q)` are multiples of `Q` (`omega_quad_eq`). -/

namespace GroupIso.Verification

-- The invariant forms of the classical groups.
#assert_proved GroupIso.W5MG.form_unique GroupIso.W5MG.sl_form_zero GroupIso.W5MG.polar_inv
  GroupIso.W5MG.zero_of_semi_eig GroupIso.W5MG.semi_eig_of GroupIso.W5MG.su_bilin_zero
  GroupIso.W5MG.sp_quad_false GroupIso.W5MG.omega_quad_eq

-- The algorithm: polynomial time, decoding and correctness.
#assert_proved GroupIso.W5MG.formAlg_polyTime GroupIso.W5MG.qSys_zero_iff
  GroupIso.W5MG.bSys_zero_iff GroupIso.W5MG.hSys_zero_iff GroupIso.W5MG.kernel_head
  GroupIso.W5MG.kernel_nil GroupIso.W5MG.factorData_congr GroupIso.W5MG.case_sl
  GroupIso.W5MG.case_sp GroupIso.W5MG.case_su GroupIso.W5MG.case_omega
  GroupIso.W5MG.formCore_spec

-- `thm:large-component`, item 4: the classical type and form.
#assert_proved GroupIso.MatrixGroup.LC.classical_form

end GroupIso.Verification
