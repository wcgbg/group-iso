import GroupIso.Classical.DualityIdem
import GroupIso.Classical.F1ClInj.SquareTypes
import GroupIso.Classical.F1ClInj.SpTypes
import GroupIso.Classical.F1ClInj.OrthProj
import GroupIso.Classical.F1ClInj.OrthTypes
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `ClInj` (injective modules, `family:cogenerators`, and the
injective types of the characteristic-two tensor squares, `family:general-linear-symplectic-unitary-tensor-squares`, `family:orthogonal-projection`).

* `DualityIdem.lean` (`family:cogenerators`): equation `family:dual-right-evaluation` for an
  arbitrary idempotent, injectivity of `D(eA)`, the lifting identities and the iteration
  `x ↦ 3x² - 2x³`, a complete family of orthogonal primitive idempotents, `D(A) ≅ ⊕ D(e_i A)`,
  indecomposability and simple essential socles, and the classification of indecomposable
  injective modules; no cited axioms.
* `F1ClInj/Types.lean`: the comparison argument (`family:cogenerators`) in the representation
  framework of `IsAInjectiveK`; no cited axioms.
* `family_gl_square_types`, `family_su_square_types`, `sqX_injective_types` (`family:gl-square`, `family:su-square`): the indecomposable injective types of `End_{K[x]}(T)` are exactly `T` and `T/A`.
* `family_sp_injectives_types`, `sp_injective_types` (`family:sp-injectives`): the three types
  `I_H`, `I_W`, `I_0` of `End_C(T)` are all the indecomposable injectives, pairwise
  non-isomorphic.
* `family_orthogonal_image_types` (`family:orthogonal-image`): `I_H`, `I_W`, `I_0` are all the
  indecomposable injectives of `𝓑`, pairwise non-isomorphic.
* `family_orthogonal_projection_twisted`, `family_orthogonal_projection_trivial`,
  `family_orthogonal_projection_socle` (`family:orthogonal-projection`): the kernels of the orthogonal
  projections are `V^{[1]}` and trivial lines, and the projections kill the scalar socle.

The cited axioms are those of `family_gl_square`, `family_su_square`, `sp_square_envAlg` and
`family_orthogonal_image`, which these statements use. None of these declarations is used by
`GroupIso.headline`.
-/

namespace GroupIso.Verification

#assert_proved GroupIso.Classical.family_dual_right_evaluation_idem
  GroupIso.Classical.dualIdeal_injective
  GroupIso.Classical.idem_lift_identities GroupIso.Classical.idem_lift_iterate
  GroupIso.Classical.exists_primitive_sum GroupIso.Classical.exists_primitive_decomposition
  GroupIso.Classical.dualRegEquivPi
  GroupIso.Classical.dualIdeal_indecomposable
  GroupIso.Classical.uniform_of_injective_indecomposable
  GroupIso.Classical.socle_of_injective_indecomposable GroupIso.Classical.dualIdeal_socle
  GroupIso.Classical.simple_embeds_dualIdeal
  GroupIso.Classical.injective_indecomposable_classification
  GroupIso.Classical.family_injective_modules

#assert_proved GroupIso.F1ClInj.uniform_rep GroupIso.F1ClInj.exists_simpleInv
  GroupIso.F1ClInj.types_of_simple_maps GroupIso.F1ClInj.SubqData.chain
  GroupIso.F1ClInj.SubqData.transfer GroupIso.F1ClInj.SubqData.base
  GroupIso.F1ClInj.subqData_of_simple GroupIso.F1ClInj.finrank_of_subquotIso
  GroupIso.F1ClInj.finrank_of_subquotIso'

#assert_proved GroupIso.Classical.sqX_injective_types GroupIso.Classical.family_gl_square_types
  GroupIso.Classical.family_su_square_types

#assert_proved GroupIso.F1ClInj.sp_H_socle GroupIso.F1ClInj.sp_W_socle
  GroupIso.F1ClInj.sp_simple_maps GroupIso.Classical.sp_injective_types
  GroupIso.Classical.family_sp_injectives_types

#assert_proved GroupIso.F1ClInj.orth_H_socle GroupIso.F1ClInj.orth_W_socle
  GroupIso.F1ClInj.ellKer_inv_comm GroupIso.F1ClInj.orth_simple_maps
  GroupIso.F1ClInj.orth_I0odd_socle GroupIso.F1ClInj.orth_I0even_socle
  GroupIso.Classical.family_orthogonal_image_types

#assert_proved GroupIso.Classical.family_orthogonal_projection_twisted
  GroupIso.Classical.family_orthogonal_projection_trivial
  GroupIso.Classical.family_orthogonal_projection_socle

end GroupIso.Verification
