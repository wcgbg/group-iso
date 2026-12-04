import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11 and 12 proved all of `SL_n(K)` in characteristic
`p > 3`.

Proved in Lean in wave 13, without any citation: the special unitary groups in characteristic
`p > 3` (`W13Ax.cubic_witness_unitary`: `SU(σ, H)`, `n ≥ 64`, twisted natural and dual positions
with exponents congruent modulo `f = [K : F_p] / 2`). The hypothesis `hrest` of the residual axiom
now excludes `3 < p ∧ (F = ClForm.linear ∨ ∃ σ H, F = ClForm.unitary σ H)` (weaker axiom; its
name, its consumers and their statements are unchanged):

* `Lie.lean`: for a square-zero matrix `N`, the root element `1 + c N` acts on the pure cube or the
  mixed product by the truncated exponential of the derivation `sG d N`; the derivation is
  recovered from the root elements with `t = ±1, ±2` when `12 ≠ 0`, and is equivariant for
  conjugation;
* `UCoordsOdd.lean`: hyperbolic coordinates for a Hermitian form in odd characteristic;
* `USpan.lean`: the derivations of the root elements of `SU(σ, H)` and of their `SU`-conjugates
  span the elementary matrices in hyperbolic coordinates, whose exponentials are transvections
  generating `SL_n(K)`; hence a subspace of the cube invariant under `SU(σ, H)` is invariant under
  `SL_n(K)` (`sl_pres_of_su`, `cubic:highest-weight-setup` and the twisted form of Steinberg's restriction
  theorem used at `cubic:finite-restriction`, proved here for these modules);
* `UTransfer.lean`: the type-`A` witnesses of waves 11 and 12 (pure cube semisimple, contraction
  kernels for the mixed product) for any group with the invariant subspaces of `SL_n(K)`;
* `UCube.lean`: `σ = Frob^f`, `V^{[a+f]} ≅ (V^{[a]})^*` (`cubic:finite-restriction`), a base exponent with
  at most one dual position, the permutation of the positions, and `cubic_witness_unitary`.
-/

namespace GroupIso.Verification

-- `W13Ax/Lie.lean`: the derivation of a square-zero matrix on the cubic product.
#assert_proved GroupIso.W13Ax.kr_mul GroupIso.W13Ax.kr_one GroupIso.W13Ax.kr_zero_left
  GroupIso.W13Ax.kr_zero_mid GroupIso.W13Ax.kr_zero_right GroupIso.W13Ax.kr_add_left
  GroupIso.W13Ax.kr_add_mid GroupIso.W13Ax.kr_add_right GroupIso.W13Ax.kr_smul_left
  GroupIso.W13Ax.kr_smul_mid GroupIso.W13Ax.kr_smul_right GroupIso.W13Ax.act3_eq_kr
  GroupIso.W13Ax.kr_one_add GroupIso.W13Ax.sq_s GroupIso.W13Ax.cube_s GroupIso.W13Ax.pres_one
  GroupIso.W13Ax.pres_add GroupIso.W13Ax.pres_sub GroupIso.W13Ax.pres_smul GroupIso.W13Ax.pres_mul
  GroupIso.W13Ax.pres_of_smul GroupIso.W13Ax.pres_s1_of_pres GroupIso.W13Ax.pres_kr_of_pres_s1
  GroupIso.W13Ax.actG_false_mulVec GroupIso.W13Ax.actG_true_mulVec GroupIso.W13Ax.th_mul
  GroupIso.W13Ax.th_one GroupIso.W13Ax.actG_mul GroupIso.W13Ax.actG_one GroupIso.W13Ax.ta_add
  GroupIso.W13Ax.ta_smul GroupIso.W13Ax.ta_sq GroupIso.W13Ax.th_one_add GroupIso.W13Ax.sG_add
  GroupIso.W13Ax.sG_smul GroupIso.W13Ax.actG_one_add GroupIso.W13Ax.pres_sG_of_pres
  GroupIso.W13Ax.pres_actG_of_pres_sG GroupIso.W13Ax.th_inv_mul GroupIso.W13Ax.ta_conj
  GroupIso.W13Ax.kr_conj

-- `W13Ax/UCoordsOdd.lean`: hyperbolic coordinates in odd characteristic.
#assert_proved GroupIso.W13Ax.exists_uCoords_odd

-- `W13Ax/USpan.lean`: `SU`-invariant subspaces of the cube are `SL`-invariant (`p > 3`).
#assert_proved GroupIso.W13Ax.ct_one_add_smul GroupIso.W13Ax.unitary_one_add
  GroupIso.W13Ax.su_right_inv GroupIso.W13Ax.uc_qa_unitary_aux GroupIso.W13Ax.uc_qa_sq
  GroupIso.W13Ax.uc_qa_det GroupIso.W13Ax.uc_nm_unitary' GroupIso.W13Ax.uc_nm_det
  GroupIso.W13Ax.uc_nm_inv GroupIso.W13Ax.sms_same GroupIso.W13Ax.sms_ne
  GroupIso.W13Ax.conj_right_zero GroupIso.W13Ax.conj_left_zero GroupIso.W13Ax.lieP_add
  GroupIso.W13Ax.lieP_smul GroupIso.W13Ax.lieP_sub GroupIso.W13Ax.lieP_of_smul
  GroupIso.W13Ax.lieP_conj GroupIso.W13Ax.lieP_qa GroupIso.W13Ax.lieP_z
  GroupIso.W13Ax.sl_pres_of_su

-- `W13Ax/UTransfer.lean`: witnesses from coordinates without surjectivity onto `SL_n(K)`.
#assert_proved GroupIso.W13Ax.simple_comap' GroupIso.W13Ax.witness_coords'
  GroupIso.W13Ax.witness_pure GroupIso.W13Ax.witness_of_coords

-- `W13Ax/UCube.lean`: normalization of the unitary slots and the witnesses.
#assert_proved GroupIso.W13Ax.unitary_frob GroupIso.W13Ax.modEq_two_cases
  GroupIso.W13Ax.not_modEq_add_half GroupIso.W13Ax.twM_mul GroupIso.W13Ax.twM_ct
  GroupIso.W13Ax.twM_det GroupIso.W13Ax.twistHom_coe GroupIso.W13Ax.valid_twM
  GroupIso.W13Ax.unitary_twM GroupIso.W13Ax.exists_twist_eq GroupIso.W13Ax.thT_conj
  GroupIso.W13Ax.th_th GroupIso.W13Ax.map_sigma_eq GroupIso.W13Ax.slot_conj
  GroupIso.W13Ax.atMostOne_or_not GroupIso.W13Ax.exists_perm_form GroupIso.W13Ax.sRep_unitary
  GroupIso.W13Ax.witness_of_slots GroupIso.W13Ax.cubic_witness_unitary

-- The unitary case uses no cited axiom.
#assert_axioms GroupIso.W13Ax.cubic_witness_unitary [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
