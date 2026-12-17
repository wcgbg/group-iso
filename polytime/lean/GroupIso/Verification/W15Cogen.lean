import GroupIso.Classical.Alg.Cogen.W14.FacStep
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 15, key `Cogen`: ingredients of the characteristic-two target model for the
components of one classical factor (`W14Cogen.factorEnvCover_alg`, `family:combined-characteristic-two-action`, `family:representation-reduction`), in `Classical/Alg/Cogen/W15/`. The construction of `factorEnvCover_alg` uses the coordinate results audited below.

* `ResScal`, `FieldSplit`: the restriction-of-scalars decomposition
  `V ⊗_{F_p} W ≅ ⊕_{j < f} V ⊗_L W^{[j]}` (Dedekind's independence of the Frobenius powers, the
  Moore matrix), in the coordinates of the field data of a factor (`family:binary-images`).
* `SLSquare`: the square models of `SL_n(K)` and their vanishing first cohomology, from
  `family:gl-square`, [BensonDoty09, Cor 4.4] and the intermediate-group assertion of
  `family:finite-gl` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`).
* `SqDual`: the dual of `End_{K[x]}(T)` embeds in `T^{n²} ⊕ (T/A)^n` by explicit equivariant maps
  (`family:cogenerators`, `family:general-linear-symplectic-unitary-tensor-squares`).

No new cited axiom; `GroupIso.headline` is unchanged.
-/

namespace GroupIso.Verification

open GroupIso.W15Cogen in
-- `Cogen/W15/ResScal`: the twisted-product coordinates of `V ⊗_{F_p} W`.
#assert_proved cL_pow_pow pow_pow_sum frob_inj frob_linIndep coordBij_dim moore_left moore_right
  twistSplit_injective twistSplit_bijective twistSplit_equivariant

open GroupIso.W15Cogen in
-- `Cogen/W15/FieldSplit`: the twisted products of one factor in the field-data coordinates.
#assert_proved presCoord_eq_coordMat coordBij_of_bijective coordMat_intertwine fieldData_twistSplit

open GroupIso.W15Cogen in
-- `Cogen/W15/SLSquare`: the special linear square models.
#assert_proved slG_eq_top_of_binary sl_square_envAlg sl_square_models sl_pair_h1 sl_square_h1
  family_sl_square

open GroupIso.W15Cogen in
-- `Cogen/W15/SqDual`: the dual of `End_{K[x]}(T)` in copies of `T` and `T/A`.
#assert_proved dgT_transpose sym_eq_up eq_sum_single sum_pairs commutant_decomp mem_sqC mul_mem_sqC
  functional_eq_sum piT_apply_functional aOp_mul piT_equivariant symFunctional_eq
  piS_apply_functional sOp_mul mem_altSub_of_sym piS_equivariant sqDual_jointKer

end GroupIso.Verification
