import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 10, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`). The wave-9 derived-form axiom
`Cited.steinberg_cubic_witness_two_one` (stated over `F_p`, with the formalizer's descent through
`End(B)` in its trusted derivation) is removed. Its statement, unchanged, is the theorem
`GroupIso.W10Ax.cubic_witness_two_one` (`ThreeTensor/Alg3/W10Ax/*.lean`), proved from
`W10Ax.square_witness` (over the defining field, a type of a product of two twisted natural or
dual modules outside degree one is absolutely irreducible and lies in an actual square submodule
with no other such type). That statement is the new cited axiom
`Cited.steinberg_square_witness_eqTwist` (`Cited/Structural/SteinbergSquare.lean`: the square
constituents of [GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41, 43]) when the two
exponents are congruent modulo the twist period, and is proved from the existing axiom
`Cited.steinberg_twistProduct_absIrred` otherwise (`W10Ax/Square.lean`). Proved in Lean:
the semisimplicity of `K ⊗_{F_p} B` (`cubic:field-descent`), the simplicity of the layers
`(N₀/P₀) ⊗ C` (`cubic:detection`), the low layers (`cubic:different-twists`), the isotypic
restriction of scalars and the descent (`cubic:field-descent`), over the defining field of the
repeated factor instead of an algebraic closure.

`cubic_witness_two_one` depends on `steinberg_square_witness_eqTwist` and
`steinberg_twistProduct_absIrred` only (besides the core axioms; checked below with
`#assert_axioms`).

The other target of wave 10, `Cited.steinberg_cubic_witness` (one classical factor, three
positions), is no longer an axiom in general. Its statement, unchanged, is the theorem
`GroupIso.W10Ax.cubic_witness` (`ThreeTensor/Alg3/W10Ax/Cube.lean`). When the three twist
exponents are congruent modulo the twist period, it is the derived-form axiom
`Cited.steinberg_cubic_witness_eqTwist` (the same statement restricted to one twist class: the
manuscript's own highest-weight construction of `cubic:detection`, which cannot be stated
without algebraic groups and weights). Since wave 11 that case is the theorem
`W11Ax.cubic_witness_eqTwist`, proved for `SL_n(K)` in characteristic `p > 3` and
otherwise the axiom `Cited.steinberg_cubic_witness_eqTwist_rest` (see `Verification/W11Ax.lean`);
the `#assert_axioms` line for `cubic_witness` below names the new axiom. With two or three twist classes (`cubic:different-twists`) it
is proved: the cube is rearranged as a square times a position with a new exponent, the square
submodule comes from `W10Ax.square_witness`, and its layers are simple by the new
cited axiom `Cited.steinberg_squareLayer_simple` (Steinberg's tensor-product theorem,
[SteinbergLectures, Thms 41, 43], derived form of `cubic:different-twists`, `cubic:finite-restriction`).
`W10Ax/TensorBase.lean` holds the generic layer lemmas, split off `W10Ax/Tensor.lean` so that
`W8Cubic/KDetect.lean` can import `W10Ax/Cube.lean`; the generic lemmas
`W8Cubic.isSimpleSubquot_iff`, `inv_comp_iff`, `sq_comp_iff`, `sqIso_comp` moved unchanged from
`W8Cubic/KDetect.lean` to `W10Ax/Cube.lean`.
-/

namespace GroupIso.Verification

-- `Cited/Structural/SteinbergSquare.lean`: the definitions of the new axiom.
#assert_proved GroupIso.Cited.lineRep GroupIso.Cited.OccursDeg1

open GroupIso.W10Ax in
-- `W10Ax/Tensor.lean`: layers, simple layers, transfer and isotypic constituents.
#assert_proved sqIso_refl sq_map_inj sq_comap_inj layer tsub tmul_mem_tsub tsub_induction
  tsub_mono tsub_bot tsub_top tfam tfam_tmul inv_tsub tensorCoord_rTensor mem_tsub_of_rTensor
  tsub_lt tsub_sq inv_map_sup tsub_transfer sq_isotypic_of sq_isotypic_uniq

open GroupIso.W10Ax in
-- `W10Ax/BaseChange.lean`: the scalar extension of a simple module is semisimple.
#assert_proved bfam bfam_tmul bfam_proj bfam_sum_simple cfam cfam_apply cfam_simple

open GroupIso.W10Ax in
-- `W10Ax/Core.lean`: the descent, abstract form.
#assert_proved piFam piFam_single iotaSC iotaSC_injective iotaSC_equivariant witness_core

open GroupIso.W10Ax in
-- `W10Ax/Low.lean`: the low layers.
#assert_proved cbEquiv cbEquiv_tmul cbEquiv_equivariant low_to_tensor trivial_tensor

open GroupIso.W10Ax in
-- `W10Ax/Witness.lean`, `W10Ax/Final.lean`: the witness over the defining field and for the
-- central product (the former axiom `Cited.steinberg_cubic_witness_two_one`).
#assert_proved witness_K fvE fvE_apply twist_tensor_sq natRepW natRepW_isNat witness_concrete
  cubic_witness_two_one

#assert_axioms GroupIso.W10Ax.cubic_witness_two_one
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_square_witness_eqTwist,
    GroupIso.Cited.steinberg_twistProduct_absIrred]

open GroupIso.W10Ax in
-- `W10Ax/Square.lean`: the distinct-twist squares, from `Cited.steinberg_twistProduct_absIrred`.
#assert_proved vvTensorMatEquiv_map₂ envAlg_eq_top_of_equiv inv_eq_bot_or_top
  square_witness_distinct square_witness

#assert_axioms GroupIso.W10Ax.square_witness_distinct
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_twistProduct_absIrred]

open GroupIso.W10Ax in
-- `W10Ax/TensorBase.lean`: copies of the coordinate lemmas of `W9Cubic/Square.lean`.
#assert_proved coord_mem mem_of_coord

open GroupIso.W10Ax in
-- `W10Ax/Cube.lean`: the witness for one classical factor (the former axiom
-- `Cited.steinberg_cubic_witness`).
#assert_proved inv_map_supK tsub_transferK sq_eq_of_simple witness_layer assoc_symm_map comm_map
  swap23_map evOne evOne_surjective witness_arr cubic_witness

#assert_axioms GroupIso.W10Ax.cubic_witness
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_square_witness_eqTwist,
    GroupIso.Cited.steinberg_twistProduct_absIrred, GroupIso.Cited.steinberg_squareLayer_simple,
    GroupIso.Cited.steinberg_su_mixed_restrict]

-- The consumers stay proved.
#assert_proved GroupIso.W9Cubic.two_one_detect GroupIso.W8Cubic.fp_detect_two_one
  GroupIso.W8Cubic.comp_detect_K GroupIso.W4Cubic.target_simple_detect
  GroupIso.W4Cubic.cubic_targets_detect

end GroupIso.Verification
