import GroupIso.Classical.Comparison
import GroupIso.Classical.TensorMaps
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 (second wave), key `DerTr`: the elementary steps of
`family:derived-transfer` (`family:finite-field-tools`), `augIdeal_le_ann_sup` of
`family:augmentation-descent` and the tensor-duality step
`glTensor_H0Zero_of_hom_zero` (`family:finite-gl`, `tensor:gl-cohomology`). The helpers are in
`Classical/P6bDerTr/`; every target is proved without `sorry` and without cited axioms, and so are
`family_derived_transfer` and `family_augmentation_descent`. -/

namespace GroupIso.Verification

-- `P6bDerTr/WeightInterp`: linear descent through the trace form, Dedekind's lemma.
#assert_proved GroupIso.Classical.P6bDerTr.trK GroupIso.Classical.P6bDerTr.mem_closure_of_mem_span
  GroupIso.Classical.P6bDerTr.mem_closure_of_trace GroupIso.Classical.P6bDerTr.trK_mul
  GroupIso.Classical.P6bDerTr.trace_sum_eq_zero_of_restrict GroupIso.Classical.P6bDerTr.weight_interp

-- `P6bDerTr/Reflections`: reflections of a quadratic form, generation of `O(Q)` over an
-- orthogonal basis, conjugacy of reflections in one square class.
#assert_proved GroupIso.Classical.P6bDerTr.IsRefl GroupIso.Classical.P6bDerTr.gl_ext_mulVec
  GroupIso.Classical.P6bDerTr.mulVec_inv_mulVec GroupIso.Classical.P6bDerTr.map_sub'
  GroupIso.Classical.P6bDerTr.polar_self' GroupIso.Classical.P6bDerTr.map_add_add_map_sub
  GroupIso.Classical.P6bDerTr.polar_mulVec_of_mem_oG GroupIso.Classical.P6bDerTr.reflFun_reflFun
  GroupIso.Classical.P6bDerTr.exists_isRefl GroupIso.Classical.P6bDerTr.IsRefl.eq
  GroupIso.Classical.P6bDerTr.IsRefl.mul_self GroupIso.Classical.P6bDerTr.IsRefl.inv_eq
  GroupIso.Classical.P6bDerTr.IsRefl.mem_oG GroupIso.Classical.P6bDerTr.IsRefl.smul
  GroupIso.Classical.P6bDerTr.IsRefl.conj GroupIso.Classical.P6bDerTr.IsRefl.apply_of_eq
  GroupIso.Classical.P6bDerTr.reflSet GroupIso.Classical.P6bDerTr.mulVec_eq_sum_col
  GroupIso.Classical.P6bDerTr.map_col_ne_zero GroupIso.Classical.P6bDerTr.eq_one_of_fix_cols
  GroupIso.Classical.P6bDerTr.oG_le_closure_refl GroupIso.Classical.P6bDerTr.exists_mul_self_mul_eq
  GroupIso.Classical.P6bDerTr.exists_conj_refl

-- `P6bDerTr/OrthFrame`: an orthogonal basis with both square classes occurring often.
#assert_proved GroupIso.Classical.P6bDerTr.OrthFam GroupIso.Classical.P6bDerTr.sqCount
  GroupIso.Classical.P6bDerTr.sqCount_add_nsq GroupIso.Classical.P6bDerTr.map_lin2
  GroupIso.Classical.P6bDerTr.isSquare_mul_nonsq GroupIso.Classical.P6bDerTr.exists_sq_add_sq
  GroupIso.Classical.P6bDerTr.flip_pair GroupIso.Classical.P6bDerTr.sqCount_flip
  GroupIso.Classical.P6bDerTr.exists_good GroupIso.Classical.P6bDerTr.orth_frame

-- `P6bDerTr/UnitFrame`: an orthonormal basis for a Hermitian form over a finite field.
#assert_proved GroupIso.Classical.P6bDerTr.invol_eq_pow GroupIso.Classical.P6bDerTr.norm_surj'
  GroupIso.Classical.P6bDerTr.exists_norm_eq GroupIso.Classical.P6bDerTr.hf
  GroupIso.Classical.P6bDerTr.hfL GroupIso.Classical.P6bDerTr.hfL_apply
  GroupIso.Classical.P6bDerTr.hf_add_left GroupIso.Classical.P6bDerTr.hf_smul_left
  GroupIso.Classical.P6bDerTr.hf_symm GroupIso.Classical.P6bDerTr.eq_zero_of_hf
  GroupIso.Classical.P6bDerTr.exists_trace_ne GroupIso.Classical.P6bDerTr.exists_anisotropic
  GroupIso.Classical.P6bDerTr.exists_next GroupIso.Classical.P6bDerTr.exists_orthonormal
  GroupIso.Classical.P6bDerTr.unit_frame

-- `P6bDerTr/TensorDual`: Kronecker coordinates as words, and tensor duality for invariants.
#assert_proved GroupIso.Classical.P6bDerTr.wordEquiv GroupIso.Classical.P6bDerTr.wordEquiv_cons_symm
  GroupIso.Classical.P6bDerTr.kron_apply_finProd GroupIso.Classical.P6bDerTr.compMat_word
  GroupIso.Classical.P6bDerTr.exists_split GroupIso.Classical.P6bDerTr.glTwistF_eq_map
  GroupIso.Classical.P6bDerTr.glTwistF_inv_mul GroupIso.Classical.P6bDerTr.factorMat_glToF
  GroupIso.Classical.P6bDerTr.glTensorRep_single_apply
  GroupIso.Classical.P6bDerTr.h0Zero_of_hom_zero

-- `P6bDerTr/Subquot`: isomorphisms of simple subquotients, `End(V) ≅ V^d`, linear descent, and
-- separation by annihilators over one field.
#assert_proved GroupIso.Classical.P6bDerTr.subquotIso_trans
  GroupIso.Classical.P6bDerTr.subquotIso_symm GroupIso.Classical.P6bDerTr.isSimpleSubquot_of_iso
  GroupIso.Classical.P6bDerTr.trivial_of_iso GroupIso.Classical.P6bDerTr.exists_simple_of_family
  GroupIso.Classical.P6bDerTr.exists_finsupp_of_algebraMap GroupIso.Classical.P6bDerTr.lmulRep
  GroupIso.Classical.P6bDerTr.lmulRep_apply GroupIso.Classical.P6bDerTr.exists_simple_of_lmul
  GroupIso.Classical.P6bDerTr.exists_iso_lmul GroupIso.Classical.P6bDerTr.le_ker_sup_ker

-- Helpers in the target files.
#assert_proved GroupIso.Classical.augmentation_apply GroupIso.Classical.augIdeal_le_span
  GroupIso.Classical.asAlgebraHom_matRep_apply GroupIso.Classical.mem_annIdeal_iff
  GroupIso.Classical.torusHom_mulSingle_isRefl GroupIso.Classical.mulSingle_mem_signTorus
  GroupIso.Classical.torusHom_pair_mem_omega GroupIso.Classical.signTorus_mem_omega_aux

-- The targets.
#assert_proved GroupIso.Classical.weight_interpolation GroupIso.Classical.unitary_frame
  GroupIso.Classical.orthogonal_frame GroupIso.Classical.signTorus_mem_omega
  GroupIso.Classical.oG_le_omega_sup_signTorus GroupIso.Classical.augIdeal_le_ann_sup
  GroupIso.Classical.glTensor_H0Zero_of_hom_zero
#assert_axioms GroupIso.Classical.augIdeal_le_ann_sup [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.Classical.glTensor_H0Zero_of_hom_zero [propext, Classical.choice, Quot.sound]

-- Hence `family:derived-transfer` and `family:augmentation-descent`
-- (`family:augmentation-descent`) are proved (`Comparison.lean`).
#assert_proved GroupIso.Classical.family_derived_transfer
  GroupIso.Classical.family_augmentation_descent

end GroupIso.Verification
