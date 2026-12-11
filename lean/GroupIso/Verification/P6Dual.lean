import GroupIso.Classical.Comparison
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2, key `Dual`: the two group (co)homology steps of the proof of
`family:determinant-transfer` (`family:general-linear-cohomology-intertwining-maps`), both proved without cited axioms.

* `conjHom_eq_id_of_mem` (`family:determinant-transfer`): inner automorphisms act trivially on homology,
  from `P6Dual.groupHomology_map_inner` (`Classical/GroupCohom/Inner.lean`: conjugation on the bar
  resolution is homotopic to the identity by the comparison theorem for projective resolutions).
* `conjCoh_dual_eq_id` (`family:determinant-transfer`): the duality between `H_i(N, V)` and `H^i(N, V^*)`
  over a field, from `P6Dual.cohomology_map_dual_eq_id` (`Classical/GroupCohom/Dual.lean`).

Consequently `conjHom_eq_id_of_stab` and the three homology statements of `StabConj.lean` are
proved (from the cited [PutmanTwisted, Thm 12.1]), and `family_determinant_transfer` is proved
modulo the elementary `glTensorRep_flip_dual` and `family_normal_restriction`.
-/

namespace GroupIso.Verification

-- The targets, and what they complete.
#assert_proved GroupIso.Classical.conjHom_eq_id_of_mem GroupIso.Classical.conjCoh_dual_eq_id
  GroupIso.Classical.conjHom_eq_id_of_stab GroupIso.Classical.conjHom_glTensor_eq_id
  GroupIso.Classical.conjHom_symSq_eq_id GroupIso.Classical.conjHom_symSqDual_eq_id

-- `GroupCohom/Inner`: inner automorphisms on the bar resolution and on homology.
#assert_proved GroupIso.Classical.P6Dual.barConjF GroupIso.Classical.P6Dual.barConjF_single
  GroupIso.Classical.P6Dual.barD_single GroupIso.Classical.P6Dual.barConjF_comm
  GroupIso.Classical.P6Dual.barConj GroupIso.Classical.P6Dual.barConjF_zero_comp
  GroupIso.Classical.P6Dual.barπ GroupIso.Classical.P6Dual.barConj_π
  GroupIso.Classical.P6Dual.barConjHomotopy GroupIso.Classical.P6Dual.mapBarConj_mk
  GroupIso.Classical.P6Dual.chainsIso_hom_single GroupIso.Classical.P6Dual.chainsMap_comp_iso
  GroupIso.Classical.P6Dual.groupHomology_map_inner

-- `GroupCohom/Dual`: homology of complexes of modules elementwise, and the duality.
#assert_proved GroupIso.Classical.P6Dual.homologyMap_eq_id_of_boundary
  GroupIso.Classical.P6Dual.exists_boundary_of_homologyMap_eq_id
  GroupIso.Classical.P6Dual.homologyMap_eq_id_of_boundary'
  GroupIso.Classical.P6Dual.exists_boundary_of_homologyMap_eq_id'
  GroupIso.Classical.P6Dual.exists_comp_eq_of_ker_le GroupIso.Classical.P6Dual.pair
  GroupIso.Classical.P6Dual.pair_single GroupIso.Classical.P6Dual.pair_d
  GroupIso.Classical.P6Dual.pair_map GroupIso.Classical.P6Dual.cohomology_map_dual_eq_id

-- `family:determinant-transfer` rests only on the two remaining elementary steps.
#assert_proved_modulo GroupIso.Classical.family_determinant_transfer
  [GroupIso.Classical.glTensorRep_flip_dual, GroupIso.Classical.family_normal_restriction]

end GroupIso.Verification
