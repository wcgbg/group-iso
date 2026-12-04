import GroupIso.Classical.Comparison
import GroupIso.Verification.Audit

/-! Axiom audit for step P6 of Phase 2, key `NormRes`: `family:normal-restriction` (`family:general-linear-cohomology-intertwining-maps`) in every degree, `GroupIso.Classical.family_normal_restriction`. It is proved from the
homogeneous cochains and the prism homotopy of `family:normal-restriction`
(`Classical/NormRes/Homog.lean`), their dictionary with Mathlib's inhomogeneous cochains
(`Classical/NormRes/Dict.lean`) and the averaging over `K/L` of `family:normal-restriction`
(`Classical/NormRes/Main.lean`). No cited axiom is used. The last step of
`family:determinant-transfer`, `detTransfer_of_conjCoh`, is proved with it. -/

namespace GroupIso.Verification

-- `Homog`: the homogeneous differential and the prism homotopy (`family:normal-restriction`).
#assert_proved GroupIso.Classical.P6NormRes.hd GroupIso.Classical.P6NormRes.hd_apply
  GroupIso.Classical.P6NormRes.hd_zero GroupIso.Classical.P6NormRes.hd_add
  GroupIso.Classical.P6NormRes.hd_sub GroupIso.Classical.P6NormRes.hd_neg
  GroupIso.Classical.P6NormRes.hd_map GroupIso.Classical.P6NormRes.hd_comp
  GroupIso.Classical.P6NormRes.cons_comp_succAbove_succ GroupIso.Classical.P6NormRes.hd_cons
  GroupIso.Classical.P6NormRes.prism GroupIso.Classical.P6NormRes.prism_zero
  GroupIso.Classical.P6NormRes.prism_succ GroupIso.Classical.P6NormRes.prism_sub
  GroupIso.Classical.P6NormRes.prism_homotopy GroupIso.Classical.P6NormRes.prism_equivariant

-- `Dict`: homogeneous and inhomogeneous cochains, classes in Mathlib's `groupCohomology`
-- (`family:normal-restriction`).
#assert_proved GroupIso.Classical.P6NormRes.shortComplex_homologyπ_eq_zero_iff
  GroupIso.Classical.P6NormRes.homologyπ_eq_zero_iff GroupIso.Classical.P6NormRes.IsEquiv
  GroupIso.Classical.P6NormRes.homog GroupIso.Classical.P6NormRes.inhom
  GroupIso.Classical.P6NormRes.homog_zero GroupIso.Classical.P6NormRes.inhom_homog
  GroupIso.Classical.P6NormRes.homog_inhom GroupIso.Classical.P6NormRes.isEquiv_homog
  GroupIso.Classical.P6NormRes.isEquiv_hd GroupIso.Classical.P6NormRes.isEquiv_zero
  GroupIso.Classical.P6NormRes.isEquiv_add GroupIso.Classical.P6NormRes.isEquiv_sub
  GroupIso.Classical.P6NormRes.isEquiv_neg GroupIso.Classical.P6NormRes.isEquiv_smul
  GroupIso.Classical.P6NormRes.inhom_hd GroupIso.Classical.P6NormRes.homog_d
  GroupIso.Classical.P6NormRes.d_inhom_eq_zero GroupIso.Classical.P6NormRes.IsCob
  GroupIso.Classical.P6NormRes.isCob_zero GroupIso.Classical.P6NormRes.isCob_add
  GroupIso.Classical.P6NormRes.isCob_neg GroupIso.Classical.P6NormRes.isCob_sub
  GroupIso.Classical.P6NormRes.isCob_smul GroupIso.Classical.P6NormRes.isCob_sum
  GroupIso.Classical.P6NormRes.cls GroupIso.Classical.P6NormRes.cls_of
  GroupIso.Classical.P6NormRes.cls_surjective GroupIso.Classical.P6NormRes.iCocycles_cls
  GroupIso.Classical.P6NormRes.cls_eq_zero_iff GroupIso.Classical.P6NormRes.cls_sub
  GroupIso.Classical.P6NormRes.cls_eq_iff GroupIso.Classical.P6NormRes.partialProd_map
  GroupIso.Classical.P6NormRes.cls_map

-- `Main`: the retraction `K → L`, averaging over `K/L`, and the three steps
-- (`family:normal-restriction`).
#assert_proved GroupIso.Classical.P6NormRes.retr GroupIso.Classical.P6NormRes.retr_mul
  GroupIso.Classical.P6NormRes.tr GroupIso.Classical.P6NormRes.isEquiv_tr
  GroupIso.Classical.P6NormRes.hd_tr GroupIso.Classical.P6NormRes.tr_of_isEquiv
  GroupIso.Classical.P6NormRes.tr_zero GroupIso.Classical.P6NormRes.hd_smul
  GroupIso.Classical.P6NormRes.prism_zero_fun GroupIso.Classical.P6NormRes.prism_cocycle
  GroupIso.Classical.P6NormRes.resH GroupIso.Classical.P6NormRes.restriction_injective
  GroupIso.Classical.P6NormRes.conj_restriction GroupIso.Classical.P6NormRes.mem_range_of_fixed
  GroupIso.Classical.P6NormRes.normal_restriction

-- The target, and the step of `family:determinant-transfer` that consumes it.
#assert_proved GroupIso.Classical.family_normal_restriction
  GroupIso.Classical.detTransfer_of_conjCoh
#assert_axioms GroupIso.Classical.family_normal_restriction [propext, Classical.choice, Quot.sound]

end GroupIso.Verification
