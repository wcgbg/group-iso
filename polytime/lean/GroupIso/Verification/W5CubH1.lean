import GroupIso.Classical.Pairing.CubicB
import GroupIso.Verification.Audit

/-! Axiom audit for wave 5, key `CubH1`: the characteristic-two cubic quotients of Appendix C.5
for `Ω` and `SU` (`family:cohomology-cubic-pairing-quotients`). `omega_cubic_h1_quot` and `su_cubic_h1_quot_trivChar`
are proved by odd-index restriction from the calculations on the parabolic,
`omega_cubic_h1_stab` and `su_cubic_h1_stab_trivChar`, proved using `W6CubH1`. Helpers in
`Classical/W5CubH1/` (namespace `GroupIso.W5CubH1`). -/

namespace GroupIso.Verification

-- `Restrict`: `group:restriction-average` in degree one for quotient modules.
#assert_proved GroupIso.W5CubH1.h1QuotZero_top_iff GroupIso.W5CubH1.h1QuotZero_of_subgroup_index

-- `SUStab`: the unitary parabolic has odd index (no cited axiom).
#assert_proved GroupIso.W5CubH1.herm GroupIso.W5CubH1.herm_add_left
  GroupIso.W5CubH1.herm_smul_left GroupIso.W5CubH1.herm_add_right
  GroupIso.W5CubH1.herm_smul_right GroupIso.W5CubH1.herm_zero_left
  GroupIso.W5CubH1.herm_zero_right GroupIso.W5CubH1.herm_neg_left GroupIso.W5CubH1.herm_sub_left
  GroupIso.W5CubH1.herm_symm GroupIso.W5CubH1.herm_mulVec_of_mem GroupIso.W5CubH1.mem_uG_of_herm
  GroupIso.W5CubH1.IsTotIso GroupIso.W5CubH1.IsMaxTotIso GroupIso.W5CubH1.suStab
  GroupIso.W5CubH1.exists_maxTotIso GroupIso.W5CubH1.tvec GroupIso.W5CubH1.tvec_mulVec
  GroupIso.W5CubH1.tvec_mul_self GroupIso.W5CubH1.tvecGL GroupIso.W5CubH1.tvecGL_mem
  GroupIso.W5CubH1.le_or_le_of_subset_union GroupIso.W5CubH1.eq_of_tvec_stable
  GroupIso.W5CubH1.radSub GroupIso.W5CubH1.radSub_le_suStab GroupIso.W5CubH1.radSub_mul_self
  GroupIso.W5CubH1.radSub_isPGroup GroupIso.W5CubH1.tvecGL_mem_radSub
  GroupIso.W5CubH1.suStab_index_odd GroupIso.W5CubH1.suStab_index_ne_zero

-- The targets, reduced to the calculations on the parabolic.
#assert_proved_modulo GroupIso.Classical.omega_cubic_h1_quot
  [GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.Classical.su_cubic_h1_quot_trivChar
  [GroupIso.Classical.su_cubic_h1_stab_trivChar]
#assert_proved_modulo GroupIso.Classical.su_cubic_h1_quot
  [GroupIso.Classical.su_cubic_h1_stab_trivChar]
#assert_proved_modulo GroupIso.Classical.tensor_omega_cubic_cohomology
  [GroupIso.Classical.omega_cubic_h1_stab]
#assert_proved_modulo GroupIso.Classical.tensor_su_cubic_cohomology
  [GroupIso.Classical.su_cubic_h1_stab_trivChar]

end GroupIso.Verification
