import GroupIso.Classical.Pairing.CubicB
import GroupIso.Verification.Audit

/-! Axiom audit for wave 4, key `PrB`: the characteristic-two cubic calculations of Appendix C.5
for `SU` and `Ω` (`family:cohomology-cubic-pairing-quotients`). `omega_natural_h1` and `su_natural_h1` are proved;
`su_cubic_h1_quot` is proved modulo the trivial-central-character case
`su_cubic_h1_quot_trivChar`. Helpers in `Classical/W4PrB/` (namespace `GroupIso.W4PrB`). -/

namespace GroupIso.Verification

-- `OmegaNat`: odd-index parabolic without the stable range, twisted and dual natural modules.
#assert_proved GroupIso.W4PrB.omegaStab_index_odd' GroupIso.W4PrB.omegaStab_index_ne_zero
  GroupIso.W4PrB.glH1Two GroupIso.W4PrB.omega_twist_h1 GroupIso.W4PrB.omega_dual_h1

-- `SUNat`: central scalars of `U(σ, H)` and the unitary transfer on natural modules.
#assert_proved GroupIso.W4PrB.inv_diag_of_diag GroupIso.W4PrB.vec_coord
  GroupIso.W4PrB.vec_weights GroupIso.W4PrB.scal GroupIso.W4PrB.scal_ne_one
  GroupIso.W4PrB.twistDual_scalar GroupIso.W4PrB.u_vec_h1 GroupIso.W4PrB.su_vec_h1

-- `SUCubic`: cubic modules with a nontrivial central character.
#assert_proved GroupIso.W4PrB.diagSub GroupIso.W4PrB.mem_diagSub GroupIso.W4PrB.diagSub_card_odd
  GroupIso.W4PrB.quot_weights_of GroupIso.W4PrB.quot_weights_comp GroupIso.W4PrB.ev3
  GroupIso.W4PrB.ev3_tmul GroupIso.W4PrB.mulVec_diag_apply GroupIso.W4PrB.ev3_diag
  GroupIso.W4PrB.ev3_sep GroupIso.W4PrB.matRep_eq_toLin' GroupIso.W4PrB.ρU
  GroupIso.W4PrB.cube_weights GroupIso.W4PrB.invariants_stable
  GroupIso.W4PrB.pairingSub_stable_of_normal GroupIso.W4PrB.suG_normal GroupIso.W4PrB.cube_scalar
  GroupIso.W4PrB.su_cubic_h1_quot_of_scalar

-- The targets.
#assert_proved GroupIso.Classical.omega_natural_h1 GroupIso.Classical.su_natural_h1
#assert_proved_modulo GroupIso.Classical.su_cubic_h1_quot
  [GroupIso.Classical.su_cubic_h1_quot_trivChar]

end GroupIso.Verification
