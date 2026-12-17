import GroupIso.Classical.Alg.Cogen.W16.Typed
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `CogenO`: the maps from the dual of the enveloping algebra for the
components of degree two of an orthogonal factor in characteristic two
(`W19CogenTy.envCoverK_fqOut_omega`, `app:classical-char2`, `family:representation-reduction`), helpers in
`Classical/Alg/Cogen/W21O/`.

* `KLevel`: the coordinates of a defining-field functional in `I_H = T/Kω` and `I_W = T/(A + K X)`
  (`zSO`, `zRO`), their equivariance and joint injectivity on `𝓑₀`, and the small invariant
  subspaces of `T` (`le_span_omega`).
* `Sep`: the separation of the equal-twist squares from the distinct-twist products of `Ω(Q)`
  (`sep_omega`) and the irreducibility of the twisted products (`omTwisted_irred`).
* `Elem`, `Semi`: the field data `OmData`, the idempotent `e` of the untwisted square, `𝓑₀ ⊆ A_ρ`,
  the decomposition of `A_ρ`, the functional `fK`, the twisted maps.
* `Kill`, `Maps`, `Closure`, `Main`: the fixed vectors and type images of the component
  (`om_hom_fix`), the maps and their kernels, and `EnvCovM` for the model component
  (`envCovM_om`).
* `Data`, `Block`: the field data over a classical witness (`exists_omData`), polar duality over
  `F_p` (`natMat_dual_conj`), the reduction to the model component (`envCovM_of_blk`), and the
  statement of `W19CogenTy.envCoverK_fqOut_omega` (`envCoverK_fqOut_omega_of`).

No new cited axiom; the cited axioms used (`ffss99_gl_h1_short`,
`putman23_sl_stabilization_injective`, `steinberg81_derived_perfect_centralExt_split`,
`steinberg_eqTwist_disjoint`, `steinberg_leviSquare_disjoint`, `steinberg_twistProduct_absIrred`,
`taylor92_omega_two`, `taylor92_witt_extension`) are already on the path of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W21CogenO in
-- `Cogen/W21O`: the helpers.
#assert_proved zS_equivariant zR_equivariant lam_B0_eq_zero le_span_omega
  mem_span_omega_of_fixed sep_omega omTwisted_irred exists_eT exists_liftB0 elemOf_decomp
  fK_equivariant eq_zero_of_fK fixed_of_fK exists_twistedMaps twisted_kill t0_kill
  mem_fixM_iff' om_hom_fix mem_closure_of_ker sym_eq_typeW typeW_equivariant h1_type_pair_om
  envCovM_om exists_omData natMat_dual_conj envCovM_of_blk envCoverK_fqOut_omega_of

open GroupIso.W19CogenTy in
-- `Cogen/W19/Types`: the orthogonal case is proved.
#assert_proved envCoverK_fqOut_omega envCover0_fqOut_omega factorEnvCover_omega

-- `Cogen/W19/Types`: the remaining case is the symplectic one.
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_spOmega
  [GroupIso.W19CogenTy.envCover0_symplectic]

end GroupIso.Verification
