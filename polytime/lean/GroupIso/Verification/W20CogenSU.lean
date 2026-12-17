import GroupIso.Classical.Alg.Cogen.W17.Steps
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `CogenSU`: the maps from the dual of the enveloping algebra to the
degree-two part modulo its fixed vectors for one special unitary factor in characteristic two
(`W19CogenTy.envCoverK_fqOut_unitary`, `family:combined-characteristic-two-action`, `family:representation-reduction`), in
`GroupIso/Classical/Alg/Cogen/W20SU/`:

* `W20SU/Lin.lean`: additive sections, projections and factorizations modulo an invariant
  subgroup over `F_p` (`exists_section`, `exists_proj`, `exists_factor`);
* `W20SU/Crit.lean`: the criterion `envCoverK_of_injective`: `W18Cogen.EnvCoverK` for a target
  `N/P` that is injective over the enveloping algebra `A`, contains every simple subquotient of `M`
  without type images, when `D(A)/K` has no type images (through the lifts of the coordinate
  functionals, `W10Cogen.dualA_eq_sum_liftB`);
* `W20SU/HomH1.lean`: splitting of maps equivariant modulo a sum of simple images from
  `H^1(G, Hom(U, U')) = 0` (`exists_equivariant_of_h1`, `h1_NS_sup`, `h1_NS_range`);
* `W20SU/Ext.lean`: for a special unitary factor, `D(A)/K` has no image of the trivial line, a
  natural module or a dual (`noTypeSub_dualA`): the other factors act trivially
  (`typeMap_mem_of_ne`), and `family:binary-acyclic` for `SU_n` through `family:odd-whole-hom`
  (`h1_type_pair`, from `W19CogenTy.factorH1_unitary_two`);
* `W20SU/Semilin.lean`, `W20SU/ResSS.lean`, `W20SU/Descent.lean`: the semilinear decomposition of
  additive maps between spaces over a finite field, the semisimplicity of restricted `K`-simple
  subquotients, and the prime-field descent of composition-disjointness (`fp_disjoint_of_twists`);
* `W20SU/KToFp.lean`, `W20SU/Blocks.lean`, `W20SU/SquareT.lean`: injectivity over the
  prime-field algebra from the defining-field algebra (`isAInjective_of_K`), along central
  idempotents (`isAInjective_of_idem`, `isAInjective_of_block`) and along group homomorphisms with
  the same algebra (`isAInjective_comp`); `T` and `T/A` for `U(σ, H)` (`su_square_isAInjective`);
* `W20SU/Models.lean`: `envCoverK_fqOut_unitary_of_models`, proved modulo the elementary sub-step
  `su_fqOut_injective_models` (`M₂/M₂^D` is injective over `A` and contains every non-type simple
  subquotient of `M`); hence `W19CogenTy.envCoverK_fqOut_unitary` and its consumers rest on that
  sub-step.
  (Wave 21 proves `su_fqOut_injective_models`, hence these consumers; see
  `GroupIso/Verification/W21CogenSU.lean`.)

No new cited axiom: the cited axioms used (`ffss99_gl_h1_short`,
`putman23_sl_stabilization_injective`, `steinberg81_derived_perfect_centralExt_split`, and those
behind `family:binary-acyclic` for `SU_n` and `family:trivial-h2`) are already on the path of
`GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W20CogenSU in
-- `W20SU/Lin.lean`, `W20SU/Crit.lean`: the criterion.
#assert_proved exists_section exists_proj exists_factor closure_typeImgs_inv rel_dualA
  KY_le_lowY lowY_mono lowY_inv lowY_zero liftB_mem_lowY lowY_top mem_lowY_succ
  exists_good_of_simple envCoverK_of_injective

open GroupIso.W20CogenSU in
-- `W20SU/HomH1.lean`, `W20SU/Ext.lean`: no type images in `D(A)/K`.
#assert_proved homRep_apply mem_NS mulVec_inv_mulVec mulVec_mulVec_inv exists_equivariant_of_h1
  h1_NS_sup h1_NS_range compMat_eq_one shapeMat_eq_one repM_eq_self σA_eq_self two_le_d
  typeMap_mem_of_ne dualHomR_eq_dualHom isBasic_type h1_type_pair range_typeMap_simple
  le_closure_typeIn h1_NS_KY noTypeSub_dualA

open GroupIso.W20CogenSU in
-- `W20SU/Semilin.lean`, `W20SU/ResSS.lean`, `W20SU/Descent.lean`: prime-field descent.
#assert_proved exists_semilinData fr_natCast natCast_smul_map semi_apply semi_smul sum_semi
  semi_comm semi_mem exists_semi_not_mem exists_addProj exists_addCompl_le isInv_sup' isInv_inf'
  isInv_toAddSubgroup smulHom_apply finite_addSubgroup finite_submodule exists_relCompl
  exists_Kfactor exists_toSimple exists_ofSimple exists_semilin_iso fr_fr_inv exists_twist_iso
  fp_disjoint_of_twists fp_disjoint_of_twists_nontriv

open GroupIso.W20CogenSU in
-- `W20SU/KToFp.lean`, `W20SU/Blocks.lean`, `W20SU/SquareT.lean`: injectivity over `F_2`.
#assert_proved asAlg_ofCoeff envFp_mem_range isAInjective_of_K asAlg_apply_mem asAlg_equivariant
  asAlg_rel isAInjective_of_idem isAInjective_of_block exists_elem_of_envAlg isAInjective_comp
  su_square_isAInjective

-- `W20SU/Models.lean` and the target: reduced to the elementary sub-step.
#assert_proved_modulo GroupIso.W20CogenSU.envCoverK_fqOut_unitary_of_models
  [GroupIso.W20CogenSU.su_fqOut_injective_models]
#assert_proved_modulo GroupIso.W19CogenTy.envCoverK_fqOut_unitary
  [GroupIso.W20CogenSU.su_fqOut_injective_models]
#assert_proved_modulo GroupIso.W19CogenTy.envCover0_fqOut_unitary
  [GroupIso.W20CogenSU.su_fqOut_injective_models]
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_unitary
  [GroupIso.W20CogenSU.su_fqOut_injective_models]
#assert_proved_modulo GroupIso.W17Cogen.factorEnvCover_type
  [GroupIso.W20CogenSU.su_fqOut_injective_models, GroupIso.W19CogenTy.factorEnvCover_spOmega]

end GroupIso.Verification
