import GroupIso.Classical.Alg.Cogen.W16.Typed
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `CogenSpO`: the characteristic-two target model for the components of
one factor of type `Sp` or `Ω` (`W19CogenTy.factorEnvCover_spOmega`, `family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`), split by the type.

* `Cogen/W20/FormH1`: polar duality for twisted natural modules (`formDual_conj`); `FactorH1` for a
  stable orthogonal factor (`factorH1_orthogonal_two`, from `family:orthogonal-h1`); the pair
  clause of `FactorH1` for a stable symplectic factor (`factorPairH1_symplectic_two`, from
  `family:binary-acyclic`).
* `Cogen/W20/FixPair`: `fqOut` is a target model given only the pair clause
  (`twoTargetFacts_fqOut_of_pairH1`).
* `Cogen/W20/SymOut`: the symmetric-square model `T/A` of a symplectic factor in explicit
  coordinates (`symOut`), computed in polynomial time (`symOut_polyTime`).
* `Cogen/W20/SymCoord`, `SymRho`, `SymAct`, `SymSpan`, `SymIso`, `SymH1`, `SymRep`, `SymWit`,
  `SymSpec`: its target facts (`symOut_twoTargetFacts`): flattened coordinates, action matrices,
  numerator and denominator, the identification with `Mat(n, K)/A` for every classical witness,
  and `H^1(Sp(J), T/A) = 0` (`family:binary-acyclic`).
* `Cogen/W19/Types`: the orthogonal case with the answer `fqOut` (`factorEnvCover_omega`), modulo
  the elementary sub-step `envCoverK_fqOut_omega`; the symplectic case with the answer
  `fqOut ⊕ T/A` (`factorEnvCover_symplectic`), modulo the elementary sub-step
  `envCover0_symplectic`. (Historical record of wave 20: wave 21 proves `envCoverK_fqOut_omega`, so
  `factorEnvCover_omega` is now fully proved; see `GroupIso/Verification/W21CogenO.lean`.)

No new cited axiom; the cited axioms used (`ffss99_gl_h1_short`,
`putman23_sl_stabilization_injective`, `steinberg81_derived_perfect_centralExt_split`,
`taylor92_witt_extension`) are already on the path of `GroupIso.headline`.
-/

namespace GroupIso.Verification

open GroupIso.W20CogenSpO in
-- `Cogen/W20/FormH1`, `Cogen/W20/FixPair`: `H^1` of the same-factor products.
#assert_proved formDual_conj pairH1_of_conj basicH1_of_conj factorH1_orthogonal_two
  sp_twistPair_h1 factorPairH1_symplectic_two odd_whole_hom_oneFactor_pair
  twoTargetFacts_fqOut_of_pairH1

open GroupIso.W20CogenSpO in
-- `Cogen/W20/Sym*`: the symmetric-square model of a symplectic factor.
#assert_proved symOut_polyTime unflat_bijective unflat_symAct mem_symNum_iff mem_symDen_iff
  isoAdd_presented h1QuotZero_of_actsThrough' sp_TA_h1 conjRepZ_nat_h1 natRep_witness
  isoAdd_conj_mo symOut_core symOut_twoTargetFacts

open GroupIso.W19CogenTy in
-- `Cogen/W19/Types`: the target facts of the orthogonal and symplectic answers.
#assert_proved twoTargetFacts_fqOut_omega twoTargetFacts_fqOut_symplectic twoTargetFacts_symOut

-- `Cogen/W19/Types`: the orthogonal and symplectic cases, reduced to the elementary sub-steps.
#assert_proved_modulo GroupIso.W19CogenTy.envCover0_fqOut_omega
  [GroupIso.W19CogenTy.envCoverK_fqOut_omega]
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_omega
  [GroupIso.W19CogenTy.envCoverK_fqOut_omega]
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_symplectic
  [GroupIso.W19CogenTy.envCover0_symplectic]
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_spOmega
  [GroupIso.W19CogenTy.envCoverK_fqOut_omega, GroupIso.W19CogenTy.envCover0_symplectic]

end GroupIso.Verification
