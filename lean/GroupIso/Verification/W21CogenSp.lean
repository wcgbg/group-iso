import GroupIso.Classical.Alg.Cogen.W19.Types
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `CogenSp`: the maps from the dual of the enveloping algebra for a
symplectic factor in characteristic two (`W19CogenTy.envCover0_symplectic`, `family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`), now proved.

* `Cogen/W21Sp/SpDual`: the dual of `𝒜₀ = {b ∈ End_C(T) : b ω = 0}` embeds in copies of
  `I_H = T/Kω` and `I_W = T/A` (`b0_decomp`, `piH`, `piW`, `b0Dual_jointKer`).
* `Cogen/W21Sp/Ann`: maps from `D(A_{M'})` transfer to `D(A_M)` when `M` and `M'` have the same
  annihilator in `F_p[D]` (`envCover0_of_ann`).
* `Cogen/W21Sp/FieldSp`: the natural representation of a symplectic factor maps onto `Sp(B)` in the
  stable range (`natRep_sp`, `stable_of_sympl`); polar duality over `F_p` (`dual_iso`).
* `Cogen/W21Sp/AnnEquiv`, `Cogen/W21Sp/Main`: a symplectic block and `V ⊗ V` have the same
  annihilator (`kill_nat`, `ann_equiv`).
* `Cogen/W21Sp/SpSep`: the squares `T^{[i]}` separate from the distinct-twist products
  (`sep_sp`), the twisted products are irreducible (`sp_twisted_irred`), and the trace descent gives
  the idempotent of `T` in `F_2[D]` (`exists_xS`).
* `Cogen/W21Sp/SpElem`: `𝒜₀` lies in `A_ρ` (`exists_liftB0`, from `Classical.family_sp_square`),
  `A_ρ = F_2 e ⊕ 𝒜₀ ⊕ A_ρ (1 - e)` (`elemOf_decompS`), and the fixed vectors of `D(A_ρ)`
  (`fixed_lift_zero`, `fixed_of_lift_zero`).
* `Cogen/W21Sp/SpFK`: the trace pairing `fK` and the maps to `T/Kω`, `T/A` (`piHF`, `piWF`).
* `Cogen/W21Sp/SpSemi`: the semisimple twisted part (`exists_twistedMapsS`, `twisted_fixed_zero`).
* `Cogen/W21Sp/Assembly`: `fixed_T0`, `envCover0_sumOut_of`, `envCover0_of_spSq`.
* `Cogen/W21Sp/SymTarget`, `Cogen/W21Sp/FqTarget`: the targets `T/A` (`symOut`) and `M₂/M₂^D`
  (`fqOut`) in coordinates (`sym_target`, `exists_iota`, `fq_target`).
* `Cogen/W21Sp/Core`: the square `V ⊗ V` of the natural module (`envCover0_spSquare`).

`GroupIso.headline` newly depends on the cited axioms `Cited.dipperDotyHu_sp_schurWeyl_two` and
`Cited.steinberg_spSquare_twist_disjoint` (through `Classical.family_sp_square`, cited at `family:general-linear-symplectic-unitary-tensor-squares`, `family:sp-square`); no new axiom was added to `GroupIso/Cited/`.
-/

namespace GroupIso.Verification

open GroupIso.W21CogenSp in
#assert_proved b0_decomp piH_apply_functional piH_equivariant piW_apply_functional
  piW_equivariant b0Dual_jointKer envCover0_of_ann stable_of_sympl natRep_sp dual_iso exists_Q
  actM_zero_iff actM_compRep_one act_comp_of_shape kill_nat ann_equiv

open GroupIso.W21CogenSp in
#assert_proved spPair_full sp_compDisjoint sep_sp sp_twisted_irred exists_xS actTL_mem_spComm
  actT0_omega exists_x0 exists_liftB0 elemOf_decompS fixed_mul fixed_lift_zero fixed_of_lift_zero
  fK trace_fK fK_equivariant fK_fixed piHF_equivariant piWF_equivariant lift_zero_of_piF
  exists_twistedMapsS twisted_fixed_zero envCover0_sumOut_of fixed_mem_typeImgs fixed_T0
  emb0S_repM envCover0_of_spSq sym_target two_repM exists_iota fq_target envCover0_of_spData
  envCover0_spSquare envCover0_sp

#assert_proved GroupIso.W19CogenTy.envCover0_symplectic
#assert_proved_modulo GroupIso.W19CogenTy.factorEnvCover_spOmega
  [GroupIso.W19CogenTy.envCoverK_fqOut_omega]

#assert_axioms GroupIso.W19CogenTy.envCover0_symplectic
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.dipperDotyHu_sp_schurWeyl_two,
    GroupIso.Cited.steinberg_leviSquare_disjoint, GroupIso.Cited.steinberg_spSquare_twist_disjoint,
    GroupIso.Cited.steinberg_twistProduct_absIrred]

end GroupIso.Verification
