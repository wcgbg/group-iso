import GroupIso.Deg2.W5Cl.Glue
import GroupIso.Deg2.W10Shifts.ShCount
import GroupIso.Deg2.W10Shifts.ShJob
import GroupIso.Deg2.W10Shifts.ShSpec
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 10, key `Shifts`:

* The characteristic-two ambient step is re-split (option (b) of the wave-9 report, following
  `family:projected-equation-construction`): `W8ClTwo.two_shifts` lists the scalar-shift tuples
  modulo `W8ClTwo.locDenA` (the `ℓ`-values of the `I_0` coordinates are no longer part of the
  shift), and the branch condition is `W8ClTwo.brDen = (⊕_j den_j + C) ∩ locDenA`
  (`Deg2/W8ClTwo/Defs.lean`). In the wave-8 split, `two_shifts` had to list `ℓ`-values allowed by
  the correlated relations `C`, which are not scalar shifts (example: `m = 3`, `Sp_6(2)`,
  `Y = E₀₃ + E₃₃`, `g = I + E₀₃`).
* `W8ClTwo.two_forms` is restated for `brDen` and proved (`Deg2/W8ClTwo/Forms.lean`, from
  `Deg2/W10Shifts/`): inside a branch, `v ∈ locDenA` lies in `⊕_j den_j + C` exactly when its tuple
  of `ℓ`-values `Psi v` lies in `Psi (C ∩ condDen)` (`W10Shifts.den_iff_psi`); the algorithm
  `W10Shifts.formsA` computes a matrix `P` with that kernel (`W10Shifts.pL_spec`) and maps the
  additive data of `W9Forms.formsCore` by `P` (`W10Shifts.formsA_spec`), so that
  `struct:additive-kernel` imposes all scalar and trace conditions jointly.
  It uses `MTC.cor_form_tuples_char2`, as in wave 9; no new cited axiom.
* `W8ClTwo.two_branch` and the glue `W8ClTwo.two_model_ambient_of_steps` are proved again for the
  new statements; the characteristic-two ambient step rests only on `W8ClTwo.two_shifts`.
* Second session: `W8ClTwo.two_shifts` is reduced to `W10Shifts.combineL2_tracked` (algorithmic
  sub-step: the combinations of the factor search contain the tracked part of every realized
  difference) and `W10Shifts.natural_scalar_span` (elementary sub-step: the scalars of `K` lie in
  the `F_p`-span of a stable derived classical group in its natural module). Proved: the algorithm
  `W10Shifts.shiftAlg2` and its polynomial time, the listed vectors in `⊕_j den_j + C`, the
  representatives modulo `locDenA`, the tracked part of a realized difference (with the fixed
  tensors of `T/A` and `I_0` in `A`), the factor-search invariant, the equations of a job, the
  basic-module facts (irreducibility over the summand field, fixed matrices invertible), and the
  count `CountOK2` from the commutation and injectivity of the shift matrices. No new cited axiom.
* Third session: both sub-steps are proved, so `W8ClTwo.two_shifts`, the characteristic-two
  ambient step `W7ClTwo.two_model_ambient` and `W5Cl.cl_ambient_two` are proved.
  `W10Shifts.natural_scalar_span` (`Deg2/W10Shifts/ShScalPf.lean`): the derived group is a classical
  matrix group in the stable range; its natural module is irreducible over `F_p` with commutant `K`
  (`matrix:local-structural-input-its-construction`, `thm:large-component`; the arguments of `W3Coords.classical_fp_centralizer` and
  `W7Deep.fp_irreducible` with Witt index `32`), so by the Jacobson density theorem the subring
  it generates contains `K I`. `W10Shifts.combineL2_tracked` (`Deg2/W10Shifts/ShTr*.lean`): the
  candidate spans decode to fixed matrices, an active summand is square with an invertible pivot
  or has two trivial basic modules, the candidate span of a job has at most `p^{d_i}` elements, and
  the realized element solves the equations of the jobs; the combination decodes to the tracked
  part. No new cited axiom.
-/

namespace GroupIso.Verification

-- The restated form step and the branch.
#assert_proved GroupIso.W8ClTwo.two_forms GroupIso.W8ClTwo.two_branch

-- `W8ClTwo/Defs`: the local denominator modulo the `ℓ`-lines and the branch denominator.
#assert_proved GroupIso.W8ClTwo.sqLocA GroupIso.W8ClTwo.sqLoc_le_sqLocA
  GroupIso.W8ClTwo.locDenAS GroupIso.W8ClTwo.locDenS_le_locDenAS GroupIso.W8ClTwo.locDenA
  GroupIso.W8ClTwo.locDen_le_locDenA GroupIso.W8ClTwo.brDen GroupIso.W8ClTwo.brDen_le_den
  GroupIso.W8ClTwo.locDen_le_brDen

-- `W10Shifts/Den`: the denominator inside a branch.
#assert_proved GroupIso.W10Shifts.sqCond GroupIso.W10Shifts.sqPsi GroupIso.W10Shifts.condDen
  GroupIso.W10Shifts.Psi GroupIso.W10Shifts.exists_ell_eq GroupIso.W10Shifts.sqCond_decomp
  GroupIso.W10Shifts.sqPsi_den GroupIso.W10Shifts.sqPsi_loc GroupIso.W10Shifts.condS_decomp
  GroupIso.W10Shifts.psiS_den GroupIso.W10Shifts.psiS_loc GroupIso.W10Shifts.den_iff_psi

-- `W10Shifts/U*`: the matrix `P`, its polynomial time and its correctness.
#assert_proved GroupIso.W10Shifts.pL GroupIso.W10Shifts.pL_polyTime GroupIso.W10Shifts.pL_spec
  GroupIso.W10Shifts.annihilator GroupIso.W10Shifts.condF_iff GroupIso.W10Shifts.mem_condS_iff
  GroupIso.W10Shifts.phiRows_iff GroupIso.W10Shifts.psiBlock GroupIso.W10Shifts.ellL_dec
  GroupIso.W10Shifts.j00L_dec GroupIso.W10Shifts.mem_relSub_iff GroupIso.W10Shifts.sysL_mulVec

-- `W10Shifts/Forms*`: the form step with the affine target of the `ℓ`-values.
#assert_proved GroupIso.W10Shifts.formsA GroupIso.W10Shifts.formsA_polyTime
  GroupIso.W10Shifts.formsA_spec GroupIso.W10Shifts.locA_iff GroupIso.W10Shifts.locDenAS_iff

-- Second session: the algorithm `shiftAlg2` and its polynomial time.
#assert_proved GroupIso.W10Shifts.shiftAlg2 GroupIso.W10Shifts.shiftAlg2_polyTime
  GroupIso.W10Shifts.factorSearch2_polyTime GroupIso.W10Shifts.combineL2_polyTime
  GroupIso.W10Shifts.repOf_polyTime GroupIso.W10Shifts.denGens_polyTime

-- The factor search, the equations of a job and the decoding.
#assert_proved GroupIso.W10Shifts.searchInv2 GroupIso.W10Shifts.factorSearch2_mem
  GroupIso.W10Shifts.kcoreK GroupIso.W10Shifts.presCoord_uMatC GroupIso.W10Shifts.eqn_of_conj
  GroupIso.W10Shifts.comm_of_conj GroupIso.W10Shifts.uMatC_inj GroupIso.W10Shifts.lmul_isUnit
  GroupIso.W10Shifts.unflat_padRow_self GroupIso.W10Shifts.unflat_padRow_ne
  GroupIso.W10Shifts.Coord_sliceL_trk GroupIso.W10Shifts.phiA_iff GroupIso.W10Shifts.psiS'_iff
  GroupIso.W10Shifts.denGens_iff GroupIso.W10Shifts.spanVecs_append
  GroupIso.W10Shifts.sliceL_mem_span GroupIso.W10Shifts.exists_coef

-- Fixed matrices, fixed tensors, scalar spans (abstract parts).
#assert_proved GroupIso.W10Shifts.scalSpan_comm GroupIso.W10Shifts.scalSpan_inv
  GroupIso.W10Shifts.map_mem_closure GroupIso.W10Shifts.fixed_isUnit
  GroupIso.W10Shifts.fixed_zero_left GroupIso.W10Shifts.fixed_zero_right
  GroupIso.W10Shifts.fix_alt GroupIso.W10Shifts.sq_rho_eq GroupIso.W10Shifts.sub_trkPartS_mem

-- The listed vectors and the representatives.
#assert_proved GroupIso.W10Shifts.shiftAlg2_listed GroupIso.W10Shifts.repOf_mem
  GroupIso.W10Shifts.unflat_surjective GroupIso.W10Shifts.unflat_mem_den_of_span

-- The scalar span of a stable classical group and its consequences (third session).
#assert_proved GroupIso.W10Shifts.natural_scalar_span GroupIso.W10Shifts.fp_centralizer_stable
  GroupIso.W10Shifts.fp_irred_stable GroupIso.W10Shifts.scal_mem_closure
  GroupIso.W10Shifts.scalSpan_twistDual GroupIso.W10Shifts.comm_scalar
  GroupIso.W10Shifts.basic_irr GroupIso.W10Shifts.basic_noFix GroupIso.W10Shifts.basic_dich
  GroupIso.W10Shifts.basic_cent GroupIso.W10Shifts.basic_some GroupIso.W10Shifts.countOK2_of
  GroupIso.W10Shifts.sq_rel_alt

-- The combinations contain the tracked part (third session).
#assert_proved GroupIso.W10Shifts.combineL2_tracked GroupIso.W10Shifts.decMat_xMat_slice
  GroupIso.W10Shifts.den_trk_fixed GroupIso.W10Shifts.candSpan_fixed
  GroupIso.W10Shifts.card_le_of_comm GroupIso.W10Shifts.conj_sq GroupIso.W10Shifts.basisS_span
  GroupIso.W10Shifts.basisS_li GroupIso.W10Shifts.candV_inj GroupIso.W10Shifts.active_facts
  GroupIso.W10Shifts.job_comm GroupIso.W10Shifts.job_eqn GroupIso.W10Shifts.job_inj
  GroupIso.W10Shifts.card_basis_job GroupIso.W10Shifts.combineL2_mem
  GroupIso.W10Shifts.unflat_padRow_at GroupIso.W10Shifts.unflat_forced2_self

-- The scalar shifts and the characteristic-two ambient step.
#assert_proved GroupIso.W10Shifts.shiftAlg2_realized GroupIso.W8ClTwo.two_shifts
  GroupIso.W8ClTwo.two_model_ambient_of_steps GroupIso.W7ClTwo.two_model_ambient
  GroupIso.W5Cl.cl_ambient_two

end GroupIso.Verification
