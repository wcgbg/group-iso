import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `KerR`:

* `GroupIso.W18KerR.kerR_insertion` (`tensor:restriction-c-r`; statement unchanged) is proved
  (`GroupIso.W19KerR.kerR_insertion_glue`, `TTI2/Deep/W19KerR/Glue.lean`) using the degree-two
  occurrence theorem in `TTI2/Deep/W19KerR/DegTwo.lean` for a module list of length six:
  * `GroupIso.W19KerR.kerR_degTwo_six` (`tensor:restriction-c-r`, with `thm:large-component`): on a call listing six modules, the simple subquotients of the conjugation module
    `∏_a End_{F_p}(U_a)` of the original spaces, as modules for the preimage `D̂` of the selected
    classical product, on which the kernel on the arguments acts trivially, occur in degree at
    most two for the arguments and their duals.
* `GroupIso.W19KerR.kerR_degTwo` (the same without the length condition) is proved modulo
  `kerR_degTwo_six`: on a call listing three modules the original spaces are the arguments, and
  `End(V_a) ≅ V_a ⊗ V_a^*` (`deg2M_not_six`, from the generic `sq_map`, `sq_kernels`,
  `conj_tensor`, `deg2M_of_proj` of `ThreeTensor/Alg3/W19KerR/EndT.lean`).
* Proved in full: the prime-field form of `tensor:insertion-support` (ii) (`tensor:insertion-support`) for the cover of an explicit central product in the stable range
  (`GroupIso.W19KerR.fp_insertion`, `ThreeTensor/Alg3/W19KerR/`), in the three partitions of the
  positions: three distinct factors, `2 + 1` (from `W9Cubic.soc_not_deg2`), and one factor (the
  prime-field descent of `Classical.tensor_insertion_support`: an annihilator lemma `sq_of_ann`,
  the Galois descent `gal_desc` of annihilating elements of `K[G]` to `F_p[G]`, and the twisted
  decomposition `W6Cubic.triMap`); the Jordan–Hölder refinement `sq_refine` and the transfers
  between `D̂` and the cover.
* No new cited axiom; no statement of the paper changed.
-/

namespace GroupIso.Verification

open GroupIso.W19KerR in
-- `Alg3/W19KerR`: the prime-field insertion support for the cover.
#assert_proved SQ.of_sqIso_rev gact_eq_lc gactL gactL_apply sq_of_ann coefTr gact_mapRange
  gact_cK_coefTr gact_trace_decomp pow_pow_frob gal_desc dualMat dualMat_apply slotM slotM_apply
  mat_inv_eq slotM_eq_of natMatC_inv_transpose isNatFp_slot le_of_socle invariants_eq_bot_iff
  h0Zero_tprod_left h0Zero_tprod_right fix_of_deg fp_socle_distinct socle_three socle_two
  socle_one fp_socle_two_one fp_socle_one fp_socle fp_insertion piJ_surj wrep_eq_slotTw KillsW
  tmul_single_ne_zero sum_eq_zero_of_killsW gact_tmul_one eq_zero_of_tmul_single kills_nat
  kills_pair kills_of_occurs sqIso_of_comp occ_of_cover comps_socle_contra socle_oneFactor wrep
  wpair fr_fr fv_basic fv_wrep wrep_mod fvT fvT_smul fvT_fvT fvT_injective fvT_wpair kill_desc
  kdeg_of_kill sq_refine sub_transport inv_of_rel sq_of_rel sqIso_of_rel Deg2M deg2M_of_sqIso
  deg2M_of_rel occursDeg2Fp_of_deg2M argM

open GroupIso.W19KerR in
-- `Alg3/W19KerR/EndT`, `Deep/W19KerR/DegTwo`: the case of three modules.
#assert_proved sq_map sq_kernels vmv vmv_tmul vmv_surjective vmv_bijective vmv_equivariant
  conj_tensor conj_tensor_idx deg2M_of_proj deg2M_not_six

#assert_proved_modulo GroupIso.W19KerR.kerR_degTwo [GroupIso.W19KerR.kerR_degTwo_six]

-- `Deep/W19KerR/Glue`, `Deep/W18KerR/Insert`: `kerR_insertion` from the degree-two step.
#assert_proved_modulo GroupIso.W19KerR.kerR_insertion_glue [GroupIso.W19KerR.kerR_degTwo_six]

#assert_proved_modulo GroupIso.W18KerR.kerR_insertion [GroupIso.W19KerR.kerR_degTwo_six]

#assert_proved_modulo GroupIso.W16RunFacts.kerR_trans [GroupIso.W19KerR.kerR_degTwo_six]

end GroupIso.Verification
