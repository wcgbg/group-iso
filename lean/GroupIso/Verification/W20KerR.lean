import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `KerR`:

* `GroupIso.W19KerR.kerR_degTwo_six` (`tensor:restriction-c-r`; statement unchanged) is proved
  (`TTI2/Deep/W19KerR/DegTwo.lean`) from `GroupIso.W19KerR.orig_layers` (`tensor:restriction-c-r`;
  statement unchanged, moved to `TTI2/Deep/W20KerR/Glue.lean`), which is proved from two
  elementary readings of `thm:large-component`:
  * `GroupIso.W20KerR.orig_blocks` (`TTI2/Deep/W20KerR/OrigBlocks.lean`; items 1 and 2 on
    the original spaces): the conclusions of `W18KerC.orig_structure` together with, for each
    original space, a flag invariant under the components `Q_i`, with layers trivial for `O`,
    moved by at most one `Q_i`, through its natural module in natural coordinates unless the
    central quotient of `Q_i/O` is alternating;
  * `GroupIso.W20KerR.arg_natural` (proved; `TTI2/Deep/W20KerR/ArgNat.lean`; items 3 and 4 on the
    arguments, as at `tensor:pairing-map-its-parameters`): `D̂` acts on each argument through a homomorphism onto
    a classical group in natural coordinates of dimension at least `64` with central quotient of
    order `> p^{C d₀}` (natural or dual module). Proved from `W11Deep.g6_cover`, the
    containment of the large local component in the image of `D̂` (`arg_D_cont`,
    `TTI2/Deep/W20KerR/ArgCont.lean`, the argument of `W13Cover.arg_D`) and
    `Cited.kleidmanLiebeck90_classical_quasisimple`.
* Proved in full: the comparison of the two classical products (`TTI2/Deep/W20KerR/Match.lean`:
  `le_sup_iSup_of_mod`, three-subgroup lemma; `single_comp`), Steinberg's identification of two
  natural modules over `F_p` with the scalars removed and the trace dual
  (`TTI2/Deep/W20KerR/Nat.lean`: `nat_iso`, from `Cited.steinberg60_iso_semilinear`), the layer
  lemmas (`TTI2/Deep/W20KerR/Act.lean`: `arg_factor`, `layer_nat`, `cqNonalt_of_classical`, which
  use `Cited.kleidmanLiebeck90_classical_quasisimple`), `arg_natural`, and, as before,
  `TTI2/Deep/W20KerR/Layers.lean` (`tensor:restriction-c-r`).
* Hence `orig_layers`, `kerR_degTwo_six`, `kerR_degTwo`, `kerR_insertion_glue`,
  `W18KerR.kerR_insertion` and `W16RunFacts.kerR_trans` are proved modulo `orig_blocks`.
* No new cited axiom (`steinberg60_iso_semilinear` and `kleidmanLiebeck90_classical_quasisimple`
  were already among the axioms of `GroupIso.headline`); no statement of the paper changed.
-/

namespace GroupIso.Verification

open GroupIso.W20KerR in
-- `Deep/W20KerR/Layers`: simple subquotients of `End(U)` for a flag with trivial and slot layers.
#assert_proved sq_map_on sq_chain AllDeg2 deg2M_of_map_on allDeg2_of_chain allDeg2_of_proj bRep
  bRep_apply mat_inv_mul mat_mul_inv colSub mem_colSub killSub mem_killSub mulLeftL mulRightL
  mono_of_succ allDeg2_img allDeg2_kill slotMat slotM_eq dualMat_dualMat dualMat_slotMat vmv2
  vmv2_tmul vmv2_surjective vmv2_bijective vmv2_equivariant allDeg2_triv allDeg2_slot
  allDeg2_tprod allDeg2_dualSlot colL rowL allDeg2_slot_triv allDeg2_triv_slot allDeg2_slot_slot
  exists_psi allDeg2_rows allDeg2_conj isSimple_restrict iso_restrict_up slotM_comp slotM_eq_one
  deg2M_of_restrict

open GroupIso.W20KerR in
-- `Deep/W20KerR/Nat`: two natural modules of one quasisimple group over `F_p` (Steinberg).
#assert_proved mk_mem_center_iff commutator_sup_eq_top link_core0 map_inv_transpose natMat nat_iso

open GroupIso.W20KerR in
-- `Deep/W20KerR/Match`: the components of the original spaces inside the selected product.
#assert_proved comm_mul_left' comm_mul_right' le_iSup_of_perfect dich_mod le_comm_sup
  le_sup_iSup_of_mod single_comp

open GroupIso.W20KerR in
-- `Deep/W20KerR/Act`: layers over the components inside the selected product.
#assert_proved iSup_induction' layer_triv_iSup layer_inter_iSup mat_eq_one_of natMat_one
  eq_one_of_natMat cq_equiv_range card_cq_range_le cqNonalt_of_classical arg_factor layer_nat

open GroupIso.W20KerR in
-- `Deep/W20KerR/ArgCont`, `Deep/W20KerR/ArgNat`: the selected classical product on an argument.
#assert_proved arg_D_cont isQuasisimple_of_mulEquiv card_cq_congr rangeEquivOfKer natMat_mul
  natMat_injective arg_natural

-- `Deep/W20KerR/Glue`: the layers of the original spaces, from the two readings of
-- `thm:large-component`.
#assert_proved_modulo GroupIso.W19KerR.orig_layers
  [GroupIso.W20KerR.orig_blocks]

-- `Deep/W19KerR/DegTwo` and its consumers.
#assert_proved_modulo GroupIso.W19KerR.kerR_degTwo_six
  [GroupIso.W20KerR.orig_blocks]

#assert_proved_modulo GroupIso.W19KerR.kerR_degTwo
  [GroupIso.W20KerR.orig_blocks]

#assert_proved_modulo GroupIso.W19KerR.kerR_insertion_glue
  [GroupIso.W20KerR.orig_blocks]

#assert_proved_modulo GroupIso.W18KerR.kerR_insertion
  [GroupIso.W20KerR.orig_blocks]

#assert_proved_modulo GroupIso.W16RunFacts.kerR_trans
  [GroupIso.W20KerR.orig_blocks]

end GroupIso.Verification
