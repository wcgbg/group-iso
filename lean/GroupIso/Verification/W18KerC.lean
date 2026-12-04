import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 18, key `KerC`:

* `GroupIso.W16RunFacts.kerComm_mod_R` (`[D̂, K] ≤ R [K, K]`, the passage from `R` to the kernel
  `K` of the action on the arguments in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`, not written out in the paper; statement unchanged) is proved
  (`TTI2/Deep/W18KerC/`), with no new cited axiom:
  * `W18KerC.core_comm` (`Core.lean`, abstract group theory): components of a normal central
    product of quasisimple groups (modulo `O`) centralise every normal subgroup they do not lie
    in, modulo its derived subgroup (`comm_factor_mem`, three-subgroup lemma); a quasisimple
    section `A/K` whose nonalternating central quotient exceeds the index `[N : C]` and
    `3^{|X|}` (for `H/N` acting faithfully on `X`) lies in `C K` (`le_sup_of_large`, with
    `Cited.gmp17_simpleSection_bound` through `LCSel.card_lt_three_pow_of_perm`, as in the proof
    of `thm:large-component`);
  * `W18KerC.orig_structure` (`Orig.lean`): `thm:large-component`(2) run on the joint action of
    `H` on the three original spaces, pulled back to `H`; `O_p` of that image acts trivially on
    the original composition factors (`opc_le_rSub`);
  * `W18KerC.d_structure` (`DComp.lean`, `DBlock.lean`): the selected classical product is
    generated modulo `K` by the preimages of the selected factors over the blocks of the three
    arguments (`arg_block`), whose central quotients are those of the large classical
    components of the arguments (`> p^{C d₀}`) and not alternating
    (`cqNonalt_of_classical_big`);
  * on a call listing three modules `K ≤ R` (`kSub_le_rSub_of_three`); on a call listing six,
    `d₀ = 2 Σ dim U_a` (`OrigEq`) makes the selected components larger than the bounds of the
    original spaces.
* `GroupIso.W16RunFacts.kerComm_local` and `kerTrans_local` now rest only on
  `GroupIso.W16RunFacts.kerR_trans`.
* No new cited axiom; no statement of the paper changed.
-/

namespace GroupIso.Verification

open GroupIso.W18KerC in
-- `Deep/W18KerC/Core`: components and normal subgroups.
#assert_proved comm_factor_mem comm_sup_mem isQuasisimple_map_mk comm_sup_mem_mod
  le_sup_of_large core_comm

open GroupIso.W18KerC in
-- `Deep/W18KerC/Orig`: `thm:large-component` on the original spaces.
#assert_proved comap_isQuasisimpleMod origRho_eq origRho_repOK origI_reps_len jDim_origI
  origJ_valid opc_le_rSub orig_structure

open GroupIso.W18KerC in
-- `Deep/W18KerC/DBlock`, `DComp`: the components of the selected classical product.
#assert_proved arg_block comap_cqIso rhoJ_eq_one cqNonalt_of_classical_big d_structure

open GroupIso.W18KerC in
-- `Deep/W18KerC/Glue`: the target.
#assert_proved kSub_le_rSub_of_three kerComm_mod_R_glue

#assert_proved GroupIso.W16RunFacts.kerComm_mod_R

#assert_proved_modulo GroupIso.W16RunFacts.kerComm_local [GroupIso.W16RunFacts.kerR_trans]

#assert_proved_modulo GroupIso.W16RunFacts.kerTrans_local [GroupIso.W16RunFacts.kerR_trans]

end GroupIso.Verification
