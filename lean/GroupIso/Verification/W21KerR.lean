import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.OrigBlocks
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `KerR`:

* `GroupIso.W20KerR.orig_blocks` (`thm:large-component`, items 1 and 2, `thm:large-component`, on the
  original spaces, as used at `tensor:restriction-c-r`; statement unchanged) is proved
  (`TTI2/Deep/W20KerR/OrigBlocks.lean`, helpers in `TTI2/Deep/W21KerR/`):
  * `W21KerR/Flag.lean`: good layers and flags (`O` trivial, at most one `Q_j` moving a layer,
    alternating or natural), their concatenation, the passage to `(B + P)/(A + P)`
    (`goodFlag_sup`) and the pull-back along an equivariant map (`goodFlag_comap`);
  * `W21KerR/Copies.lean`: independence of the coordinate vectors of item 1 modulo `L_s`
    (`coords_indep`), the natural matrices as a homomorphism (`exists_pi_of_natural`), and the flag
    of copies of a natural block module (`copies_goodFlag`);
  * `W21KerR/Block.lean`: every block of the joint flag has a good flag (`block_goodFlag`; the
    alternating case through `LCSel.cqIso_of_sup` and `LCSel.not_cqNonalt_of_alt`), hence every
    layer of the joint flag (`layer_goodFlag`) and every invariant subspace embedded equivariantly
    (`goodFlag_bot_top`);
  * `W21KerR/Embed.lean`: each original space sits equivariantly in the joint space
    (`exists_orig_embed`).
* Hence `W19KerR.orig_layers`, `W19KerR.kerR_degTwo_six`, `W19KerR.kerR_degTwo`,
  `W19KerR.kerR_insertion_glue`, `W18KerR.kerR_insertion`, `W16RunFacts.kerR_trans`,
  `W16RunFacts.kerComm_local` and `W16RunFacts.kerTrans_local` are proved.
* No new cited axiom; no statement changed.
-/

namespace GroupIso.Verification

open GroupIso.W21KerR in
-- `Deep/W21KerR/Flag`: good flags.
#assert_proved NatLayer GoodLayer QInv GoodFlag flag_le_of_mono GoodFlag.le GoodFlag.qinv_left
  GoodFlag.qinv_right goodFlag_refl goodFlag_single goodFlag_trans goodFlag_chain qinv_sup
  triv_sup goodLayer_sup goodFlag_sup qinv_comap triv_comap exists_lift goodLayer_comap
  goodFlag_comap

open GroupIso.W21KerR in
-- `Deep/W21KerR/Copies`: the copies of a natural block module.
#assert_proved actJ cvec coords_indep exists_pi_of_natural copyF copyL copyL_apply mem_copyF
  copyL_mem copyF_zero copyF_mono copyF_le span_copies copyL_indep copyF_succ_le copyL_act
  copies_goodFlag

open GroupIso.W21KerR in
-- `Deep/W21KerR/Block`, `Deep/W21KerR/Embed`: blocks, layers and the original spaces.
#assert_proved cqNonalt_comap OJ QJ glin_mem_of_map_eq not_cqNonalt_block exists_pi_block
  block_goodFlag exists_blockIdx layer_goodFlag goodFlag_bot_top psiO_embed exists_orig_embed

-- `Deep/W20KerR/OrigBlocks` and its consumers.
#assert_proved GroupIso.W20KerR.orig_blocks GroupIso.W19KerR.orig_layers
  GroupIso.W19KerR.kerR_degTwo_six GroupIso.W19KerR.kerR_degTwo
  GroupIso.W19KerR.kerR_insertion_glue GroupIso.W18KerR.kerR_insertion
  GroupIso.W16RunFacts.kerR_trans GroupIso.W16RunFacts.kerComm_local
  GroupIso.W16RunFacts.kerTrans_local

end GroupIso.Verification
