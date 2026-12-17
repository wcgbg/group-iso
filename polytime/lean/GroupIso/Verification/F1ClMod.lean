import GroupIso.Classical.OddChainInj
import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.F1ClMod.BinaryDim
import GroupIso.Verification.Audit

/-!
Axiom audit for faithfulness wave 1, key `ClMod`: the missing parts of `family:odd-image`
(`family:matrix-enveloping-algebras-injective-quotients`, mixed families), `family:chain-injectives` (mixed families and the
polynomial auxiliary dimension), `family:binary-adjoint` (mixed families) and
`family:binary-images` (a size bound). Helpers are in `Classical/F1ClMod/`.
-/

namespace GroupIso.Verification

-- `F1ClMod/Greedy`: few detecting subgroups suffice (`k ≤ dim(N/P)`).
#assert_proved GroupIso.F1ClMod.p_mul_card_le GroupIso.F1ClMod.exists_small_detecting

-- `W4OddR/Emb/Core` (refactored): bounded local embeddings.
#assert_proved GroupIso.Classical.W4OddR.LocalEmbB GroupIso.Classical.W4OddR.LocalEmbB.toLocalEmb
  GroupIso.Classical.W4OddR.card_natHomSum_le GroupIso.Classical.W4OddR.localEmbB_of_decomp
  GroupIso.Classical.W4OddR.embeds_of_decomp

-- `F1ClMod/OddDim`: the auxiliary dimension of `family:chain-injectives`.
#assert_proved GroupIso.F1ClMod.embeds_of_family GroupIso.F1ClMod.embeds_of_localB
  GroupIso.F1ClMod.embeds_of_odd_image_dim

-- `F1ClMod/Mixed`: the chain part inside the whole product.
#assert_proved GroupIso.F1ClMod.envFp_comp_surjective GroupIso.F1ClMod.isInv_comp_iff
  GroupIso.F1ClMod.chainInjectives_pullback

-- `OddChainInj`: `family:odd-image` and `family:chain-injectives`, mixed families and the
-- auxiliary dimension; `family_chain_injectives_full` implies `family_chain_injectives`.
#assert_proved GroupIso.Classical.family_odd_image_mixed
  GroupIso.Classical.family_chain_injectives_mixed GroupIso.Classical.chain_injectives_embedding_dim
  GroupIso.Classical.family_chain_injectives_full

-- `CharTwo/Adjoint`: `family:binary-adjoint` for mixed families.
#assert_proved GroupIso.Classical.family_binary_adjoint_mixed

-- `P6bC2Img/DualRegular`, `F1ClMod/BinaryDim`: the size bound of `family:binary-images`.
#assert_proved GroupIso.Classical.P6bC2Img.exists_dualReg_model_finrank
  GroupIso.Classical.P6bC2Img.exists_dualReg_model
  GroupIso.Classical.binary_injective_cogenerator_card
  GroupIso.Classical.binary_embed_of_cogenerator_card GroupIso.Classical.family_binary_images_card

end GroupIso.Verification
