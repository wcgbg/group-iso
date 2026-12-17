import GroupIso.Classical.Alg.ReprRedCogen
import GroupIso.Classical.Alg.Cogen.W6.ChainEmb
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 6, key `Cogen`: step 1 of `family:representation-reduction`
(`family:representation-reduction`), the explicit injective cogenerator. The embeddings of the chain injectives
`M_i/K_i I` and `(⊕_i M_i)/P_*` of `family:chain-injectives` in the universal
model (`W5Cogen.univEmb_chain`, `family:representation-reduction`) are proved (`Classical/Alg/Cogen/W6/`), so
the odd-characteristic construction is proved in full: `W5Cogen.oddModel_univ_alg`,
`W3Cogen.oddModel_of_fieldData`, `W3Cogen.reprRed_oddModel_alg` and
`Alg.reprRed_cogenerator_odd`. The characteristic-two model is assembled in `Classical/Alg/ReprRedCogen.lean`.
-/

namespace GroupIso.Verification

-- `Cogen/W6/ChainLin`: matrices over `K_i` in natural coordinates, the trace functional, and the
-- span of the powers of `θ_i`.
#assert_proved GroupIso.W6Cogen.mulVecL GroupIso.W6Cogen.cM GroupIso.W6Cogen.cM_mulVec
  GroupIso.W6Cogen.e_cM_mulVec GroupIso.W6Cogen.cM_eq_of GroupIso.W6Cogen.cM_add
  GroupIso.W6Cogen.cM_zero GroupIso.W6Cogen.cM_mul GroupIso.W6Cogen.cM_smul_one
  GroupIso.W6Cogen.cM_injective GroupIso.W6Cogen.cM_conj GroupIso.W6Cogen.cMHom
  GroupIso.W6Cogen.cM_comm_scalM GroupIso.W6Cogen.f00 GroupIso.W6Cogen.exists_trace_rep
  GroupIso.W6Cogen.hfac GroupIso.W6Cogen.trDef_eq GroupIso.W6Cogen.hfac_ne_zero
  GroupIso.W6Cogen.thSpan GroupIso.W6Cogen.factor_data

-- `Cogen/W6/ChainDen`: the denominator of the chain components of the universal model.
#assert_proved GroupIso.W6Cogen.e00 GroupIso.W6Cogen.e00_of_pos GroupIso.W6Cogen.e00Hom
  GroupIso.W6Cogen.unvecHom GroupIso.W6Cogen.chBlk GroupIso.W6Cogen.vecU_add
  GroupIso.W6Cogen.vecU_smul GroupIso.W6Cogen.placedXHom GroupIso.W6Cogen.placedX_smul
  GroupIso.W6Cogen.chBlk_placedX_self GroupIso.W6Cogen.chBlk_placedX_ne
  GroupIso.W6Cogen.mem_of_chBlk GroupIso.W6Cogen.chBlk_placedX_mem
  GroupIso.W6Cogen.e00_chBlk_placedX GroupIso.W6Cogen.tr00 GroupIso.W6Cogen.tr00_placedX
  GroupIso.W6Cogen.dec1 GroupIso.W6Cogen.dec2 GroupIso.W6Cogen.dec3 GroupIso.W6Cogen.mem_univPI
  GroupIso.W6Cogen.chainGood GroupIso.W6Cogen.one_mem_thSpan GroupIso.W6Cogen.pow_mem_thSpan
  GroupIso.W6Cogen.smul_one_mem_thSpan GroupIso.W6Cogen.placedX_blocks
  GroupIso.W6Cogen.univPI_le_chainGood GroupIso.W6Cogen.placedX_mem_univPI_span
  GroupIso.W6Cogen.den1_mem GroupIso.W6Cogen.subE00 GroupIso.W6Cogen.den2_mem
  GroupIso.W6Cogen.den3_mem GroupIso.W6Cogen.den_trace_mem GroupIso.W6Cogen.placedX_equiv
  GroupIso.W6Cogen.act_eq

-- `Cogen/W6/ChainEmb`: the placing maps and the embeddings of the chain injectives.
#assert_proved GroupIso.W6Cogen.ChainMapOK GroupIso.W6Cogen.exists_chainMap
  GroupIso.W6Cogen.univEmb_chain_proof

-- The odd-characteristic cogenerator, proved in full.
#assert_proved GroupIso.Classical.W5Cogen.univEmb_chain
  GroupIso.Classical.W5Cogen.oddModel_univ_alg GroupIso.Classical.W3Cogen.oddModel_of_fieldData
  GroupIso.Classical.W3Cogen.reprRed_oddModel_alg GroupIso.Classical.Alg.reprRed_cogenerator_odd

-- Step 1 in both characteristics rests only on the characteristic-two construction.
#assert_proved_modulo GroupIso.Classical.Alg.reprRed_cogenerator_alg
  [GroupIso.Classical.W3Cogen.twoModel_of_fieldData]

end GroupIso.Verification
