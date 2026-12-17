import GroupIso.Classical.OddWhole.UnitaryGen
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2, key `UGen`: `family:unitary-coordinate-generators`
(`GroupIso.Classical.family_unitary_coordinate_generators`, `family:unitary-coordinate-generators`, proof of `family:unitary-coordinate-generators`), the
generation of `SU_n(K/K₀)` by the `SU_3` subgroups on coordinate triples. It is proved
(`Classical/OddWhole/UGen/*.lean`) without cited axioms: the core axioms only.
-/

namespace GroupIso.Verification

-- `UGen/Embed`: `3 × 3` matrices on three coordinates of `Fin n`.
#assert_proved GroupIso.Classical.P6UGen.eqv GroupIso.Classical.P6UGen.eqv_inl
  GroupIso.Classical.P6UGen.eqv_inr GroupIso.Classical.P6UGen.eqv_symm_e
  GroupIso.Classical.P6UGen.eqv_symm_out GroupIso.Classical.P6UGen.emb
  GroupIso.Classical.P6UGen.emb_apply_e GroupIso.Classical.P6UGen.emb_apply_out
  GroupIso.Classical.P6UGen.emb_mul GroupIso.Classical.P6UGen.emb_one
  GroupIso.Classical.P6UGen.emb_det GroupIso.Classical.P6UGen.emb_map
  GroupIso.Classical.P6UGen.emb_transpose GroupIso.Classical.P6UGen.emb_mulVec_e
  GroupIso.Classical.P6UGen.emb_mulVec_out GroupIso.Classical.P6UGen.emb_unitary

-- `UGen/Moves`: the norm and the trace (`family:unitary-coordinate-generators`), the moves on two and three coordinates
-- (`family:unitary-coordinate-generators`).
#assert_proved GroupIso.Classical.P6UGen.norm_onto GroupIso.Classical.P6UGen.exists_trace_one
  GroupIso.Classical.P6UGen.pairMat GroupIso.Classical.P6UGen.tripMat
  GroupIso.Classical.P6UGen.pairMat_unitary GroupIso.Classical.P6UGen.pairMat_det
  GroupIso.Classical.P6UGen.tripMat_unitary GroupIso.Classical.P6UGen.tripMat_det
  GroupIso.Classical.P6UGen.gens GroupIso.Classical.P6UGen.mem_suG_iff
  GroupIso.Classical.P6UGen.coe_inv_of_unitary GroupIso.Classical.P6UGen.blkSub
  GroupIso.Classical.P6UGen.mem_blkSub GroupIso.Classical.P6UGen.hermNorm
  GroupIso.Classical.P6UGen.hermNorm_mulVec GroupIso.Classical.P6UGen.blkSub_mulVec_out
  GroupIso.Classical.P6UGen.exists_gen_emb GroupIso.Classical.P6UGen.injective_three
  GroupIso.Classical.P6UGen.not_mem_range_three GroupIso.Classical.P6UGen.pair_move
  GroupIso.Classical.P6UGen.triple_move

-- `UGen/Gen`: the induction (`family:unitary-coordinate-generators`).
#assert_proved GroupIso.Classical.P6UGen.row_of_col GroupIso.Classical.P6UGen.exists_third
  GroupIso.Classical.P6UGen.exists_to_single GroupIso.Classical.P6UGen.blkSub_le_closure
  GroupIso.Classical.P6UGen.closure_gens_eq

-- The target.
#assert_proved GroupIso.Classical.family_unitary_coordinate_generators
#assert_axioms GroupIso.Classical.family_unitary_coordinate_generators
  [propext, Classical.choice, Quot.sound]

end GroupIso.Verification
