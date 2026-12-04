import GroupIso.ThreeTensor.TTI2.Assembly
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 13, key `Cover`: the sub-step `GroupIso.W11Deep.g6_cover` of
`tensor:algorithm` (`tensor:pairing-map-its-parameters`: the selected classical product `D` of
`thm:large-component`(3) for the joint action is the image of the cover of a valid explicit central
product of classical groups in the stable range, acting on each argument as a natural or dual
module of one factor through an additive isomorphism) is proved
(`GroupIso/ThreeTensor/TTI2/Deep/G6/W13Cover/`), hence so are `g6_cubic` and `g6_solvable`:

* `Local.lean`: the block lemmas of `TTI2/Deep/G5/Faithful.lean` with `0 < dim V_k` in place of
  `¬ ZeroN`;
* `Abstract.lean`: uniqueness of the large local component across two runs of
  `thm:large-component` (`match_core`, `matrix:local-structural-input-its-construction`), irreducibility of a local classical
  component with one copy (`local_irred`), and the classical constituent of the joint block
  (`classical_transfer`);
* `Joint.lean`, `Block.lean`: the arguments as blocks of the joint action, and a primitive
  argument is a single block of the joint flag (`one_block`);
* `Arg.lean`: `D̂` acts irreducibly and nontrivially on each argument (`arg_D`);
* `Cover.lean`: one natural or dual module per argument (`arg_nat`) and the explicit central
  product (`cover_main`).

The threshold constant `W9Deep.lcC1` is now at least `c₀ = W9Deep.lcC0` and `68` (`tensor:the-group-reductions`,
"`C_*` fixed sufficiently large"); no cited axiom is added.
-/

namespace GroupIso.Verification

open GroupIso.W13Cover in
-- `G6/W13Cover/`: supporting lemmas.
#assert_proved len_one' blocks_spec' blocks_one' blockIdx_eq' t_eq_one' L_zero' U_zero'
  dim_zero' t_pos' locK_spec' qs_range match_core lift0_comm blockKer_bot_top
  mem_blockKer_bot_top lift0_bijective local_irred finrank_sup_range classical_transfer
  mv_jMatZ_col sum_embed jMatZ_mulVec_embed ιK_injective rhoJ_embed rhoU_congr psiJ_eq psiJ_embed
  U_inv U_irr glin_map_eq centralQuotCard_le_card exists_not_mem_of_centralQuotCard one_block
  local_data dk_pos_of_large arg_D arg_nat cover_main

-- The target and the sub-steps proved from it.
#assert_proved GroupIso.W11Deep.g6_cover GroupIso.W11Deep.g6_cubic GroupIso.W11Deep.g6_solvable

end GroupIso.Verification
