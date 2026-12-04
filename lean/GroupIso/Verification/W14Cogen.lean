import GroupIso.Classical.Alg.Cogen.W9.EnvAlg
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 14, key `Cogen`: the characteristic-two target model for shapes of
single-factor components (`family:combined-characteristic-two-action`, `family:representation-reduction`).

* `GroupIso.W13Cogen.blockEnvCover_alg` is proved (`Classical/Alg/Cogen/W14/`) from the remaining
  algorithmic sub-step `GroupIso.W14Cogen.factorEnvCover_alg`, the same computation when every
  component belongs to the block of one factor (nonempty, all factors of one index `a`). The shape
  is split into the blocks of the factors, which the augmentation ideal separates (`family:binary-images`, `W12Cogen.matSep_block`); the answers for the blocks (empty for a block of degree at
  most one) kill the fixed vectors and glue (`family:representation-reduction`, `W12Cogen.envCover0_glue`); they
  are summed by a repeated `sumOut`, whose encoding length is bounded polynomially
  (`W14Cogen.sumFold_polyTime`).
* Hence `W11Cogen.twoEnvCover_alg_same`, `W9Cogen.twoEnvCover_alg` and the characteristic-two
  cogenerator rest on `W14Cogen.factorEnvCover_alg` instead of `W13Cogen.blockEnvCover_alg`.
  No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W14Cogen in
-- `Cogen/W14/FoldSize`: the repeated direct sum in polynomial time.
#assert_proved VecB.getD MatB.getD len_vec_le len_mat_le vecB_inlL vecB_inrL matB_diagL
  len_diagL_le outB_emptyOut matB_getD_list OutB.sumOut cnt_sumOut size_le sum_cube_le sum_len_le
  dim_le_summ bnd_mono diag_le_m0 len_vecsL_le len_sumOut_le cnt_le_len outB_len sum_len_prefix
  sumFold_polyTime

open GroupIso.W14Cogen in
-- `Cogen/W14/FacAlg`: the answers for the blocks of the factors in polynomial time.
#assert_proved blockB_eq_blockT blockT_polyTime facInstT_polyTime shapeT_filter_blockB
  equivTuple_facInst facPair_polyTime facAns_polyTime allAns_polyTime

open GroupIso.W14Cogen in
-- `Cogen/W14/FacGlue`: gluing the blocks of the factors.
#assert_proved blockB_unique preB_succ filter_preB_block filter_preB_rest filter_preB_zero
  envCover0_emptyOut glue_step fold_facts blockEnvCover_of_factor

-- `blockEnvCover_alg` and its consumers, reduced to the components of one factor.
#assert_proved_modulo GroupIso.W13Cogen.blockEnvCover_alg [GroupIso.W14Cogen.factorEnvCover_alg]
#assert_proved_modulo GroupIso.W11Cogen.twoEnvCover_alg_same [GroupIso.W14Cogen.factorEnvCover_alg]
#assert_proved_modulo GroupIso.W9Cogen.twoEnvCover_alg [GroupIso.W14Cogen.factorEnvCover_alg]

end GroupIso.Verification
