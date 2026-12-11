import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Core
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `Paired`: the bad-tuple family of the patterns with at least two
paired pairs of `tensor:affine-reduction`, with the projected operators of
`tensor:projected-pairing-contractions` (`tensor:removing-pairing-terms-from-marked-contractions`), in
`GroupIso/ThreeTensor/TTI2/Deep/W19Paired/`, and the reduction of `W18Paired.paired_core`:

* `W19Paired/ObsMath.lean`: the projected observations `P_v X P_v N₀` modulo the relations
  `𝕂 P_v N₀` (`RelP`, `MapP`, `FixP`): the action on the relations (`act_rel`, `relP_act`), the
  maps from a source form a coset of the stabilizer (`mapP_coset`, `mapP_closed`), exact matches
  after a shift by `c ∈ 𝕂` (`obs_shift`, `exact_relP`, `relP_exact`), and the covariance of the
  observations under a solution with pairing translations (`sol_relP`, `tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`);
* `W19Paired/Coord.lean`, `W19Paired/Inst.lean`: the module of six copies of
  `V_i^* ⊕ (V_j ⊗ V_l)`, the listed projected observations (`opBLc_mul`, `obsP_dec`), the exact
  degree-2 comparisons (`validP`, `transP_iff`);
* `W19Paired/Cos.lean`, `W19Paired/CosSpec.lean`: the union over the scalar triples
  (`transport:union`) for each candidate image, the candidate cosets and their count
  (`cosP_len`), their correctness and their group (`cosP_spec`);
* `W19Paired/Bad.lean`, `W19Paired/BadOk.lean`, `W19Paired/Poly.lean`: the zero triple passes
  (`tPassP_zero`), the bad-tuple family `badM` with its charge (`badI_ok`, given the progress of
  the children) and its polynomial time (`badM_polyTime`);
* `W19Paired/Glue.lean`: the dispatch by the projected tuple test (`pairedCore_ok`,
  `pairedCore_polyTime`);
* `W19Paired.paired_bad` is proved modulo the elementary sub-step `W19Paired.paired_natSmall`
  (`tensor:g7-centralizer-progress` with `tensor:field-quotient-alternative`(ii) for the projected
  operators), and `W18Paired.paired_core` modulo `W19Paired.paired_natSmall` and the algorithmic
  sub-step `W19Paired.paired_noFail` (the inputs without a failing triple in the Lean tuple test:
  the field-value maps, and the mixed general-linear pattern, where the Lean tuple test is
  vacuous); both rest also on `W11Cogen.twoEnvCover_alg_same` through
  `Deg2.transport_degree_two_evaluation`, on which `headline` already depends.

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W19Paired in
#assert_proved relP_zero relP_add relP_neg relP_sub actV_mul actV_inv pv_idem act_rel relP_act
  mapP_coset mapP_closed obs_shift exact_relP relP_exact sol_relP

open GroupIso.W19Paired in
#assert_proved vec6_ext mkA_mulVec mtA_mulVec tl3_mulVec mkA_v6 mtA_v6 tl3_v6 instP_D length_obsP
  decMat_matMulP_rect dTri_triK opBLc_mul obsP_dec psp_nil wf_x6 validP transP_iff

open GroupIso.W19Paired in
#assert_proved length_pairsI length_triplesP cosP_len triplesP_complete mem_kTri csK_mem_kAll
  rho_invT jl_inv jj_inv obsD_eq opBLc_nil exact_mapP mapP_exact sol_mapP cosP_spec

open GroupIso.W19Paired in
#assert_proved tPassP_zero exists_move_dual needT_le' badM_eq exists_other_pair dims_eq min3_eq
  badI_ok instP_eq x6_eq toList_eq_elim opBLc_polyTime' obsP_polyTime' x6_polyTime' d6_polyTime
  instPT_polyTime evalP_polyTime kTri_polyTime uniP_polyTime ansP_polyTime cosP_polyTime
  failP_polyTime badM_polyTime altExt_ok' pairedCore_polyTime pairedCore_ok

-- The bad-tuple family of the patterns with at least two pairs, modulo the progress of the
-- children; and the patterns with at least two pairs outside the explicitly tested domain,
-- modulo that progress and the inputs without a failing triple.
-- The degree-2 comparisons use `Deg2.transport_degree_two_evaluation`, which rests on the §6
-- sub-step `W11Cogen.twoEnvCover_alg_same` (key Cogen), as in `Verification/W18Bal.lean`.
#assert_proved_modulo GroupIso.W19Paired.paired_bad
  [GroupIso.W19Paired.paired_natSmall, GroupIso.W11Cogen.twoEnvCover_alg_same]
#assert_proved_modulo GroupIso.W18Paired.paired_core
  [GroupIso.W19Paired.paired_natSmall, GroupIso.W19Paired.paired_noFail,
    GroupIso.W11Cogen.twoEnvCover_alg_same]

end GroupIso.Verification
