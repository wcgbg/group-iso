import GroupIso.ThreeTensor.TTI2.Deep.T.T3Step
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `FMaps`: `tensor:ordinary-field-maps` (`tensor:T3-proof`) with
`(tensor:T3-zero-rank)` and `(tensor:T3-covariance)`, and the uniqueness part of
`tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`), in
`GroupIso/ThreeTensor/TTI2/Deep/W17FMaps/`:

* `Uniq.lean`: compatible field-value systems (`CompSys`); two field quotients with annihilators of
  more than half the dimension have the same kernel (`ker_eq_of_large`); ring maps to a finite field
  with the same kernel differ by a Frobenius power (`exists_frob_of_ker`); two compatible systems
  differ by one common Frobenius power (`compSys_unique`, with `ThreeTensor.exists_int_crt`);
* `Rank.lean`: `(tensor:T3-zero-rank)` (`rank_of_compSys`, `zero_rank`), with `𝔽 = End_D(A₂)` a
  division ring and `dim A₂ = f a` (`endD_inv`, `fDeg_mul_aDim`);
* `Conj.lean`: conjugation of the triple algebras by a tensor solution (`passes_conj`,
  `compSys_conj`), `O'(h v) = β_h q O(v) q^{-1}` with `β_h ∈ 𝔽^×` (`op_cov`, `beta_facts`),
  transport of the tests (`passes_of_solution`) and `(tensor:T3-covariance)` (`covariance`);
* `Kap.lean`: a basis of `𝔽` (`bF`, `bm_li`, `span_bm`, `length_sbL_le`) and the list of the
  scalars `ε(𝔽^×)` from the images of the basis (`kapL`, `kap_spec`, `kapL_polyTime`);
* `Sys.lean`: the facts of `t3_field_maps` from a computed compatible system (`fieldMaps_spec`),
  and the algorithm `field_sys_alg` (the construction of
  `tensor:compatible-field-quotients`).

`W14T23.t3_field_maps` uses `W17FMaps.field_sys_alg`. `Verification/W18FMaps.lean` audits the full proof.
-/

namespace GroupIso.Verification

open GroupIso.W17FMaps in
#assert_proved bAlg_ext restrict_eq ker_eq_of_large exists_frob_of_ker exists_nat_of_addSubgroup
  compSys_unique rank_of_compSys irredD_of_tIn endD_inv fDeg_mul_aDim rank_opO zr_arith
  pairN_facts two_c zero_rank conj_le finrank_annKer_comp passes_conj compSys_conj opO_actC
  opO_comm conj_endD inv_mem_endD beta_facts op_cov passes_of_solution covariance fieldMaps_spec
  decMat_kapElt rank_pos_iff bm_li getD_bF span_bm length_sbL_le bm_mem kap_spec epsFlat_polyTime
  kapL_polyTime

-- `tensor:ordinary-field-maps`, reduced to the construction of the compatible embeddings.
#assert_proved_modulo GroupIso.W14T23.t3_field_maps [GroupIso.W17FMaps.field_sys_alg]

end GroupIso.Verification
