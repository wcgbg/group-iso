import GroupIso.Classical.CharTwo.OrthImage
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4, key `ImgR`: the twist hypothesis of `family:orthogonal-image`
(`family:orthogonal-image`).

* `P6bC2Img.orthogonal_sqTwistNoCommon` is proved (given the enveloping algebra `𝓑`), from
  `Cited.steinberg_eqTwist_disjoint`; hence `orthogonal_envFp` (the prime-field enveloping algebra,
  given `𝓑`) is proved.
* Helpers (`GroupIso/Classical/CharTwo/W4ImgR/`): inversion and composition of subquotient
  isomorphisms and the Jordan–Hölder step (`Subquot.lean`); base change of matrix representations,
  simplicity of base changes of rank-one rich steps and descent of isomorphisms
  (`BaseChange.lean`); the rank-one rich chains of `T` from the elements `r_{u,v}`, `s_{u,v}` of
  `𝓑` (`Chain.lean`); Frobenius transport and the assembly (`Twist.lean`).
* The block calculations `orthAlg_subset_envAlg_odd`, `orthAlg_subset_envAlg_even` were left
  stated, sorry, in wave 4; they are proved in wave 5 (`Verification/W5OrthImg.lean`).
-/

namespace GroupIso.Verification

-- `CharTwo/W4ImgR/Subquot`: subquotient isomorphisms and the Jordan–Hölder step.
#assert_proved GroupIso.W4ImgR.subquotIso_trans GroupIso.W4ImgR.subquotIso_symm
  GroupIso.W4ImgR.exists_chain_iso

-- `CharTwo/W4ImgR/BaseChange`: base change and descent.
#assert_proved GroupIso.W4ImgR.ιm GroupIso.W4ImgR.ιm_apply GroupIso.W4ImgR.ιm_single
  GroupIso.W4ImgR.bcSub GroupIso.W4ImgR.ιm_mem_bcSub GroupIso.W4ImgR.bcSub_mono
  GroupIso.W4ImgR.bcSub_bot GroupIso.W4ImgR.bcSub_top GroupIso.W4ImgR.bcEnd
  GroupIso.W4ImgR.sum_single_smul GroupIso.W4ImgR.bcEnd_ιm GroupIso.W4ImgR.eq_bcEnd
  GroupIso.W4ImgR.exists_decomp GroupIso.W4ImgR.decomp_eq_zero GroupIso.W4ImgR.mem_of_decomp_mem
  GroupIso.W4ImgR.ιm_mem_bcSub_iff GroupIso.W4ImgR.RankOneRich GroupIso.W4ImgR.RichChain
  GroupIso.W4ImgR.envAlg_inv GroupIso.W4ImgR.exists_functional
  GroupIso.W4ImgR.isSimpleSubquot_of_rich GroupIso.W4ImgR.ρ_eq_bcEnd GroupIso.W4ImgR.bcSub_inv
  GroupIso.W4ImgR.bcEnd_inv GroupIso.W4ImgR.bcSub_simple GroupIso.W4ImgR.subquotIso_descent
  GroupIso.W4ImgR.bc_triv GroupIso.W4ImgR.noCommon_of_richChains

-- `CharTwo/W4ImgR/Chain`: the rank-one rich chains of the orthogonal tensor square.
#assert_proved GroupIso.W4ImgR.exists_rep GroupIso.W4ImgR.mem_sym_of_perp_alt
  GroupIso.W4ImgR.rich_of_line GroupIso.W4ImgR.orthAlg_inv_omega GroupIso.W4ImgR.orthAlg_inv_alt
  GroupIso.W4ImgR.orthAlg_inv_sym GroupIso.W4ImgR.orthAlg_inv_symX
  GroupIso.W4ImgR.orthAlg_inv_ellKer GroupIso.W4ImgR.orthAlg_inv_kerfQ
  GroupIso.W4ImgR.orthAlg_inv_omPerp GroupIso.W4ImgR.oddChain GroupIso.W4ImgR.evenChain
  GroupIso.W4ImgR.oddChain_inv GroupIso.W4ImgR.evenChain_inv GroupIso.W4ImgR.oddChain_mono
  GroupIso.W4ImgR.evenChain_mono GroupIso.W4ImgR.rich_W_odd GroupIso.W4ImgR.rich_W_even
  GroupIso.W4ImgR.rich_H1_odd GroupIso.W4ImgR.exists_rep_symX GroupIso.W4ImgR.rich_H2_odd
  GroupIso.W4ImgR.rich_H1_even GroupIso.W4ImgR.rich_H2_even GroupIso.W4ImgR.richChain_sqRep

-- `CharTwo/W4ImgR/Twist`: Frobenius transport and the twist separation over the closure.
#assert_proved GroupIso.W4ImgR.twSub GroupIso.W4ImgR.mem_twSub GroupIso.W4ImgR.map_symm_map
  GroupIso.W4ImgR.map_map_symm GroupIso.W4ImgR.conjE GroupIso.W4ImgR.conjE_apply
  GroupIso.W4ImgR.conjE_mem GroupIso.W4ImgR.richChain_twist GroupIso.W4ImgR.clPairRep_eq_twist
  GroupIso.W4ImgR.matPairRep_ιm GroupIso.W4ImgR.orth_sqTwistNoCommon

-- `CharTwo/OrthImage`: the twist hypothesis and the prime-field enveloping algebra (given `𝓑`).
#assert_proved GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon
  GroupIso.Classical.orthogonal_envFp

end GroupIso.Verification
