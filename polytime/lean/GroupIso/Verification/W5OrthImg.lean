import GroupIso.Classical.CharTwo.OrthImage
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 5, key `OrthImg`: the block calculations of `family:orthogonal-image`
(`family:orthogonal-image`).

* `orthAlg_subset_envAlg_odd` and `orthAlg_subset_envAlg_even` are proved, both from
  `W5OrthImg.orthAlg_subset_envAlg` (uniform in the parity of `m`). Hence
  `family_orthogonal_image` (`family:orthogonal-image`) is proved.
* Helpers (`GroupIso/Classical/CharTwo/W5OrthImg/`): the Siegel coefficient operators, their action
  on rank-one matrices, the seeds `L₄ = q(d)² r_{c cᵀ, c cᵀ}`, `L₂ = r + r + s_{c dᵀ, c dᵀ}`, and the
  generation lemmas `genR`, `genS` for a frame of three hyperbolic pairs (`Alg.lean`); the
  rank-one decomposition and the spanning set `1, s_{p,q}, r_{p,q}` of `𝓑`, and the abstract
  generation result `spans_le_of_moves` (`Decomp.lean`); coefficient extraction over an infinite
  field, the Siegel transformations of `Q_F` in the span of the finite group (as in
  `family:orthogonal-density`), the frame from the Witt index, and descent (`Field.lean`).
* Cited axioms of the block calculation: `steinberg_leviSquare_disjoint` and `taylor92_omega_two`
  (both through `family:orthogonal-density`). `headline` does not depend on these results.
-/

namespace GroupIso.Verification

-- The targets and `family:orthogonal-image`.
#assert_proved GroupIso.Classical.orthAlg_subset_envAlg_odd
  GroupIso.Classical.orthAlg_subset_envAlg_even GroupIso.Classical.family_orthogonal_image

-- `CharTwo/W5OrthImg/Alg`: Siegel coefficient operators and the generation lemmas.
#assert_proved GroupIso.W5OrthImg.bf GroupIso.W5OrthImg.qf GroupIso.W5OrthImg.lr
  GroupIso.W5OrthImg.lr_apply GroupIso.W5OrthImg.lr_add_left GroupIso.W5OrthImg.lr_add_right
  GroupIso.W5OrthImg.lr_vmv GroupIso.W5OrthImg.Emat GroupIso.W5OrthImg.Fmat GroupIso.W5OrthImg.Lop1
  GroupIso.W5OrthImg.Lop2 GroupIso.W5OrthImg.Lop3 GroupIso.W5OrthImg.Lop4 GroupIso.W5OrthImg.dot_J
  GroupIso.W5OrthImg.bf_symm GroupIso.W5OrthImg.bf_add_left GroupIso.W5OrthImg.bf_add_right
  GroupIso.W5OrthImg.bf_sub_right GroupIso.W5OrthImg.bf_smul_left GroupIso.W5OrthImg.bf_smul_right
  GroupIso.W5OrthImg.bf_zero_right GroupIso.W5OrthImg.bf_self GroupIso.W5OrthImg.pp_vmv
  GroupIso.W5OrthImg.pp_vmv_vmv GroupIso.W5OrthImg.pp_vmv_omega GroupIso.W5OrthImg.sqX_vmv
  GroupIso.W5OrthImg.pp_X_sqX GroupIso.W5OrthImg.qf_add GroupIso.W5OrthImg.qf_smul
  GroupIso.W5OrthImg.vmv_mem_sym GroupIso.W5OrthImg.Emat_mulVec GroupIso.W5OrthImg.Fmat_mulVec
  GroupIso.W5OrthImg.Lop1_vmv GroupIso.W5OrthImg.Lop2_vmv GroupIso.W5OrthImg.Lop4_vmv
  GroupIso.W5OrthImg.lr_vmv_vmv GroupIso.W5OrthImg.Lop4_eq GroupIso.W5OrthImg.Lop2_eq
  GroupIso.W5OrthImg.HypFrame GroupIso.W5OrthImg.Moves GroupIso.W5OrthImg.two_mat
  GroupIso.W5OrthImg.HypFrame.pi GroupIso.W5OrthImg.HypFrame.decomp GroupIso.W5OrthImg.HypFrame.pi_e
  GroupIso.W5OrthImg.HypFrame.pi_f GroupIso.W5OrthImg.qf_e₁f₁ GroupIso.W5OrthImg.qf_e₂f₂
  GroupIso.W5OrthImg.Cb GroupIso.W5OrthImg.Cb_apply GroupIso.W5OrthImg.Cs
  GroupIso.W5OrthImg.Cs_apply GroupIso.W5OrthImg.bilin_mem GroupIso.W5OrthImg.mem_of_vmv
  GroupIso.W5OrthImg.genR GroupIso.W5OrthImg.genS GroupIso.W5OrthImg.HypFrame.b_fe
  GroupIso.W5OrthImg.HypFrame.b_f₁e₁ GroupIso.W5OrthImg.HypFrame.b_f₂e₂
  GroupIso.W5OrthImg.HypFrame.b_e₁e GroupIso.W5OrthImg.HypFrame.b_f₁e
  GroupIso.W5OrthImg.HypFrame.b_e₁f GroupIso.W5OrthImg.HypFrame.b_f₁f
  GroupIso.W5OrthImg.HypFrame.b_e₂e GroupIso.W5OrthImg.HypFrame.b_f₂e
  GroupIso.W5OrthImg.HypFrame.b_e₂f GroupIso.W5OrthImg.HypFrame.b_f₂f
  GroupIso.W5OrthImg.HypFrame.b_e₂e₁ GroupIso.W5OrthImg.HypFrame.b_f₂e₁
  GroupIso.W5OrthImg.HypFrame.b_e₂f₁ GroupIso.W5OrthImg.HypFrame.b_f₂f₁
  GroupIso.W5OrthImg.HypFrame.b_ee GroupIso.W5OrthImg.HypFrame.b_ff
  GroupIso.W5OrthImg.HypFrame.b_e₁e₁ GroupIso.W5OrthImg.HypFrame.b_f₁f₁
  GroupIso.W5OrthImg.HypFrame.b_e₂e₂ GroupIso.W5OrthImg.HypFrame.b_f₂f₂

-- `CharTwo/W5OrthImg/Decomp`: the spanning set of `𝓑`.
#assert_proved GroupIso.W5OrthImg.gam0 GroupIso.W5OrthImg.omPerp GroupIso.W5OrthImg.mem_gam0
  GroupIso.W5OrthImg.mem_omPerp GroupIso.W5OrthImg.sSpan GroupIso.W5OrthImg.rSpan
  GroupIso.W5OrthImg.mem_span_rk GroupIso.W5OrthImg.sk_sqX GroupIso.W5OrthImg.sSpan_sqX
  GroupIso.W5OrthImg.ellKer_le_gam0 GroupIso.W5OrthImg.sqX_omPerp_mem
  GroupIso.W5OrthImg.mem_span_of_orthAlg GroupIso.W5OrthImg.rk_add_left
  GroupIso.W5OrthImg.rk_smul_left GroupIso.W5OrthImg.rk_add_right GroupIso.W5OrthImg.rk_smul_right
  GroupIso.W5OrthImg.rk_zero_left GroupIso.W5OrthImg.rk_zero_right GroupIso.W5OrthImg.sk_add_left
  GroupIso.W5OrthImg.sk_smul_left GroupIso.W5OrthImg.sk_add_right GroupIso.W5OrthImg.sk_smul_right
  GroupIso.W5OrthImg.preSub GroupIso.W5OrthImg.spans_le_of_moves

-- `CharTwo/W5OrthImg/Field`: the algebraic closure, the frame and descent.
#assert_proved GroupIso.W5OrthImg.coeffs_mem GroupIso.W5OrthImg.lr_siegel_expand
  GroupIso.W5OrthImg.pp_conj GroupIso.W5OrthImg.omegaMat_map GroupIso.W5OrthImg.sqX_map
  GroupIso.W5OrthImg.pp_map GroupIso.W5OrthImg.od_map GroupIso.W5OrthImg.vmv_map
  GroupIso.W5OrthImg.qf_map GroupIso.W5OrthImg.bf_map GroupIso.W5OrthImg.polar_quadF_eq
  GroupIso.W5OrthImg.quadF_eq GroupIso.W5OrthImg.siegel_mem_omegaEnvF
  GroupIso.W5OrthImg.omegaEnvF_sqX GroupIso.W5OrthImg.omegaEnvF_adj GroupIso.W5OrthImg.Lops_mem
  GroupIso.W5OrthImg.polar_self_two GroupIso.W5OrthImg.singular_partner
  GroupIso.W5OrthImg.exists_polar_one GroupIso.W5OrthImg.exists_ker_ne_zero
  GroupIso.W5OrthImg.hypFrame_exists GroupIso.W5OrthImg.HypFrame.mapF GroupIso.W5OrthImg.single_map
  GroupIso.W5OrthImg.bcE_rk GroupIso.W5OrthImg.bcE_sk GroupIso.W5OrthImg.bcE_sqRep
  GroupIso.W5OrthImg.mem_envAlg_of_bcE GroupIso.W5OrthImg.omPerp_map GroupIso.W5OrthImg.gam0_map
  GroupIso.W5OrthImg.orthAlg_subset_envAlg

end GroupIso.Verification
