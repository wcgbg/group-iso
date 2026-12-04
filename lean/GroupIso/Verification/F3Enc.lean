import GroupIso.F3Enc.Deg1Fq
import GroupIso.F3Enc.EncSLP
import GroupIso.F3Enc.SymEncSLP
import GroupIso.Verification.Audit

/-! Axiom audit for faithfulness wave 3, key `Enc`.

* `GroupIso.MTC.thm_deg1_symEnc` (**`thm:deg1`**, `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q`, `q = p^f` with
  `f ≥ 1` (in particular a proper prime power), for groups in the original encoding of
  `prelim:group-encoding` with a possibly nontrivial additive kernel `A = ker π`
  (`QTMTSymInst.ValidFq 1`, `GroupIso/F3Enc/ResDefs.lean`). Proved from
  `GroupIso.MTC.thm_deg1_symEnc_prime` by restriction of scalars (`GroupIso/F3Enc/*.lean`).
* The steps: the restricted instance is valid (`F3Enc.resI_valid`) and its answers answer the
  original instance (`F3Enc.resI_spec`, through `F3Enc.trans_eq`); the restriction is
  polynomial-time (`F3Enc.resI_polyTime`); the mathematics of the coordinate map
  (`F3Enc.phi_inj`, `F3Enc.factor_intertwine`, `F3Enc.actN_shape`, `F3Enc.PhiL_mulVec`,
  `F3Enc.spanVecs_resSpan`).

* The output convention of `prelim:group-encoding` (straight-line programs in `𝒮` for all returned
  elements) for answers in the original encoding with matrix and permutation coordinates
  (`a = 0`): `GroupIso.Deg2.thm_deg2_enc_slp` (**`thm:deg2`**) and `GroupIso.MTC.thm_deg1_enc_slp`
  (**`thm:deg1`**), from the generic `GroupIso.F3Enc.enc_slp_of_perm_Fp` /
  `enc_slp_of_perm_Fq` (`GroupIso/F3Enc/EncSLP.lean`): a program for the image under the faithful
  permutation representation computes the element (`F3Enc.encSLP_of_permSLP`).

* The same output convention for answers in the original encoding with a possibly nontrivial
  additive kernel (`QTMTSymInst`, any `a`): `GroupIso.Deg2.thm_deg2_symEnc_slp` (**`thm:deg2`**),
  `GroupIso.MTC.thm_deg1_symEnc_prime_slp` and `GroupIso.MTC.thm_deg1_symEnc_slp`
  (**`thm:deg1`** over `F_p` and over `F_q`), from the generic `GroupIso.F3Enc.sym_slp_of_perm_Fp`
  (`GroupIso/F3Enc/SymEncSLP.lean`). The programs are built along the reduction `F2Enc.symAlg`
  (`F3Enc.symSLP`): the presentation lifts, relators and corrections, the kernel basis with
  conjugation tags (`F3Enc.kerBW`, equal to `F2Enc.kerB` after forgetting the tags), products of
  basis elements and the membership programs of the lifts. `F3Enc.symSLP_spec` holds for every
  instance (it uses only the group laws of the encoding scheme).

No new cited axioms. `GroupIso.headline` does not depend on these declarations. -/

namespace GroupIso.Verification

-- The target.
#assert_proved GroupIso.MTC.thm_deg1_symEnc

-- The steps.
#assert_proved GroupIso.F3Enc.resI_valid GroupIso.F3Enc.resI_spec GroupIso.F3Enc.resI_polyTime
  GroupIso.F3Enc.trans_eq GroupIso.F3Enc.cocycle_res GroupIso.F3Enc.rep_unique
  GroupIso.F3Enc.phi_inj GroupIso.F3Enc.factor_intertwine GroupIso.F3Enc.comp_intertwine
  GroupIso.F3Enc.actN_shape GroupIso.F3Enc.PhiL_mulVec GroupIso.F3Enc.PhiL_injective
  GroupIso.F3Enc.spanVecs_resSpan GroupIso.F3Enc.decVec_resVec GroupIso.F3Enc.resB_polyTime

-- Straight-line programs for answers in the original encoding (`a = 0`).
#assert_proved GroupIso.Deg2.thm_deg2_enc_slp GroupIso.MTC.thm_deg1_enc_slp
  GroupIso.F3Enc.enc_slp_of_perm_Fp GroupIso.F3Enc.enc_slp_of_perm_Fq
  GroupIso.F3Enc.encSLP_of_permSLP GroupIso.F3Enc.encSLPSpec_of_trans

-- Straight-line programs for answers in the original encoding with an additive kernel.
#assert_proved GroupIso.Deg2.thm_deg2_symEnc_slp GroupIso.MTC.thm_deg1_symEnc_prime_slp
  GroupIso.MTC.thm_deg1_symEnc_slp GroupIso.F3Enc.sym_slp_of_perm_Fp
  GroupIso.F3Enc.symSLP_spec GroupIso.F3Enc.symSLP_polyTime
  GroupIso.F3Enc.kerBW_fst GroupIso.F3Enc.kerBW_conj GroupIso.F3Enc.kerBW_polyTime
  GroupIso.F3Enc.cmp_prodP GroupIso.F3Enc.cmp_composeP GroupIso.F3Enc.cmp_sanitize
  GroupIso.F3Enc.cmp_invP GroupIso.F3Enc.cmp_headP

end GroupIso.Verification
