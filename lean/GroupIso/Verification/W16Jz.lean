import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Jz
import GroupIso.ThreeTensor.TTI2.Deep.G7P.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `Jz`:

* `GroupIso.W15Alt.jz_presentation` (the controlled degree-`2` presentation of the comparisons
  inside `J(Z)`, from `tensor:affine-normalization`, statement of `tensor:affine-normalization`,
  construction `tensor:pairing-map-its-parameters`) is proved (`TTI2/Deep/W16Jz/`): the parameter space
  `𝒮 = ⊕_i B_i ⊗ V_i` with the invariant pairings `B_i = (V_j ⊗ V_ℓ)^D` as catalogue modules, the
  equivariant map `𝒥 : 𝒮 → Z`, `P = ker 𝒥`, and the lifts of the translations and points. The
  catalogue bounds come from Schur's lemma and Wedderburn's little theorem (the commutant of `D`
  on an argument is a finite field, `B_i` is one-dimensional over it, and the image of `H` on `B_i`
  has at most `|B_i|²` elements; `tensor:pairing-map-its-parameters`). No new cited axiom.
* Hence `GroupIso.W15Alt.jz_transporter` rests only on the cogenerator sub-step
  `GroupIso.W14Cogen.factorEnvCover_alg` (through `transport:degree-two-evaluation`), and
  `GroupIso.W14G7P.g7_alt_paper` on `pairing_alternatives` and `factorEnvCover_alg`.
-/

namespace GroupIso.Verification

-- `Deep/W15Alt/Steps`: the controlled presentation of the comparisons inside `J(Z)`.
#assert_proved GroupIso.W15Alt.jz_presentation

open GroupIso.W16Jz in
-- `Deep/W16Jz/Schur`: the invariant pairings are semilinear lines (Schur, Wedderburn).
#assert_proved range_top ker_bot inj_of_mem_comm isUnit_of_mem_comm mulRight_bijective
  finrank_pairSp_le card_range_le

open GroupIso.W16Jz in
-- `Deep/W16Jz/Lin`, `BRep`, `Equiv`, `Rep`: the instance, the action on `B_i`, the map `𝒥`.
#assert_proved range_colsOf solN_spec colsOf_kernel_inj mul_restrHom restrHom_unique
  bMat_inj range_bMat bMat_mul_rhoB decMat_bRep getD_flatMap_range jBasis_getD0 jBasis_getD1
  jBasis_getD2 jz_D_eq sIdx_cases jM_col0 jM_col1 jM_col2 comp0_eq comp1_eq comp2_eq jM_mul
  repOK_rhoJz L_rhoJz range_jM jM_liftJ Psp_jz Nsp_jz bRep_wf

open GroupIso.W16Jz in
-- `Deep/W16Jz/Valid`, `Cat`, `Facts`: validity, the catalogue, the transporter, the facts.
#assert_proved cocycleOK_jzCoc mem_trans_jz jz_validOver gen_mod gen_perm gen_inv jz_catalogue
  bInv_of dh_normal span_bB eB_eq_finrank eB_le card_rhoB

open GroupIso.W16Jz in
-- `Deep/W16Jz/Poly`, `Main`: polynomial time and the assembled statement.
#assert_proved jzInst_polyTime jzCat_polyTime jzPres_polyTime jz_correct jz_presentation_main

-- `Deep/W15Alt/Jz`, `Deep/G7P/Main`: the consumers.
#assert_proved_modulo GroupIso.W15Alt.jz_transporter [GroupIso.W14Cogen.factorEnvCover_alg]

#assert_proved_modulo GroupIso.W14G7P.g7_alt_paper
  [GroupIso.W15Alt.pairing_alternatives, GroupIso.W14Cogen.factorEnvCover_alg]

end GroupIso.Verification
