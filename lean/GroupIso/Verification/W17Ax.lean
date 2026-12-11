import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 17, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`, and
wave 16 the pure cubes of `SL_n(K)` in characteristic `2` and `3`.

Proved in Lean in wave 17, without any citation: the mixed products of `SL_n(K)` in characteristic
`3` over every finite field (`W17Ax.cubic_witness_linear_mixed_odd`, `cubic:mixed-powers`: the
contraction kernels of the symmetric and alternating summands) and in characteristic `2`
(`W17Ax.cubic_witness_linear_mixed_char2`, `cubic:mixed-powers`: the contraction kernel on the
alternating tensors), hence `SL_n(K)` in characteristic `2` and `3` for all positions
(`W17Ax.cubic_witness_linear_le3`). The contraction kernels are simple modulo a copy of the natural
module by root elements lowering natural and dual letters and by permutation matrices, without the
torus (`W17Ax.simpleA`, `W17Ax.simpleP`). The residual axiom's hypothesis `hlin` becomes
`F ≠ ClForm.linear` (weaker axiom; its name, its consumers and their statements are unchanged).
-/

namespace GroupIso.Verification

-- `W17Ax/LowerM.lean`: lowering by root elements on the mixed product.
#assert_proved GroupIso.W17Ax.nopM_mem GroupIso.W17Ax.nopM_apply GroupIso.W17Ax.nopM_van
  GroupIso.W17Ax.nopM_keep GroupIso.W17Ax.nopM_eval1 GroupIso.W17Ax.nopM_eval2
  GroupIso.W17Ax.nopM_eval3 GroupIso.W17Ax.nopM_eval23 GroupIso.W17Ax.nopM_evalcaa
  GroupIso.W17Ax.nopM_iso GroupIso.W17Ax.lowerM GroupIso.W17Ax.bm_apply
  GroupIso.W17Ax.actM_perm_bm GroupIso.W17Ax.eq_smul_bm GroupIso.W17Ax.exists_four_new
  GroupIso.W17Ax.bm_all

-- `W17Ax/SimpleA.lean`: the alternating half in every characteristic.
#assert_proved GroupIso.W17Ax.act3_tens GroupIso.W17Ax.bv_eq_tens GroupIso.W17Ax.nopM_tens
  GroupIso.W17Ax.bm_eq_tens GroupIso.W17Ax.nopM_add GroupIso.W17Ax.nopM_smul
  GroupIso.W17Ax.sum_smul_bv_apply GroupIso.W17Ax.sum_smul_bm_apply GroupIso.W17Ax.sum2_bm_apply
  GroupIso.W17Ax.sum2_bv_diag_apply GroupIso.W17Ax.mem_Alt GroupIso.W17Ax.slInv_Alt
  GroupIso.W17Ax.alt_eq_Tm GroupIso.W17Ax.slInv_KA GroupIso.W17Ax.slInv_AA GroupIso.W17Ax.KA_eq_Km
  GroupIso.W17Ax.AA_eq_Am GroupIso.W17Ax.bm_mem_KA GroupIso.W17Ax.diffA_eq
  GroupIso.W17Ax.diffA_mem GroupIso.W17Ax.genA GroupIso.W17Ax.simpleA

-- `W17Ax/SimpleP.lean`: the symmetric half without the torus (`2 ≠ 0`).
#assert_proved GroupIso.W17Ax.bm_mem_Kp GroupIso.W17Ax.bv_aab_eq GroupIso.W17Ax.uP_eq
  GroupIso.W17Ax.genP GroupIso.W17Ax.simpleP

-- `W17Ax/Odd.lean`: the mixed products of `SL_n(K)` in odd characteristic, every finite field.
#assert_proved GroupIso.W17Ax.witness_coords_any GroupIso.W17Ax.witness_cube_odd
  GroupIso.W17Ax.cubic_witness_linear_mixed_odd

-- `W17Ax/Char2.lean`: the mixed products of `SL_n(K)` in characteristic two.
#assert_proved GroupIso.W17Ax.phi2_act3 GroupIso.W17Ax.alt_le_Tp GroupIso.W17Ax.mem_Alt_of_Tp
  GroupIso.W17Ax.classify_m2 GroupIso.W17Ax.witness_m2 GroupIso.W17Ax.witness_cube_char2
  GroupIso.W17Ax.cubic_witness_linear_mixed_char2

-- `W17Ax/SLAll.lean`: `SL_n(K)` in characteristic two and three, all positions.
#assert_proved GroupIso.W17Ax.cubic_witness_linear_le3

-- The new cases use no cited axiom.
#assert_axioms GroupIso.W17Ax.cubic_witness_linear_le3 [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
