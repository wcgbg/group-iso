import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 19, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`,
waves 16–17 `SL_n(K)` and wave 18 `Sp(J)` in characteristic `2` and `3`.

Proved in Lean in wave 19, without any citation: the cubes of `SU(σ, H)` in characteristic `2` and
`3` when the fixed field `K₀ = K^σ` has at least four elements (`W19Ax.cubic_witness_unitary_low`,
`cubic:detection` with the normalization of `cubic:finite-restriction`). For a square-zero `N` the action of
`1 + t N` on the cube is `1 + t s₁ + t² s₂ + t³ s₃`; three distinct nonzero `t ∈ K₀` determine
`s₁, s₂, s₃` (`W19Ax.mem_of_three`, `W19Ax.pres_root_all`), so the root elements of `SU` give
those of `SL_n(K)` with all scalars of `K` (`W19Ax.pres_qa`, `W19Ax.levi_mem`, `W19Ax.z_mem`),
and `SU` and `SL_n(K)` have the same invariant subspaces on the normalized cube
(`W19Ax.sl_pres_of_su_fix`). The witnesses for `SL_n(K)` in characteristic `2` and `3` are restated
for such groups (`W19Ax.filt3_of_coords'`, `W19Ax.filt2_of_coords'`, `W19Ax.witness_coords_any'`,
`W19Ax.witness_mixed2'`). The residual axiom gains the hypothesis
`hsu : ∀ σ H, F = ClForm.unitary σ H → Nat.card K^σ ≤ 3` (weaker axiom; its name, its consumers
and their statements are unchanged): it now covers `SU(σ, H)` over `F_4` and `F_9` and `Ω(Q)` in
characteristic `2` and `3`.
-/

namespace GroupIso.Verification

-- `W19Ax/USpanLow.lean`: invariant subspaces of `SU` and `SL_n(K)` on the cube, `|K₀| ≥ 4`.
#assert_proved GroupIso.W19Ax.mem_of_three GroupIso.W19Ax.mem_presMon GroupIso.W19Ax.pres_root_all
  GroupIso.W19Ax.comm_one_add GroupIso.W19Ax.one_sub_mul_cancel GroupIso.W19Ax.conj_one_add
  GroupIso.W19Ax.qa_mul GroupIso.W19Ax.one_sub_qa GroupIso.W19Ax.pres_qa GroupIso.W19Ax.levi_mem
  GroupIso.W19Ax.su_mem GroupIso.W19Ax.conj_mem GroupIso.W19Ax.z_mem
  GroupIso.W19Ax.sl_pres_of_su_fix

-- `W19Ax/LowCoords.lean`: witnesses in coordinates for groups with the invariant subspaces of
-- `SL_n(K)`, characteristic two and three.
#assert_proved GroupIso.W19Ax.simp_comap3' GroupIso.W19Ax.filt3_of_coords'
  GroupIso.W19Ax.filt2_of_coords' GroupIso.W19Ax.witness_coords_any'
  GroupIso.W19Ax.witness_mixed2'

-- `W19Ax/UCubeLow.lean`: cubes of `SU(σ, H)` in characteristic two and three, `|K₀| ≥ 4`.
#assert_proved GroupIso.W19Ax.exists_uCoords_le3 GroupIso.W19Ax.fix3_of_card
  GroupIso.W19Ax.witness_of_slots_low GroupIso.W19Ax.cubic_witness_unitary_low

-- The new case uses no cited axiom.
#assert_axioms GroupIso.W19Ax.cubic_witness_unitary_low [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
