import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 20, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`,
waves 16–17 `SL_n(K)`, wave 18 `Sp(J)` and wave 19 `SU(σ, H)` with `|K^σ| ≥ 4` in characteristic
`2` and `3`.

Proved in Lean in wave 20, without any citation: the cubes of `Ω(Q)` in characteristic `3`, over
every finite field (`W20Ax.cubic_witness_orthogonal_three`, `cubic:ternary-pure-powers`: the witnesses
are `Γ³V` and the image of `Λ³V`). The standard coordinates of wave 15 need only `2 ≠ 0`; the
position filtration of wave 18 applies over any letter type (`W20Ax.witness_om3`); the two simple
pieces are proved simple by root elements of `Ω` used as group elements (commutators with a
diagonal isometry, `W20Ax.pres_xR`, `W20Ax.pres_xZ`), without weights or Lie algebra:
the alternating tensors (`W20Ax.altO_simple`, the type `ω₃`) and the layer `KG / AG` of the
invariant tensors with zero diagonal, between the contraction `c₁₂` and the symmetrized insertion
of `V` (`W20Ax.gamO_simple`, the type `ω₁ + ω₂`). The residual axiom gains the hypothesis
`hom3 : ∀ Q, F = ClForm.orthogonal Q → p ≠ 3` (weaker axiom; its name, its consumers and their
statements are unchanged): it now covers `SU(σ, H)` over `F_4` and `F_9` and `Ω(Q)` in
characteristic `2`.
-/

namespace GroupIso.Verification

-- `W20Ax/Gen.lean`: lowering on a cube over a general letter type.
#assert_proved GroupIso.W20Ax.kr_eval0 GroupIso.W20Ax.kr_eval1 GroupIso.W20Ax.kr_eval2
  GroupIso.W20Ax.kr_eval3 GroupIso.W20Ax.kr_eval12 GroupIso.W20Ax.voff_kr GroupIso.W20Ax.voff2_kr
  GroupIso.W20Ax.voff2_nop GroupIso.W20Ax.kr_eq_of_vhas GroupIso.W20Ax.not_hasX_of3
  GroupIso.W20Ax.alt_eq_of_support GroupIso.W20Ax.sym_eq_of_support GroupIso.W20Ax.alt_inc_zero

-- `W20Ax/ORoot.lean`, `W20Ax/OConc.lean`: root elements of `Ω` and concentration.
#assert_proved GroupIso.W20Ax.pres_one_add GroupIso.W20Ax.pres_xR GroupIso.W20Ax.pres_xZ
  GroupIso.W20Ax.sum_xR GroupIso.W20Ax.sum_xZ_c GroupIso.W20Ax.xR_ev GroupIso.W20Ax.xZ_ev
  GroupIso.W20Ax.vhas_of3 GroupIso.W20Ax.conc6

-- `W20Ax/OAltGen.lean`, `W20Ax/OAlt.lean`: the alternating tensors are simple.
#assert_proved GroupIso.W20Ax.alt_le_of_basis GroupIso.W20Ax.aT_good GroupIso.W20Ax.aT_aniso
  GroupIso.W20Ax.aT_pair GroupIso.W20Ax.triple_cases GroupIso.W20Ax.aT_all
  GroupIso.W20Ax.noval_alt GroupIso.W20Ax.altO_simple

-- `W20Ax/OGamBase.lean`, `W20Ax/OGamMove.lean`, `W20Ax/OGamGen.lean`: generation of `KG`.
#assert_proved GroupIso.W20Ax.gam_decomp GroupIso.W20Ax.ref_zero GroupIso.W20Ax.sT_good
  GroupIso.W20Ax.sT_aniso GroupIso.W20Ax.sT_pairH GroupIso.W20Ax.sT_pairZ
  GroupIso.W20Ax.sT_pairSame GroupIso.W20Ax.triple_cases_rep GroupIso.W20Ax.sT_free
  GroupIso.W20Ax.oT_pairs GroupIso.W20Ax.decomp GroupIso.W20Ax.genG

-- `W20Ax/OGamIns.lean`, `W20Ax/OGam.lean`: the insertion case and the layer `KG / AG`.
#assert_proved GroupIso.W20Ax.ins_pairH GroupIso.W20Ax.ins_pairZ GroupIso.W20Ax.ins_rel
  GroupIso.W20Ax.ins_c12 GroupIso.W20Ax.ins_kappa GroupIso.W20Ax.ins_caseG
  GroupIso.W20Ax.insG_kr GroupIso.W20Ax.insG_mem GroupIso.W20Ax.insG_inj
  GroupIso.W20Ax.gamO_simple

-- `W20Ax/OWit3.lean`, `W20Ax/OCube3.lean`: the witnesses and the cubes of `Ω(Q)`, `p = 3`.
#assert_proved GroupIso.W20Ax.half_gam GroupIso.W20Ax.witness_om3
  GroupIso.W20Ax.cubic_witness_orthogonal_three

-- The new case uses no cited axiom.
#assert_axioms GroupIso.W20Ax.cubic_witness_orthogonal_three
  [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
