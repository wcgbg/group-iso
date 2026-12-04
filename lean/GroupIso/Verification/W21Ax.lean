import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 21, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). The derived-form axiom `Cited.steinberg_cubic_witness_eqTwist_rest`
(one classical factor, three positions in one twist class, residual cases) encodes the manuscript's
own highest-weight construction. Waves 11–15 proved all four types in characteristic `p > 3`,
waves 16–17 `SL_n(K)`, wave 18 `Sp(J)`, wave 19 `SU(σ, H)` with `|K^σ| ≥ 4` in characteristic `2`
and `3`, and wave 20 `Ω(Q)` in characteristic `3`.

Proved in Lean in wave 21, without any citation: the cubes of `Ω(Q)` in characteristic `2`, over
every finite field (`W21Ax.cubic_witness_orthogonal_two`, `cubic:binary-pure-powers`: the witnesses are
the position summands `e V^{⊗3}` and `(1 - e) V^{⊗3}`, `e = (123) + (132)`). In a symplectic basis
of the polar form in which the quadratic form is standard with values zero off one class
(`W21Ax.exists_coordsQ2`), the filtration of the symplectic case (`W21Ax.witness_om2`) has the two
simple layers `K1 / A1` (`W21Ax.k1_simpleO`, the type `ω₁ + ω₂`) and `KA / AA`
(`W21Ax.alt_simpleO`, the type `ω₃`) also for `Ω`, proved by the Eichler root elements of `Ω`
(products of commutators of isometries, `W21Ax.gInv_of_omInv`), without weights. The residual
axiom's hypothesis `hom3` becomes `hom : ∀ Q, F ≠ ClForm.orthogonal Q` (weaker axiom; its name,
its consumers and their statements are unchanged): it now covers only `SU(σ, H)` over `F_4` and
`F_9`.
-/

namespace GroupIso.Verification

-- `W21Ax/Root.lean`: root elements of `Ω` in characteristic two and transport.
#assert_proved GroupIso.W21Ax.Qs_add GroupIso.W21Ax.isOq_xG GroupIso.W21Ax.isOq_xT
  GroupIso.W21Ax.comm_xT GroupIso.W21Ax.comm_xG GroupIso.W21Ax.gInv_of_omInv
  GroupIso.W21Ax.tw_ev_a GroupIso.W21Ax.tw_ev_c GroupIso.W21Ax.transport3

-- `W21Ax/Conc.lean`: concentration on three letters.
#assert_proved GroupIso.W21Ax.conc6S

-- `W21Ax/E1Gen.lean`, `W21Ax/E1Simple.lean`: the layer `K1 / A1` is simple for `Ω`.
#assert_proved GroupIso.W21Ax.hallD GroupIso.W21Ax.genXrelO GroupIso.W21Ax.genXO
  GroupIso.W21Ax.allPO GroupIso.W21Ax.genK1O GroupIso.W21Ax.distZ GroupIso.W21Ax.valsB
  GroupIso.W21Ax.relAll GroupIso.W21Ax.valsE GroupIso.W21Ax.ins_caseO GroupIso.W21Ax.conc_EO
  GroupIso.W21Ax.k1_simpleO

-- `W21Ax/AltOm.lean`: the layer `KA / AA` is simple for `Ω`.
#assert_proved GroupIso.W21Ax.hallDA GroupIso.W21Ax.Dv_memO GroupIso.W21Ax.genKAO
  GroupIso.W21Ax.ins_caseA GroupIso.W21Ax.alt_simpleO

-- `W21Ax/Coords2.lean`: standard coordinates of a quadratic form in characteristic two.
#assert_proved GroupIso.W21Ax.quad_unique GroupIso.W21Ax.exists_helper GroupIso.W21Ax.pairU
  GroupIso.W21Ax.exists_normalQ GroupIso.W21Ax.exists_coordsQ2

-- `W21Ax/Wit2.lean`, `W21Ax/OCube2.lean`: the witnesses and the cubes of `Ω(Q)`, `p = 2`.
#assert_proved GroupIso.W21Ax.half_E1Q GroupIso.W21Ax.half_altQ GroupIso.W21Ax.witness_om2
  GroupIso.W21Ax.exists_oG_untwist2 GroupIso.W21Ax.om_rep2
  GroupIso.W21Ax.cubic_witness_orthogonal_two

-- The new case uses no cited axiom.
#assert_axioms GroupIso.W21Ax.cubic_witness_orthogonal_two
  [propext, Classical.choice, Quot.sound]

-- The consumer keeps its statement; it rests on the (weakened) residual axiom.
#assert_proved GroupIso.W11Ax.cubic_witness_eqTwist GroupIso.W10Ax.cubic_witness
  GroupIso.W8Cubic.comp_detect_K

#assert_axioms GroupIso.W11Ax.cubic_witness_eqTwist
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
