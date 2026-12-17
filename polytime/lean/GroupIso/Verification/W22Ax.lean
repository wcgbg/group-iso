import GroupIso.ThreeTensor
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 22, key `Ax`: axiom fidelity for `cubic:detection` (`cubic:socle-witness`, `cubic:detection`, `cubic:finite-restriction`). Until wave 21 the derived-form axiom
`Cited.steinberg_cubic_witness_eqTwist_rest` covered the cubic products of `SU(σ, H)` over `F_4` and
`F_9` and encoded the manuscript's own highest-weight construction (`cubic:detection`).

Proved in Lean in wave 22, without any citation, for the special unitary groups over every finite
field (in standard coordinates of the Hermitian form, `W22Ax.exists_std`, and transported to
`SU(σ, H^{[b]})`, `W22Ax.free_pure`, `W22Ax.free_mixed`), by root elements of `SU` (long, short
and through the anisotropic letter) and a torus element, without weights:

* the alternating tensors `Λ³V` are simple (`W22Ax.alt_simple`, the type `ω₃`);
* `E1` is simple in characteristic two (`W22Ax.e1_simple`, the type `ω₁ + ω₂`);
* `GamP3` is simple in characteristic three (`W22Ax.gam_simple`, the type `ω₁ + ω₂`);
* `KA / AA` of `V ⊗ V ⊗ V^*` is simple (`W22Ax.ka_simple`, the type `ω₂ + ω_{n-1}`);
* hence the cubes of `SU(σ, H)` in characteristic two, in particular over `F_4`
  (`W22Ax.cubic_witness_unitary_two`), from the filtrations of the type-`A` cubes with these
  simplicity statements (`W22Ax.cubic_witness_unitary_std`; the lemmas of `W19Ax/LowCoords.lean`
  now take the simplicity of the layers as hypotheses).

Over `F_9` the remaining input is the restriction to `SU_n(3)` of the simple layer `Kp / Ap` (the
type `2ω₁ + ω_{n-1}` of the symmetric half of `V ⊗ V ⊗ V^*`), Steinberg's restriction theorem, now
the narrower derived-form axiom `Cited.steinberg_su_mixed_restrict`
(`W22Ax.cubic_witness_unitary_three`); the old axiom is removed.
-/

namespace GroupIso.Verification

#assert_proved GroupIso.W22Ax.ug_xL GroupIso.W22Ax.ug_xS GroupIso.W22Ax.ug_xZ
  GroupIso.W22Ax.exists_fresh GroupIso.W22Ax.lower3 GroupIso.W22Ax.conc_alt
  GroupIso.W22Ax.alt_simple GroupIso.W22Ax.exists_std GroupIso.W22Ax.transport
  GroupIso.W22Ax.lam3_eq_alt GroupIso.W22Ax.lam2_eq_alt GroupIso.W22Ax.inv_transpose_eq
  GroupIso.W22Ax.ug_tor GroupIso.W22Ax.lower3M GroupIso.W22Ax.concAM GroupIso.W22Ax.conc_mixed
  GroupIso.W22Ax.gen_allM GroupIso.W22Ax.delta_all GroupIso.W22Ax.genKA
  GroupIso.W22Ax.const_all GroupIso.W22Ax.ka_simple GroupIso.W22Ax.e1_eq_zp
  GroupIso.W22Ax.conc_e1 GroupIso.W22Ax.gen_W GroupIso.W22Ax.gen_allE GroupIso.W22Ax.e1_simple
  GroupIso.W22Ax.conc_gam GroupIso.W22Ax.gen_allS GroupIso.W22Ax.gam_simple
  GroupIso.W22Ax.free_pure GroupIso.W22Ax.free_mixed GroupIso.W22Ax.cubic_witness_unitary_std
  GroupIso.W22Ax.stdSimp_two GroupIso.W22Ax.cubic_witness_unitary_two
  GroupIso.W22Ax.stdSimp_three GroupIso.W22Ax.cubic_witness_unitary_three
  GroupIso.W11Ax.cubic_witness_eqTwist

#assert_axioms GroupIso.W22Ax.cubic_witness_unitary_two [propext, Classical.choice, Quot.sound]

#assert_axioms GroupIso.W22Ax.cubic_witness_unitary_three
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.steinberg_su_mixed_restrict]

end GroupIso.Verification
