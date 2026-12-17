import GroupIso.Classical
import GroupIso.Classical.W23DV.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 23, key `DV`: axiom fidelity for `tensor:sp-cubic-cohomology` (`family:cohomology-cubic-pairing-quotients`). The derived-form axiom `Cited.djamentVespa10_sp_cubic_h1_finrank` bundled
[DV10, Cor 3.33] with the manuscript's own functor computation (display (tensor:sp-functor),
`tensor:sp-cubic-cohomology`). It is removed. What remains cited is

* `Cited.djamentVespa10_sp_h1_ext`: [DV10, Cor 3.33] literally (degree `1`, `F` a tensor product of
  Frobenius twists), in the functor category `KFun K (FinV K)` with `Ext1` defined as derivations
  modulo inner derivations (`W23DV/Defs.lean`).

Proved in Lean, with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`: the functor
computation the dimension bound from the injection used at `tensor:sp-cubic-cohomology` (`W23DV.tensor_sp_functor_le`,
`W23DV/Final.lean`), through the functor-category toolkit (`Ext.lean`: adjunctions, retracts,
slices; `Slice.lean`: slices on a product category, tests, the cover lemma), the reduction to nine
variables (`Sep.lean`: `extNine`, `tensor:sp-cubic-cohomology`), the vanishing of the non-involution slots
(`Idem.lean`: `coh_nonInv`, `tensor:sp-cubic-cohomology`), the move to the chosen slots and to a product
category (`Retract.lean`), the triple-singleton term (`Surv.lean`: `cob_triple`, `tensor:sp-cubic-cohomology`) and the pair terms (`Pair.lean`: `cob_pair`, `Apiece_one_inelig`, `tensor:sp-cubic-cohomology`). With `Cited.djamentVespa10_sp_h1_ext` this gives the dimension count and the
surjectivity in degree one (`W23DV/Group.lean`, `W23DV/Main.lean`).
-/

namespace GroupIso.Verification

-- `W23DV/Ext.lean`, `W23DV/Slice.lean`: `Ext¹` in functor categories.
#assert_proved GroupIso.W23DV.coh_endo GroupIso.W23DV.extAdj GroupIso.W23DV.cob_of_retract
  GroupIso.W23DV.cob_of_prod GroupIso.W23DV.extSrc GroupIso.W23DV.extTgt
  GroupIso.W23DV.slice_rel GroupIso.W23DV.slice_of_tests GroupIso.W23DV.hom_vanish_lin
  GroupIso.W23DV.cob_of_cover

-- `W23DV/Cat.lean`: the sum–diagonal adjunctions.
#assert_proved GroupIso.W23DV.diagSumAdj GroupIso.W23DV.sumDiagAdj GroupIso.W23DV.ptAdj

-- `W23DV/Sep.lean`, `W23DV/Idem.lean`: nine variables, slot decomposition.
#assert_proved GroupIso.W23DV.altSumBij GroupIso.W23DV.extNine GroupIso.W23DV.sum_push_proj
  GroupIso.W23DV.coh_nonInv GroupIso.W23DV.coh_inv

-- `W23DV/Retract.lean`, `W23DV/Surv.lean`, `W23DV/Pair.lean`: the survivors.
#assert_proved GroupIso.W23DV.coh_proj_zero GroupIso.W23DV.cob_of_restrE GroupIso.W23DV.iso3
  GroupIso.W23DV.hhom_cp GroupIso.W23DV.cob_cp GroupIso.W23DV.cob_triple
  GroupIso.W23DV.Apiece_rel GroupIso.W23DV.Apiece_one_inelig GroupIso.W23DV.cob_pair

-- `W23DV/Final.lean`: display (tensor:sp-functor), `tensor:sp-cubic-cohomology`.
#assert_proved GroupIso.W23DV.isoT GroupIso.W23DV.coh_of_Phi GroupIso.W23DV.Phi_inelig
  GroupIso.W23DV.eq_zero_of_Phi GroupIso.W23DV.tensor_sp_functor_le

-- `W23DV/Group.lean`, `W23DV/Main.lean`: the group side.
#assert_proved GroupIso.W23DV.evalCube_equivariant GroupIso.W23DV.evalOne_equivariant
  GroupIso.W23DV.finrank_h1_cube GroupIso.W23DV.finrank_h1_twist
  GroupIso.W23DV.finiteDimensional_h1 GroupIso.W23DV.finiteDimensional_ext_twist
  GroupIso.W23DV.sp_cubic_h1_finrank_le GroupIso.W23DV.sp_pairing_h1_surj_le

end GroupIso.Verification
