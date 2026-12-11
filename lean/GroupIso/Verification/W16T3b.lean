import GroupIso.ThreeTensor.TTI2.Deep.T.T3Step
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 16, key `T3b`: Step T3(b) of `tensor:algorithm` (`tensor:T3`), with
the injective case of `tensor:g7-field-value-exits` and `(transport:union)`
(`prelim:transporter-unions`), in `GroupIso/ThreeTensor/TTI2/Deep/W16T3b/` and `T/T3Step.lean`:

* `W16T3b/Inst.lean`, `W16T3b/InstPoly.lean`: the degree-2 comparison of a list of pairs
  `(uᵢ, C_{uᵢ}(T)) ↦ (wᵢ, C_{wᵢ}(T'))` (`instK`): validity (`validK`), transporter (`transK_iff`),
  polynomial time (`evalInstK_polyTime`);
* `W16T3b/Union.lean`: the union of the answers of a covering family (`unionOut_spec`,
  `unionOut_polyTime`);
* `W16T3b/Glue.lean`: a tensor is determined by its contractions at a basis
  (`eq_of_contr_basis`); the complete answer from candidate actions on `A₁` (`t3bOf_spec`,
  `t3bOf_polyTime`);
* `W16T3b/Frob.lean`, `W16T3b/Cands.lean`: Frobenius powers of listed matrices
  (`decMat_frobL`, `frobL_polyTime`), linear systems in listed matrices (`sys_iff`), and the
  candidate actions of the maps `ψ : z ↦ κ z^{p^j}` (`candsOf_spec`, `candsOf_polyTime`);
* `T/T3Step.lean`: `W14T23.t3b_step` and `W14T23.t3b_cands` are proved from the new algorithmic
  sub-step `W14T23.t3_field_maps` (`tensor:ordinary-field-maps`, `tensor:T3-proof`, with
  `(tensor:T3-zero-rank)` and `(tensor:T3-covariance)`).

No new cited axiom.
-/

namespace GroupIso.Verification

open GroupIso.W16T3b in
#assert_proved validK transK_iff vecK_eq_iff evalInstK_polyTime unionOut_spec unionOut_polyTime
  eq_of_contr_basis solution_of_pairs pairs_of_solution t3bOf_spec t3bOf_polyTime decMat_powL
  decMat_frobL powL_polyTime frobL_polyTime sys_iff candsOf_spec candsOf_polyTime

-- Step T3(b) and its candidate actions, reduced to the field-value maps.
#assert_proved_modulo GroupIso.W14T23.t3b_cands [GroupIso.W14T23.t3_field_maps]
#assert_proved_modulo GroupIso.W14T23.t3b_step [GroupIso.W14T23.t3_field_maps]

end GroupIso.Verification
