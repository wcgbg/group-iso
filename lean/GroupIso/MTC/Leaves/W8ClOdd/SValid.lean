import GroupIso.MTC.Leaves.StarQDefs

/-!
# Validity of the semisimple step in any characteristic

For `GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`): the computation of
`GroupIso.MTC.Leaves.starq_semisimple` in coordinates (`lem:semisimple-quotient`) does not depend on the
characteristic except on the fixed factors. `SValid` is `StarQInst.Valid` with `p = 2` replaced by
`p` prime; the orbit decomposition, the exchanged pairs and the combination of the orbits
(`MTC/Leaves/W7/`) are proved under `SValid`.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves

/-- **Validity of an instance of the semisimple step in coordinates, for any prime `p`**:
`StarQInst.Valid` with `p = 2` replaced by `p` prime. -/
def SValid (x : StarQInst) : Prop :=
  x.p.Prime ∧ x.fields.length = x.Q.t ∧ (∀ j, 1 ≤ x.Q.a j) ∧ (∀ j, (x.Q.field x.p j).Valid) ∧
    (∀ z : x.Target, ∃ c : Fin x.gens.length → ℕ, ∑ l, c l • x.decT (x.gens.getD l []) = z) ∧
    ∃ τ, x.InvOK τ ∧ IsUnit (x.decT x.h) ∧ τ (x.decT x.h) = x.decT x.h

/-- Validity in characteristic two implies `SValid`. -/
theorem SValid.of_valid {x : StarQInst} (hx : x.Valid) : SValid x :=
  ⟨by rw [hx.1]; exact Nat.prime_two, hx.2⟩

end GroupIso.W8ClOdd
