import GroupIso.MTC.Leaves.StarQDefs
import GroupIso.MTC.Leaves.W7.SQGluePolyTime
import GroupIso.MTC.Leaves.W7.SQFixed
import GroupIso.MTC.Leaves.W7.SQPair

/-!
# The semisimple step of `lem:semisimple-quotient`, in coordinates

`lem:semisimple-quotient`. After restriction of scalars and `struct:algebra`, the proof of
`lem:semisimple-quotient` works in `F/J ≅ ∏_j Mat(a_j, K_j)`, an algebra over `F_2` in explicit
coordinates, with the involution induced by `*`. This file states that computation as a
polynomial-time sub-algorithm on its own instance format (`StarQInst`, `StarQOut`, moved
unchanged to `StarQDefs.lean`):

* `starq_semisimple`: the algorithm of `lem:semisimple-quotient` exists. Proved modulo the fixed-factor
  case `W7MTC.starq_fixed` (`lem:semisimple-quotient`): the orbits of the involution on the factors
  (`MTC/Leaves/W7/SQTau.lean`, `lem:semisimple-quotient`), the exchanged pairs (`W7MTC.starq_pair`, from
  `GroupIso.Cited.ron90_unitGenerators`, `lem:semisimple-quotient`) and the combination of the orbits
  (`W7MTC.glueAlg`, `lem:semisimple-quotient`). `starq_fixed` is itself proved (wave 8, `MTC/Leaves/W8/`)
  from `W8MTC.form_isom` (isometries of `σ`-Hermitian forms over `F_{2^k}`, `lem:semisimple-quotient`), proved from `W8MTC.form_normal` and `W8MTC.normal_gens` (generators of the isometry
  groups of the normal forms, `lem:semisimple-quotient`). All proved.
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM


/-- **The semisimple step of `lem:semisimple-quotient`, in coordinates** (`lem:semisimple-quotient`).
For `∏_j Mat(a_j, K_j)` over `F_2` with an involution `τ` given by its values on spanning
elements, and a `τ`-symmetric unit `h̄`, one can in polynomial time find a unit `x̄` with
`τ(x̄) x̄ = h̄` or determine that none exists, and compute generators of the unitary group.

Proof (`W7MTC.glueAlg`): compute the orbit partner `π(j)` of each factor from `τ(e_j)`
(`lem:semisimple-quotient`); solve on the fixed factors with `W7MTC.starq_fixed` (`lem:semisimple-quotient`, proved
through `W8MTC.normal_gens`, `lem:semisimple-quotient`)
and on the exchanged pairs with `W7MTC.starq_pair` (`lem:semisimple-quotient`); combine the solutions
factor by factor and concatenate the generators (`lem:semisimple-quotient`). -/
theorem starq_semisimple : ∃ alg : StarQInst → StarQOut,
    ComputableInPolyTime alg StarQInst.enc StarQInst.encOut ∧
      ∀ x : StarQInst, x.Valid → x.Spec (alg x) := by
  obtain ⟨fA, hfP, hfS⟩ := W7MTC.starq_fixed
  obtain ⟨pA, hpP, hpS⟩ := W7MTC.starq_pair
  exact ⟨W7MTC.glueAlg fA pA, W7MTC.glueAlg_polyTime hfP hpP,
    fun x hx => W7MTC.glueAlg_spec hfS hpS hx⟩

end GroupIso.MTC.Leaves
