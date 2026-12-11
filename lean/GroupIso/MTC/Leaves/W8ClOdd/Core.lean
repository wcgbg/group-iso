import GroupIso.MTC.Leaves.W8ClOdd.FixedOdd
import GroupIso.MTC.Leaves.W7.SQPair

/-!
# The semisimple step in coordinates over an odd prime field

For `GroupIso.W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`): the computation in
`F/J ≅ ∏_j Mat(a_j, K_j)` with its involution, in odd characteristic, from its orbits (`lem:semisimple-quotient`): "Exchanged factors are handled as before" (`linear:represented-algebra-outputs`).

* `starq_pair_g`: the exchanged pairs in any characteristic (`W7MTC.pairAlg`, from
  `GroupIso.Cited.ron90_unitGenerators`, `lem:semisimple-quotient`).
* `oddCore`: the combination of the orbits (`W7MTC.glueAlg`) with the fixed factors solved by
  `starq_fixed_odd`.
* `oddCore_spec`: correctness on an instance padded with a budget of at least `|K_j|^{a_j}` for
  every factor.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves GroupIso.W7MTC Turing.MultiTapeTM

/-- **The semisimple step on an exchanged pair of factors, in any characteristic** (`lem:semisimple-quotient`, `linear:represented-algebra-outputs`): `W7MTC.starq_pair` under `SValid`. -/
theorem starq_pair_g : ∃ alg : StarQInst × ℕ × ℕ → StarQOut,
    ComputableInPolyTime alg (encPair StarQInst.enc (encPair encUnary encUnary))
      StarQInst.encOut ∧
      ∀ x j j', SValid x → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
        (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
        OrbSpec x [j, j'] (alg (x, j, j')) := by
  obtain ⟨ronU, hronP, hronS⟩ := Cited.ron90_unitGenerators
  exact ⟨pairAlg ronU, pairAlg_polyTime hronP,
    fun x j j' hx hj hj' hne hjj => pairAlg_spec_g hronS x j j' hx hj hj' hne hjj⟩

/-- The semisimple step in coordinates in odd characteristic: the orbits of the involution, with
`fA` on the fixed factors and `pA` on the exchanged pairs. -/
def oddCore (fA : StarQInst × ℕ → StarQOut) (pA : StarQInst × ℕ × ℕ → StarQOut) :
    StarQInst → StarQOut :=
  glueAlg fA pA

theorem oddCore_polyTime {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
    (hfA : ComputableInPolyTime fA (encPair StarQInst.enc encUnary) StarQInst.encOut)
    (hpA : ComputableInPolyTime pA (encPair StarQInst.enc (encPair encUnary encUnary))
      StarQInst.encOut) :
    ComputableInPolyTime (oddCore fA pA) StarQInst.enc StarQInst.encOut :=
  glueAlg_polyTime hfA hpA

/-- **Correctness of the semisimple step in coordinates in odd characteristic**, on an instance
padded with a budget `b` of at least `|K_j|^{a_j}` for every factor `j`. -/
theorem oddCore_spec {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
    (hfS : ∀ x j, SValid x → x.p ≠ 2 → ∀ hj : j < x.Q.t,
      x.p ^ (x.Q.a ⟨j, hj⟩ * (x.Q.field x.p ⟨j, hj⟩).deg) ≤ x.gens.length →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) →
      OrbSpec x [j] (fA (x, j)))
    (hpS : ∀ x j j', SValid x → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
      (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
      OrbSpec x [j, j'] (pA (x, j, j')))
    {y : StarQInst} (hy : SValid y) (hp2 : y.p ≠ 2) (hlen : y.stars.length ≤ y.gens.length)
    {b : ℕ} (hb : ∀ j : Fin y.Q.t, y.p ^ (y.Q.a j * (y.Q.field y.p j).deg) ≤ b) :
    y.Spec (oddCore fA pA (padQ y b)) := by
  have hz := svalid_padQ (b := b) hlen hy
  refine spec_of_padQ (b := b) hlen ?_
  refine glueAlg_spec_g (fun j hj h => hfS _ j hz hp2 hj ?_ h)
    (fun j j' hj hj' hne h => hpS _ j j' hz hj hj' hne h) hz
  rw [length_padQ_gens]
  exact (hb ⟨j, hj⟩).trans (Nat.le_add_left _ _)

end GroupIso.W8ClOdd
