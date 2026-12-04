import GroupIso.MTC.Leaves.W7.SQPairPolyTime

/-!
# The semisimple step on a pair of factors exchanged by the involution

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`): `starq_pair`, from the
algorithm `pairAlg` (`SQPairAlg.lean`, `SQPairPolyTime.lean`) and the unit generators of
`struct:algebra` (`GroupIso.Cited.ron90_unitGenerators`, cited at `lem:semisimple-quotient`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves Turing.MultiTapeTM

/-- **The semisimple step on an exchanged pair of factors** (`lem:semisimple-quotient`). For an
instance `x` of the semisimple step and factors `j ≠ j'` with `τ(e_j) = e_{j'}`, one can in
polynomial time find a unit `w` with `τ(w) w = h̄` in the components `j, j'` (`(h_1, 1)`), and
compute units with identity components outside `{j, j'}` generating the unitary units with
identity components outside `{j, j'}`: the units `(a, φ(a⁻¹))` for generators `a` of
`S_1^×`, computed by `struct:algebra` (`OrbSpec x [j, j']`). -/
theorem starq_pair : ∃ alg : StarQInst × ℕ × ℕ → StarQOut,
    ComputableInPolyTime alg (encPair StarQInst.enc (encPair encUnary encUnary))
      StarQInst.encOut ∧
      ∀ x j j', x.Valid → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
        (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
        OrbSpec x [j, j'] (alg (x, j, j')) := by
  obtain ⟨ronU, hronP, hronS⟩ := Cited.ron90_unitGenerators
  exact ⟨pairAlg ronU, pairAlg_polyTime hronP,
    fun x j j' hx hj hj' hne hjj => pairAlg_spec hronS x j j' hx hj hj' hne hjj⟩

end GroupIso.W7MTC
