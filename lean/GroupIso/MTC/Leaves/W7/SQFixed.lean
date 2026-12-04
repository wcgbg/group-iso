import GroupIso.MTC.Leaves.W7.SQOrbit
import GroupIso.MTC.Leaves.W8.SQFixedSpec
import GroupIso.MTC.Leaves.W8.SQFixedPolyTime

/-!
# The semisimple step on a factor fixed by the involution

For `GroupIso.MTC.Leaves.starq_semisimple`: the case of a simple factor `S = Mat(r, K)` mapped to
itself by the involution (`lem:semisimple-quotient`). Stated on the instance `x` together with the
index `j` of the factor, with `OrbSpec x [j]` as specification.

* `starq_fixed`: proved (wave 8) from the algorithm `W8MTC.fixedAlg` (`MTC/Leaves/W8/`): the
  involution `σ` of the center and the matrix `D` with `Y^* = D⁻¹ Y^{σt} D`, `D^{σt} = D`
  (`lem:semisimple-quotient`, `W8MTC.dL_spec`), and the reduction of both tasks to the forms `D` and
  `D h_S` (`lem:semisimple-quotient`, `W8MTC.fixedAlg_spec`), and `W8MTC.form_isom` (isometries and
  isometry groups of `σ`-Hermitian forms over `F_{2^k}`, `lem:semisimple-quotient`), which is proved
  from the normal forms `W8MTC.form_normal` (`lem:semisimple-quotient`) and `W8MTC.normal_gens`
  (generators of the isometry groups of the normal forms, `lem:semisimple-quotient`). Fully proved; the
  only cited result used is `GroupIso.Cited.ron90_unitGenerators` (generators of `K^×`, `lem:semisimple-quotient`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves Turing.MultiTapeTM

/-- **The semisimple step on a fixed factor** (`lem:semisimple-quotient`). For an instance `x` of the
semisimple step (`StarQInst`) and a factor `j` with `τ(e_j) = e_j`, one can in polynomial time
find a unit `w` with `τ(w) w = h̄` in the component `j`, or determine that no unit has this
property, and compute units with identity components outside `j` generating the unitary units
with identity components outside `j` (`OrbSpec x [j]`).

Proof (`W8MTC.fixedAlg`): compute the involution `σ` induced on the center `K` of
`S = Mat(r, K)` and a matrix `D` with `Y^* = D⁻¹ Y^{σt} D` and `D^{σt} = D` (`lem:semisimple-quotient`;
`D` is the first nonzero `D_a = Σ_u E_{ua} τ(E_{u0})`, replaced by `D_a + D_a^{σt}` when this is
nonzero); then `x^* x = h_S` exactly when `x^{σt} D x = D h_S` (`lem:semisimple-quotient`), so both
tasks are the isometry problem for the forms `D` and `D h_S`, solved by `W8MTC.form_isom`
(`lem:semisimple-quotient`; the generators of the isometry groups of the normal forms are
`W8MTC.normal_gens`, `lem:semisimple-quotient`); the isometry and the generators are embedded with identity components outside
`j`. -/
theorem starq_fixed : ∃ alg : StarQInst × ℕ → StarQOut,
    ComputableInPolyTime alg (encPair StarQInst.enc encUnary) StarQInst.encOut ∧
      ∀ x j, x.Valid → ∀ hj : j < x.Q.t,
        (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) →
        OrbSpec x [j] (alg (x, j)) := by
  obtain ⟨fB, hfP, hfS⟩ := W8MTC.form_isom
  exact ⟨W8MTC.fixedAlg fB, W8MTC.fixedAlg_polyTime hfP,
    fun x j hx hj hfix => W8MTC.fixedAlg_spec hfS x j hx hj hfix⟩

end GroupIso.W7MTC
