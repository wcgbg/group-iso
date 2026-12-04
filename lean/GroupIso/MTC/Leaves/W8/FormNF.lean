import GroupIso.MTC.Leaves.W8.NFSpec2
import GroupIso.MTC.Leaves.W8.NFPolyTime2

/-!
# Normal forms of nonsingular `σt`-symmetric matrices over `F_{2^k}`

For `GroupIso.W8MTC.form_isom` (`lem:semisimple-quotient`): `form_normal` computes `P` with
`P^{σt} B P = nfMat σ B` (`hypMat r` for alternating `B`, `I_r` otherwise). The algorithm
`nfAlg` (`NFAlg.lean`) splits off hyperbolic pairs (alternating `B`), basis vectors of nonzero
norm normalized by square roots computed by inverse Frobenius, hyperbolic pairs absorbed by a
normalized vector (`σ = 1`, nonalternating), and lines `e_k + t e_j` of nonzero norm (`σ ≠ 1`);
correctness `nfAlg_spec` (`NFSpec2.lean`), polynomial time `nfAlg_polyTime`
(`NFPolyTime2.lean`). All proved.
-/

namespace GroupIso.W8MTC

open Turing.MultiTapeTM

/-- **Normal forms of the forms** (`lem:semisimple-quotient`). For a valid instance `x`, one can in
polynomial time compute an invertible `P` with `P^{σt} B P = nfMat σ B`: `hypMat r` when `B` is
alternating, `I_r` when `B` is symmetric and nonalternating or Hermitian. -/
theorem form_normal : ∃ alg : HermInst → FMat,
    ComputableInPolyTime alg HermInst.enc QTMTInst.encFMat ∧
      ∀ x : HermInst, x.Valid → ∀ σ, x.SigOK σ →
        IsUnit (x.dM (alg x)) ∧ conjT σ (x.dM (alg x)) * x.dM x.B * x.dM (alg x) =
          nfMat σ (x.dM x.B) :=
  ⟨nfAlg, nfAlg_polyTime, fun _ hx _ hσ => nfAlg_spec hx hσ⟩

end GroupIso.W8MTC
