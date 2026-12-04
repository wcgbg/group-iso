import GroupIso.ThreeTensor.Alg3.PairingPolyTime
import GroupIso.ThreeTensor.Alg3.PairingPost

/-!
# Transport modulo pairing insertions: the reduction

The proof of `cubic:pairing-transport` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`) as a reduction to
`tensor:three-tensor`: the construction `buildL` and the recovery `postL` (`PairingDefs.lean`),
their polynomial time (`PairingPolyTime.lean`), and their correctness.

* `buildL_valid`: the augmented instance is a valid instance of `tensor:three-tensor`.
* `postL_spec`: the recovered answer is the complete transporter in `H` (with `lift_spec`,
  `PairingPost.lean`, and the validity of the lifting instance of
  `prop:affine-transporter-flag`, `PairingLift.lean`).
* `pairing_reduction_alg`: the statement of `GroupIso.ThreeTensor.Alg.pairing_reduction`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg2

/-- **The augmented instance is valid** (`cubic:pairing-transport`): a valid presentation of `F_p`,
well-formed augmented tensors, invertible well-formed generator triples, and
`p^(Σ_i (d_i + b_i)) ≤ budget` (`PairingInst.Valid.budget`). -/
theorem buildL_valid (I : PairingInst) (hI : I.Valid) : (buildL I).Valid :=
  buildL_valid' I hI

/-- **The recovery is correct** (`cubic:pairing-transport`): for a correct solver of
`prop:affine-transporter-flag` and a correct answer of `tensor:three-tensor` on the augmented
instance, `postL` returns the complete transporter `{h ∈ H : h·t - t' ∈ N}`. -/
theorem postL_spec {atA : MTC.ATInst → TransOut}
    (hat : ∀ x : MTC.ATInst, x.ValidFq → x.SpecFq (atA x)) (I : PairingInst) (hI : I.Valid)
    (out : TI3CosetInst.Out) (hout : (buildL I).Spec out) : I.base.SpecFp (postL atA (I, out)) :=
  postL_spec' hat I hI out hout

/-- **`cubic:pairing-transport` reduces to `tensor:three-tensor`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): the
statement of `GroupIso.ThreeTensor.Alg.pairing_reduction`, with `buildL` and `postL` run with the
algorithm of `GroupIso.MTC.prop_affine_transporter_flag`. -/
theorem pairing_reduction_alg : ∃ (build : PairingInst → TI3CosetInst)
    (post : PairingInst × TI3CosetInst.Out → TransOut),
    ComputableInPolyTime build PairingInst.enc TI3CosetInst.enc ∧
    ComputableInPolyTime post (encPair PairingInst.enc TI3CosetInst.encOut) QTMTInst.encOut ∧
    ∀ I : PairingInst, I.Valid →
      (build I).Valid ∧ ∀ out, (build I).Spec out → I.base.SpecFp (post (I, out)) := by
  obtain ⟨atA, hatP, hatS⟩ := MTC.prop_affine_transporter_flag
  exact ⟨buildL, postL atA, buildL_polyTime, postL_polyTime hatP, fun I hI =>
    ⟨buildL_valid I hI, fun out hout => postL_spec hatS I hI out hout⟩⟩

end GroupIso.ThreeTensor.Alg3
