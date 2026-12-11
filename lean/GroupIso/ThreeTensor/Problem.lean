import GroupIso.ThreeTensor.ProblemDefs
import GroupIso.ThreeTensor.TTI.Main
import GroupIso.ThreeTensor.TTI.TensorIso

/-!
# 3-tensor isomorphism: the main theorems

* `thm:tensor-iso`: `thm_tensor_iso`, over the instance type `TI3Inst`, derived from
  `tensor_three_tensor` (`TTI.thm_tensor_iso_of`).
* `tensor:three-tensor`: `tensor_three_tensor`, over `TI3CosetInst`, proved by
  Algorithm `tensor:algorithm` run as a fuelled machine (`TTI.tensor_three_tensor_alg`).

The instance types and the action are in `ThreeTensor/ProblemDefs.lean`.

## Internal steps

`tensor:group-reduction`, `tensor:tensor-reduction`, the steps of
`tensor:algorithm` (`tensor:the-tensor-reductions`) and `tensor:recursive-call-bounds` are the content of the named
sub-step `TTI.tensor_local_reductions`; the reasons why its cost bound is not split by steps are
given in `ThreeTensor/TTI/Local.lean`. The recursion itself, the union return, the fuel and the
watchdog (`tensor:algorithm-correctness`, and `tensor:algorithm-running-time`, in the
form of a potential) are proved in `ThreeTensor/TTI/`, and so is the initial call (`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`,
`TTI.initial_call`). Mathematical cores are stated in `GroupIso.ThreeTensor.State`
(`tensor_flag_comparison`, `trans_eq_iUnion_cover`, `smallerCall_reset_bound`),
`GroupIso.ThreeTensor.GroupReductions`, `GroupIso.ThreeTensor.TensorReductions` and
`GroupIso.ThreeTensor.ZeroBlock`.
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM

/-- **`tensor:three-tensor`**. Given `T, T' ∈ U₁ ⊗ U₂ ⊗ U₃` over `F_q` and
generators of `Γ_in ≤ ∏ GL(U_i)`, the transporter `Trans_{Γ_in}(T, T')` is computable
deterministically, as emptiness or a representative `u` and generators of `Stab_{Γ_in}(T)`
(representing `u Stab_{Γ_in}(T)`), in time `q^{O(n₁+n₂+n₃)}·poly(ℓ)`, where `ℓ` is the input
bit length.

Proof (`tensor:three-tensor`): `TTI.tensor_three_tensor_alg`, Algorithm `tensor:algorithm` run on
the initial call with `Γ_in` itself (`TTI.initial_call`, proved), from the named sub-step
`TTI.tensor_local_reductions` and the cited `sims71_succinctGens`. -/
theorem tensor_three_tensor : ∃ alg : TI3CosetInst → TI3CosetInst.Out,
    ComputableInPolyTime alg TI3CosetInst.enc TI3CosetInst.encOut ∧
      ∀ I : TI3CosetInst, I.Valid → I.Spec (alg I) :=
  TTI.tensor_three_tensor_alg

/-- **`thm:tensor-iso`**. Isomorphism of `ℓ × m × n` 3-way arrays over `F_q` is
decidable in time `q^{O(ℓ+m+n)}`: polynomial in the encoded length, which contains a unary budget
of at least `q^(ℓ+m+n)`.

Proof: `tensor:three-tensor` is a strengthening (`tensor:problem-and-main-results`); `TTI.thm_tensor_iso_of` runs it
with generators of the whole group `GL(ℓ) × GL(m) × GL(n)` and tests the answer for emptiness. -/
theorem thm_tensor_iso : ∃ alg : TI3Inst → Bool,
    ComputableInPolyTime alg TI3Inst.enc encBool ∧ ∀ I : TI3Inst, I.Valid → I.Spec (alg I) :=
  TTI.thm_tensor_iso_of tensor_three_tensor

end GroupIso.ThreeTensor
