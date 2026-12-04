import GroupIso.ThreeTensor.TTI.InitPoly

/-!
# The initial call of the recursive tensor comparison

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (the initial comparison and `(tensor:initial-call)`) and `tensor:three-tensor` (the proof
of `tensor:three-tensor`, which runs the recursion on the initial call with the prescribed group
`Γ_in`).

* `initial_call`: the translation of an instance of `tensor:three-tensor` into an initial call
  (`rootCall`, `TTI/InitCall.lean`), and of the answer of that call back into the requested coset
  `Trans_{Γ_in}(T, T')` (`recover`), both polynomial-time (`TTI/InitPoly.lean`).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr)

/-- **The initial call** `(tensor:initial-call)` (`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`, `tensor:three-tensor`). From an
instance `I` of `tensor:three-tensor` one computes in polynomial time an initial call (`IsRoot`,
with the root parameters `m` = its permutation degree and `L` = its encoded length), and from any
complete answer of that call the requested answer `Trans_{Γ_in}(T, T')`.

The group `Γ_in` acts faithfully on the `q^{n_i} ≤ budget` vectors of each `U_i = F_q^{n_i}`
(`prelim:matrix-to-permutation`; `triHom`). The paper's argument spaces are `A_i = U_i^*` as `F_p`-spaces of
dimension `e n_i`, in the basis `θ^s e_k^*` (`θ^s` the power basis of `F_q`); the call lists their
duals `V_i = A_i^*`, on which `g` acts by the transpose of the `F_p`-matrix of `a ↦ a ∘ g_i`
(`rhoHom`, so that no inverse is computed), with `Z = V₁ ⊗ V₂ ⊗ V₃ = Hom(A₁ ⊗ A₂ ⊗ A₃, F_p)`,
`P = 0`, `N = Z`, `c = 0`, and source and target the trace forms `T̂`, `T̂'` in coordinates
`Tr_{F_q/F_p}(θ^{s₁+s₂+s₃} T_{k₁k₂k₃})` (`tensor:the-initial-comparison`). The transporter of the call is the
image of `Trans_{Γ_in}(T, T')` (`tr_root`): the trace coordinates are equivariant (`crd_smul`) and
injective (`crd_injective`), `tensor:the-initial-comparison`. A permutation of the generated group is converted
back to the matrix triple it permutes by reading the images of the unit vectors (`recTriple`). -/
theorem initial_call : ∃ (root : TI3CosetInst → CallSt)
    (recover : TI3CosetInst × TransOut → TI3CosetInst.Out),
    ComputableInPolyTime root TI3CosetInst.enc encCallSt ∧
    ComputableInPolyTime recover (encPair TI3CosetInst.enc QTMTInst.encOut) TI3CosetInst.encOut ∧
    ∀ I : TI3CosetInst, I.Valid →
      IsRoot ⟨(root I).1.m, (encCallSt (root I)).length⟩ (root I) ∧
      ∀ out, TransOutSpec (grp (root I) (root I).1.m) (tr (root I) (root I).1.m) out →
        I.Spec (recover (I, out)) :=
  ⟨rootCall, recover, rootCall_polyTime, recover_polyTime, fun _ hI =>
    ⟨rootCall_isRoot hI, fun _ h => spec_recover hI h⟩⟩

end GroupIso.ThreeTensor.TTI
