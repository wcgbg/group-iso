import GroupIso.ThreeTensor.TTI.Rules

/-!
# The local reductions of the recursive tensor comparison

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (`tensor:state` and the initial call `(tensor:initial-call)`), `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`
(`tensor:group-reduction`, `tensor:tensor-reduction`), `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (the steps G1–G7 and T0–T4 of
Algorithm `tensor:algorithm`) and `tensor:cost-recursion` (`tensor:recursive-call-bounds`).

* `IsRoot`: the initial comparisons `(tensor:initial-call)` in the form of quotient tensor module
  transporter instances.

The local work of Algorithm `tensor:algorithm`, with its cost bounds in the form of a potential,
is the named statement `tensor_local_reductions`, stated and proved in `TTI2/Assembly.lean` from
the steps of `TTI2/Steps.lean` (the dispatcher of Steps G1–G7 and T0–T4, the invariant `TTI2.TInv`
and the potential `TTI2.tpot`, the work of the subtree of a call).
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Book grp tr)

/-- The tensor module `Z = Hom(A₁ ⊗ A₂ ⊗ A₃, F_p)` of `tensor:state`, written
as `V₁ ⊗ V₂ ⊗ V₃` with `V_i = A_i^*`: one component, the three listed argument spaces `V_i`. The
argument spaces `A_i` of the paper are the duals of the listed `V_i`, with the contragredient
action; the listed `V_i` carry the action `(ρ_i⁻¹)ᵀ` (`def:contragredient-action`). -/
def rootShape : TensorShape := [[⟨0, false, 0⟩, ⟨1, false, 0⟩, ⟨2, false, 0⟩]]

/-- The bookkeeping of an initial call: empty (the local step records the reference dimensions
`a_i = dim A_i` and the original dimension `d` itself, `tensor:the-group-reductions`, `tensor:the-tensor-reductions`). -/
def rootBook : Book := ([], [], [], [], 0, 0)

/-- **The initial comparisons** `(tensor:initial-call)` (`tensor:the-initial-comparison`), in the form of
quotient tensor module transporter instances: a valid degree-3 instance over `F_p` (`tensor:recursive-input-output`) with three listed argument spaces `V_i = A_i^*` (in the paper `A_i = U_i^*` with its
trivial flag `(U_i^*, 0)`), the tensor module `Z = V₁ ⊗ V₂ ⊗ V₃ = Hom(A₁ ⊗ A₂ ⊗ A₃, F_p)`
(`rootShape`), `P = 0`, `N = Z`, translations `c = 0`, any two points (the trace forms `T̂`,
`T̂'`), and empty bookkeeping. The group is a
permutation group of degree `R.m` acting on the `A_i` through the listed matrices (`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`:
the group encoding of `struct:permutation-operations`), and the encoded call has length at most
`R.L`. -/
structure IsRoot (R : TRoot) (f : CallSt) : Prop where
  valid : f.1.ValidFp 3
  m_eq : f.1.m = R.m
  len : (encCallSt f).length ≤ R.L
  book : f.2 = rootBook
  dims : f.1.dims.length = 3
  shape : f.1.shape = rootShape
  P_nil : f.1.P = []
  N_top : f.1.Nsp (decFp f.1.field.p) = ⊤
  c_zero : ∀ v ∈ f.1.c, decVec (decFp f.1.field.p) f.1.D v = 0

end GroupIso.ThreeTensor.TTI
