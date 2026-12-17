import GroupIso.ThreeTensor.TTI2.Deep.G1.Spec
import GroupIso.ThreeTensor.TTI2.Deep.G1.PolyG1

/-!
# Step G1 of Algorithm `tensor:algorithm`

`tensor:G1` (Step G1), with `tensor:flag-comparison`, `tensor:flag-layer-inputs`
(`tensor:G1-proof`), `thm:group-1`(1) (`thm:group-1`) and `transport:fiber`.

`g1_spec`: the algorithm `g1A` with the fibre builder `fib1A membA` meets the specification
`TTI2.G1Spec` of Step G1: it is polynomial-time, passes exactly when every argument is
irreducible, and otherwise returns a correct plan of the shape `TTI2.G1Shape` (one coset; the
comparison on the top layer `V_k/L` of the split of a reducible argument `V_k` along an invariant
subspace `L`, then the comparison on the bottom layer `L` after its answer; all of them satisfy the
invariant and carry the original spaces).

The construction (in `TTI2/Deep/G1/`): `L` is an invariant subspace of least dimension among the
cyclic submodules (`subK`, by `MatrixGroup.Alg.nextSub`, `thm:group-1`(1)); in a basis of `V_k`
adapted to `L` (`bK`, `biK`) the matrices of `V_k` are block upper triangular (`triK_of`), and the
layer comparisons are the boxes of coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` in the new basis
(`childInst`, `child_top`, `child_bot`); the fibre call is the fibre instance of `transport:fiber`
(`Deg2.Alg2.fibInst`) on the bottom layer of `N` (`fibF`), presented on the coordinates of `L`.
-/

namespace GroupIso.W4Deep

open GroupIso.ThreeTensor.TTI2

/-- **Step G1 meets its specification** (`tensor:G1`). -/
theorem g1_spec : G1Spec g1A (fib1A membA) :=
  ⟨g1A_polyTime, fib1A_polyTime, g1_correct⟩

end GroupIso.W4Deep
