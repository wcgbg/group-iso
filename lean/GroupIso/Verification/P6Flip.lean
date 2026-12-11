import GroupIso.Classical.StabConj
import GroupIso.Verification.Audit

/-! Axiom audit for step P6, `glTensorRep_flip_dual` (`family:determinant-transfer`, `M_n = W_n^*`): the dual
of the tensor module of shape `flipShape Z` is `GL(n, K)`-equivariantly isomorphic to the tensor
module of shape `Z`. The helpers are in `Classical/FlipDual.lean`; the target is proved without
`sorry` and without cited axioms. -/

namespace GroupIso.Verification

-- `FlipDual`: flipped shapes and their dimensions.
#assert_proved GroupIso.Classical.P6Flip.flipFactor GroupIso.Classical.P6Flip.flipComp
  GroupIso.Classical.P6Flip.compDim_flipComp GroupIso.Classical.P6Flip.shapeDim_map_flipComp

-- `FlipDual`: transposes of Kronecker products and block sums, and reindexing.
#assert_proved GroupIso.Classical.P6Flip.kron_transpose GroupIso.Classical.P6Flip.blockSum_transpose
  GroupIso.Classical.P6Flip.kron_submatrix_cast GroupIso.Classical.P6Flip.blockSum_submatrix_cast

-- `FlipDual`: the matrices of the flipped shape at `g⁻¹` are the transposes of those at `g`.
#assert_proved GroupIso.Classical.P6Flip.factorMat_flip_transpose
  GroupIso.Classical.P6Flip.compMat_flip_transpose GroupIso.Classical.P6Flip.shapeMat_flip_transpose

-- `FlipDual`: coordinates in the dual basis, and the equivariant isomorphism.
#assert_proved GroupIso.Classical.P6Flip.dualFinEquiv GroupIso.Classical.P6Flip.dualFinEquiv_apply
  GroupIso.Classical.P6Flip.dualFinEquiv_comp_toLin' GroupIso.Classical.P6Flip.glTensorRep_flip_dual'

-- The target (`StabConj.lean`).
#assert_proved GroupIso.Classical.glTensorRep_flip_dual
#assert_axioms GroupIso.Classical.glTensorRep_flip_dual [propext, Classical.choice, Quot.sound]

end GroupIso.Verification
