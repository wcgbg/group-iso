import GroupIso.MatrixGroup.Alg.HomogSpecProof
import GroupIso.MatrixGroup.Alg.HomogPolyTime

/-!
# `app:matrix-homogeneous`: the construction

`app:matrix-components`. The statement `app_matrix_homogeneous` moved here unchanged from
`GroupIso.MatrixGroup.Components`, which defines `HomogInst`, `HomogOut` and `HomogSpec` and
proves the structural parts (`app_matrix_homogeneous_semisimple`,
`app_matrix_homogeneous_homogeneous`, `app_matrix_homogeneous_center`); this file imports the
algorithm `GroupIso.MatrixGroup.Alg.homogAlg`, its correctness `homogAlg_spec` and its
polynomial time `homogAlg_polyTime`.
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- **`app:matrix-homogeneous`**, construction (`app:matrix-homogeneous`). For `P ≤ GL(W)` irreducible
and linearly primitive and `S ⊴ P` quasisimple, a faithful simple constituent `X`, its
endomorphism field `K = End_{F_p[S]}(X)` and the isomorphism `X ⊗_K Hom_{F_p[S]}(X, W) → W` are
computable in time `p^{O(dim W)}·poly(insize)`. -/
theorem app_matrix_homogeneous : ∃ alg : HomogInst → HomogOut,
    ComputableInPolyTime alg HomogInst.enc encHomogOut ∧
      ∀ J : HomogInst, J.Valid → HomogSpec J.Sg (alg J) :=
  ⟨Alg.homogAlg, Alg.homogAlg_polyTime, Alg.homogAlg_spec⟩

end GroupIso.MatrixGroup
