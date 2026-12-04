import GroupIso.Deg2.LocalOpsDefs
import GroupIso.W4DMisc.LocalSizeMain

/-!
# Local operations and additive kernels

`transport:local-size`, proof in Appendix D, `transport:cost-one-operation`.

The instance format `AffGroupInst` is in `Deg2/LocalOpsDefs.lean` (moved there unchanged, so
that the algorithm can use it).

`transport_local_size` is proved (`GroupIso/W4DMisc/LocalSize*.lean`), following `transport:local-size`: a presentation of `π(S)` (`Cited.kl90_presentation`, `K = 1`) with lifts in `S`; the
relators and the generator corrections evaluated on the lifts; the closure of their span under
the generator matrices, which is `S ∩ M` by the kernel identity of `prelim:homomorphism-kernels`; membership,
compression (`Cited.sims71_succinctGens`) and `S ∩ π⁻¹(J)` from lifts by constructive membership
(`Cited.sims71_membership`) together with the basis of `S ∩ M`; and linear algebra for the
correction equation.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`transport:local-size`** (restated `transport:local-size`; proof of `transport:local-size`), the
interface for symbolic affine groups: for `S ≤ E ≤ M⁺ ⋊ G` given by generator pairs, items
(i)–(iii) are computable within the local bound; for permutation groups this is polynomial time,
with `dim M` entering polynomially.

Proved (`W4DMisc.localSize_alg`) from `Cited.sims71_membership`, `Cited.sims71_succinctGens` and
`Cited.kl90_presentation`. -/
theorem transport_local_size : ∃ alg : AffGroupInst → AffGroupInst.Out,
    ComputableInPolyTime alg AffGroupInst.enc AffGroupInst.encOut ∧
      ∀ I : AffGroupInst, I.Valid → AffGroupInst.Spec I (alg I) :=
  W4DMisc.localSize_alg

end GroupIso.Deg2
