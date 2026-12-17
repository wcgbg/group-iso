import GroupIso.GroupIsoSec.SmallSubset
import GroupIso.GroupIsoSec.CohomTransport
import GroupIso.GroupIsoSec.ModuleTransport.Steps

/-!
# `group:module-transport`

`group:problem-and-main-results` (statement) and `group:module-transport` (proof). The proof is the recursion on the socle of
`GroupIsoSec/ModuleTransport/Recursion.lean` (`ModAlg.ModOps.alg`), run with the operations of
`GroupIsoSec/ModuleTransport/Steps.lean`.
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- **`group:module-transport`**. The complete coset of compatible pairs of
`group:module-problem` is computable deterministically in time `p^{O(a)} · poly(InSize)`.

The proof (`group:module-transport`) inducts on `a = dim M`. It finds the socle `U` as the sum of the
inclusion-minimal cyclic submodules `L_v`, listing at most `p^a` vectors (`group:finding-the-socle`). For sums of
simple modules (`group:matching-sums-simple-modules`) it tests simple-module isomorphism and computes `D_S = End_Q(S)` by
linear equations, matches the multiplicity data as subsets of `𝒮 × {1, …, a}` by
`group:small-subset`, and generates `Aut_Q(M)` by swaps, scalings by `D_S` and transvections. The
quotient `M/U` is handled recursively (`group:matching-socle-its-quotient`), and the triples are lifted by
`group:h1-transport` on `Hom(V, U) = U ⊗ V^*` (`group:lifting-the-triples`; `liftable_triples_transport`,
`liftable_triples_kernel`). -/
theorem group_module_transport : ∃ alg : ModuleCompatInst → ModuleCompatInst.Out,
    ComputableInPolyTime alg ModuleCompatInst.enc ModuleCompatInst.encOut ∧
      ∀ I : ModuleCompatInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨O, hO⟩ := ModAlg.modOps_exists
  exact ⟨O.alg, ModAlg.ModOps.alg_polyTime hO, ModAlg.ModOps.alg_spec hO⟩

end GroupIso.GroupIsoSec
