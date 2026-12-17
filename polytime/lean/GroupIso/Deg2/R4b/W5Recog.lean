import GroupIso.Deg2.R4b.W5RecogDefs
import GroupIso.Deg2.W6R4.Main

/-!
# Step L2: the recognition of the classical factors of a core call

`quadratic:step-classical` (Step L2 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`), `thm:large-component` (4) and `sec:deg2-classical`
(`def:explicit-classical-central-product`, `prop:deg2-classical`). Not a numbered environment.

The output `RecOut` and the specification `RecSpec` are in `Deg2/R4b/W5RecogDefs.lean` (moved
there unchanged). `core_recognition` is proved (`W6R4.core_recognition_proof`) with the explicit
recognition algorithm `W6R4.rcg` (`Deg2/W6R4/Alg.lean`, polynomial time `W6R4.rcg_polyTime`) and
its correctness `W6R4.rec_spec` (`Deg2/W6R4/Main.lean`). All proved.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.Deg2.W3R4
  GroupIso.GroupIsoSec.CohomAlg Matrix Turing.MultiTapeTM

/-- **The recognition of the classical factors of a core call, in natural coordinates**
(Step L2 of `quadratic:completion`, `quadratic:step-classical`; proof of
`transport:quadratic-terminal`: "The subgroup `D` fixes every selected module
… On an isotypic factor `X ⊗_K M`, it acts on `X` and fixes `M`"; "The solver uses the parent
call's diagonal identifications"; the natural coordinates are those of `thm:large-component`(4),
`thm:large-component`, recomputed here because the call state keeps only the factor modules). On a
classical core call `φ` with two positions (`CoreGrp`): compute an explicit central product `cp`
of classical groups in the stable range with `C = 1`, the labelled argument spaces (natural or
dual modules of its factors, with coordinate matrices), for every active factor module the labels
of its pieces and a change of basis to them, and the matrices of the factor generators on the
argument spaces and on the factor modules (`RecSpec`).

Why it is true. By `CoreGrp`, the image of the group on the active factors is `π(∏ G_i)` for a
valid stable central product acting on each active factor `U_i` by a direct sum of natural or dual
modules (`NatAct`, through an additive, hence `F_p`-linear, isomorphism). Keeping the factors that
occur in some `U_i`, `π` is injective (each kept factor acts faithfully on a natural or dual
summand) and has the same image (the others act trivially). Labelling the summands by
(factor, dual) and choosing the power-basis coordinates of `K_j^{n_j}` on every summand gives the
pieces, the matrices `E_i` and a single representation `λ_a` per label. Everything has size
`p^{O(d)}`, polynomial in the budget. The computation is the recognition of `thm:large-component`
(components of the image, `app:matrix-layer`; their natural coordinates, `classical_coords`; the
forms and generating sets, `MatrixGroup.LC.classical_form`; module isomorphisms between the
summands with the same label, by linear algebra).

Proved (`W6R4.core_recognition_proof`, wave 6): the algorithm `W6R4.rcg` computes the natural
modules (`W4Bridge.natBlocks`), groups them by factors with orders of permutation groups
(`Cited.sims71_order`), computes natural coordinates, type and form on a representative of each
factor (`W3Coords.natCoords`, `W5MG.formAlg`), dual coordinates by linear equations, and the
pieces by intertwiners; its polynomial time is `W6R4.rcg_polyTime` and its correctness
`W6R4.rec_spec` (`Deg2/W6R4/`). A Frobenius twist of a natural module (`prop:deg2-classical`, `transport:quadratic-terminal`) is `F_p`-isomorphic to the natural module, so the labels need only distinguish natural and
dual modules. -/
theorem core_recognition : ∃ rcg : CallSt → RecOut,
    ComputableInPolyTime rcg encCallSt RecOut.enc ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → RecSpec R φ (rcg φ) :=
  W6R4.core_recognition_proof

end GroupIso.W5R4
