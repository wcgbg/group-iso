import GroupIso.W4DMisc.FrMain

/-!
# Transporting subspaces using injective linear maps

`transport:frames` (**`transport:frames`**; proof of `transport:alternating-dominance-inherited-control`). The instance format `FramesInst` is in
`Deg2/Controlled.lean`; the theorem is here because its proof uses
`transport:degree-two-evaluation` (`Deg2/Ctrl/Main.lean`, which imports `Deg2/Controlled.lean`).
The reduction is in `GroupIso/W4DMisc/Fr*.lean`.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`transport:frames`** (proof of `transport:alternating-dominance-inherited-control`): for an original module `V`, a
module `M` with a controlled subquotient presentation using at most `r - 2` catalogue factors per
summand, and injective linear maps `f, g : E → V ⊗ M` with `dim E = O(d)`, the full
`H`-transporter from `im f` to `im g` is computable in time `p^{O(d)} poly(ℓ, log p)`.

Proved from `transport:degree-two-evaluation` (`W4DMisc.frames_alg`): the group `H × GL(E)` acts on
`Hom(E, V ⊗ C₀)` by `(h, a) f = h f a⁻¹` (an instance of `quadratic:evaluation-problem` with the two
active positions `E^*` and `V`), and the answer is projected to `H` (`transport:frames`). -/
theorem transport_frames (r κ β c : ℕ) : ∃ C₀ : ℕ, ∀ C ≥ C₀,
    ∃ alg : FramesInst → TransOut,
      ComputableInPolyTime alg FramesInst.enc QTMTInst.encOut ∧
        ∀ I : FramesInst, I.Valid r κ β c C → I.Spec (alg I) :=
  W4DMisc.frames_alg r κ β c

end GroupIso.Deg2
