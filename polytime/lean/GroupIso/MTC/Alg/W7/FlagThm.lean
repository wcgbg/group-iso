import GroupIso.MTC.Alg.W7.FlagProof
import GroupIso.MTC.Alg.W7.FlagPolyTime

/-!
# The radical powers and the obstruction flag of one layer

`thm:matrix-tuple-now` ("Compute `J = rad F` and its powers") and the algorithmic part of
`lem:obstruction-space-structure`. `layer_flag` (moved here
unchanged from `FlagStep.lean`) is **proved** from the quotient algorithm of `struct:algebra`
(`Cited.ron90_quotient`, applied to the restriction of scalars of `F` to `F_2`, `lem:semisimple-quotient`): the algorithm is `flagAlg` (`FlagAlg.lean`), its correctness `flagAlg_spec`
(`FlagProof.lean`) and its polynomial time `flagAlg_polyTime` (`FlagPolyTime.lean`).
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.W6MTC

/-- **The radical powers and the obstruction flag of one layer** (`thm:matrix-tuple-now`, `lem:obstruction-space-structure`, the computational part of `lem:obstruction-space-structure`). For a valid
instance and `i ≥ 1`, one can compute in polynomial time lists spanning `J^i` and `J^{i+1}`, and a
strict flag `ImS = U_0 < U_1 < ⋯ < U_r = KerS` between the preimages of `E_i` and `W_i` in `J^i`,
stable under `z ↦ a z a^*` for every `a ∈ F`, with `dim U_{j+1} ≤ dim U_j + 2n`.

Proved from `Cited.ron90_quotient` (the matrix factors of `struct:algebra`, as
used at `lem:obstruction-space-structure`). `J = ker π` is computed by elimination over `F_2` (`thm:matrix-tuple-now`); its
powers by products and elimination; `KerS` and `ImS` by elimination. The flag: for lifts `ε_j`
of the matrix units `e_11` of the factors and `w` spanning `KerS`, the candidates
`v = ε_j w ε_j^*` are taken in turn, and each one outside the current subspace adds the span of
the `a v a^*`, `a ∈ F` (modulo `ImS`, the simple submodule `Φ(F)[v]` of dimension at most `2n`;
`lem:obstruction-space-structure`); the cover `1 = Σ e_{r1} e_{11} e_{1r}` shows that the last subspace is
`KerS` (`lem:obstruction-space-structure`). -/
theorem layer_flag : ∃ alg : NormInst × ℕ → FlagOut,
    ComputableInPolyTime alg encFlagIn encFlagOut ∧
      ∀ (x : NormInst) (i : ℕ), x.Valid → 1 ≤ i → FlagSpec x i (alg (x, i)) := by
  obtain ⟨qA, hqP, hqS⟩ := Cited.ron90_quotient
  exact ⟨flagAlg qA, flagAlg_polyTime hqP, fun x i hx hi => flagAlg_spec hqS x i hx hi⟩

end GroupIso.W7MTC
