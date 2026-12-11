import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Main
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Poly
import GroupIso.Deg2.Frames
import GroupIso.Cited.Algorithmic.IQS18

/-!
# The unbalanced one-pair pattern: the statement of `W16Pair.unbalanced_alt`

`unbalanced_alt_main` is the statement of `W16Pair.unbalanced_alt` (`tensor:g7-unbalanced-pairing`,
`tensor:paired-pair-larger-unpaired-argument`, used at `tensor:affine-reduction`), proved by the algorithm `unbalWith algH can fr C`
(`TTI2/Deep/W17Unbal/Defs.lean`) with

* `algH` an algorithm of the high-rank marked family (`W17Unbal.high_rank_family`: case (iii) of
  the lemma, `tensor:g7-unbalanced-pairing`, proved by `W18Unbal.hrWith`);
* `can` the canonical subspace of `tensor:g7-canonical-boundary`, computed with
  the cited maximum-deficiency algorithm of [IQS18, Theorem 1.5 and Corollary 1.7(2)] (`tensor:g7-canonical-boundary`; `Cited.iqs18_maxDeficiency`, through `W12T.canon`);
* `fr` an algorithm of `transport:frames` (`Deg2.transport_frames`, `transport:frames`);

its correctness is `W17Unbal.unbal_spec` (with the dimension facts `W17Unbal.pair_dims`, which rest
on `W17Unbal.pair_field_dim`, proved) and
its running time `W17Unbal.unbalWith_polyTime`.

Not a numbered environment; proved modulo the degree-2 and frame algorithms of §7
(`Deg2.transport_degree_two_evaluation`, `Deg2.transport_frames`, with their §6 sub-steps).
-/

namespace GroupIso.W17Unbal

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (unbalB)

/-- **The unbalanced one-pair pattern** (`tensor:g7-unbalanced-pairing`, statement of `tensor:g7-unbalanced-pairing`, proof of `tensor:g7-unbalanced-pairing`, used at `tensor:affine-reduction`): the statement of `W16Pair.unbalanced_alt`. -/
theorem unbalanced_alt_main : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algU : CallSt → AltOut,
    ComputableInPolyTime algU encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → unbalB C (tCall C f).1 = true →
      AltOK R (tCall C f) (algU (tCall C f)) ∧
        ((algU (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algU (tCall C f)).2)) := by
  obtain ⟨CH, hH⟩ := high_rank_family
  obtain ⟨iqs, hiqsP, hiqs⟩ := GroupIso.Cited.iqs18_maxDeficiency
  obtain ⟨C₀, hC₀⟩ := GroupIso.Deg2.transport_frames 2 0 0 1
  obtain ⟨fr, hfrP, hfr⟩ := hC₀ C₀ le_rfl
  refine ⟨max lcC1 CH, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  obtain ⟨algH, hHP, hHs⟩ := hH C (le_trans (le_max_right _ _) hC)
  let can : ℕ × ℕ × ℕ × List FMat → List FVec := fun z =>
    GroupIso.W12T.canon iqs z.1 z.2.1 z.2.2.1 z.2.2.2
  have hcanP : ComputableInPolyTime can GroupIso.W12T.encCanIn (encList encFVec) :=
    GroupIso.W12T.canon_polyTime hiqsP
  have hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      GroupIso.ThreeTensor.IsSmallestMin (GroupIso.W12T.matS (GroupIso.W12T.decSet q n Ms))
        (spanVecs (decFp q) n (can (q, n, budget, Ms))) := by
    intro q n budget Ms _ hb
    exact GroupIso.W12T.canon_spec hiqs n budget Ms hb
  have hP : ComputableInPolyTime (unbalWith algH can fr C) encCallSt encAlt :=
    unbalWith_polyTime hC1 hHP hcanP hfrP
  refine ⟨unbalWith algH can fr C, hP, fun R f hf hz hx hexit hun => ?_⟩
  exact unbal_spec (algH := algH) (can := can) (fr := fr) hHs hcan hfr hC1 hf hz hx hexit hun

end GroupIso.W17Unbal
