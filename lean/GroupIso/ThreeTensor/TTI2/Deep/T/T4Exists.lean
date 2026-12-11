import GroupIso.ThreeTensor.TTI2.Deep.T.T4Poly
import GroupIso.Deg2.Frames
import GroupIso.Cited.Algorithmic.IQS18

/-!
# Step T4: an algorithm

Step T4 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) with `tensor:zero-block-reduction`
(`tensor:T4-proof`): `W12T.t4With can fr` (`TTI2/Deep/T/T4.lean`) with the canonical subspace
computed from the cited algorithm of [IQS18, Theorem 1.5 and Corollary 1.7(2)] (`tensor:g7-canonical-boundary`; `Cited.iqs18_maxDeficiency`, through `W12T.canon`) and an algorithm of
`transport:frames` (`Deg2.transport_frames`, `r = 2`, `κ = β = 0`, `c = 1`).

* `t4_exists`: there is a polynomial-time algorithm of Step T4 whose outcome is correct
  (`W11DeepT.CoreOK`) on every ordinary comparison satisfying the invariant with irreducible `V₁`,
  `V₂` whose actions are determined by the action on the original spaces, `T ≠ 0` and every
  contraction of `T` of rank `r` with `4 r < min(dim V₁, dim V₂)` (`W12T.t4_spec`).
-/

namespace GroupIso.W13T

open Turing.MultiTapeTM
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (Ordinary TCore encTCore CoreOK contr)
open GroupIso.W12T (t4With ArgFactorAt)

/-- **Step T4 of Algorithm `tensor:algorithm`** (`tensor:tensor-reductions`, `tensor:zero-block-reduction`,
`tensor:T4-proof`): there is a polynomial-time algorithm `t4` such that on every ordinary comparison
satisfying the invariant whose arguments `V₁`, `V₂` (the modules `1`, `2`) are irreducible with
their actions determined by the action on the original spaces, with `T ≠ 0` and every
contraction `C_v(T)` of rank `r` with `4 r < min(dim V₁, dim V₂)`, the outcome `t4 f` is correct
(`CoreOK`): emptiness is the transporter, and otherwise the coset `u K` covers it, with `K` the
stabilizer of the matched canonical subspace, of at most half the order on the original spaces.

Proved from `W12T.t4_spec` and `W12T.t4With_polyTime`, with the canonical subspace of
`tensor:g7-canonical-boundary` computed through the cited [IQS18, Theorem 1.5 and Corollary
1.7(2)] (`tensor:g7-canonical-boundary`) and the subspace match of `transport:frames`. -/
theorem t4_exists : ∃ t4 : CallSt → TCore,
    ComputableInPolyTime t4 encCallSt encTCore ∧
    ∀ (R : TRoot) (f : CallSt), TInv R f → Ordinary f → IrredArg f 1 → IrredArg f 2 →
      ArgFactorAt R f 1 → ArgFactorAt R f 2 →
      decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0 →
      (∀ a : Fin (f.1.d 0) → ZMod (pOf f),
        4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
          f.1.d 1 ∧
        4 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
          f.1.d 2) →
      CoreOK R f (t4 f) := by
  obtain ⟨iqs, hiqsP, hiqs⟩ := GroupIso.Cited.iqs18_maxDeficiency
  obtain ⟨C₀, hC⟩ := GroupIso.Deg2.transport_frames 2 0 0 1
  obtain ⟨fr, hfrP, hfr⟩ := hC C₀ le_rfl
  let can : ℕ × ℕ × ℕ × List FMat → List FVec := fun z =>
    GroupIso.W12T.canon iqs z.1 z.2.1 z.2.2.1 z.2.2.2
  have hcanP : ComputableInPolyTime can GroupIso.W12T.encCanIn (encList encFVec) :=
    GroupIso.W12T.canon_polyTime hiqsP
  refine ⟨t4With can fr, GroupIso.W12T.t4With_polyTime hcanP hfrP, ?_⟩
  intro R f hf hord hirr1 hirr2 hfac1 hfac2 hx hrk
  refine GroupIso.W12T.t4_spec (can := can) ?_ hfr hf hord hirr1 hirr2 hfac1 hfac2 hx hrk
  intro q n budget Ms _ hb
  exact GroupIso.W12T.canon_spec hiqs n budget Ms hb

end GroupIso.W13T
