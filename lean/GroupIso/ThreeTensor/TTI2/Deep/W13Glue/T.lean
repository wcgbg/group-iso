import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.T4Poly
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7
import GroupIso.Cited.Algorithmic.IQS18

/-!
# Step T4 in the tensor reductions of the dispatcher

Step T4 of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`), constructed in `TTI2/Deep/T/T4.lean`
(`W12T.t4With`, `W12T.t4_spec`), plugged into the specification `W12Glue.TSpec` of Steps T0, T2–T4:

* `canA`, `frA`, `t4A`: Step T4 with the canonical subspace computed from the cited algorithm of
  [IQS18, Theorem 1.5 and Corollary 1.7(2)] (`GroupIso.Cited.iqs18_maxDeficiency`, as the paper
  does at `tensor:g7-canonical-boundary`) and an algorithm of `transport:frames` (`Deg2.transport_frames`,
  `r = 2`, `κ = β = 0`, `c = 1`); `t4A_polyTime`.
* `T0Spec R t0 g`: the specification of Step T0 with Steps T2 and T3 (`tensor:tensor-reductions`): when both
  tensors are nonzero, an outcome `t0 g = some o` is correct (`W11DeepT.CoreOK`), and `t0 g = none`
  (the tensor reductions continue at Step T1 on the argument `0`) only when the argument `0` has the
  least dimension (`tensor:T0`: Step T0 permutes the argument positions so that
  `dim A₁ = min_i dim A_i`; on the other calls `t0` itself carries out the reductions on the
  permuted comparison and returns their outcome).
* `tSpec_t4A`: on the input of the tensor reductions (`W12Glue.TIn`), `T0Spec` gives `W12Glue.TSpec`
  for `t4A`: after Step T1 finds no contraction of rank at least `dim A₁ / 64` (`tensor:T1`), every
  contraction has rank `r` with `64 r < dim A₁ ≤ min(dim A₂, dim A₃)`, which is the rank hypothesis
  of Step T4 (`tensor:T5`; `W12T.t4_spec` needs `4 r < min(d₁, d₂)`).
-/

namespace GroupIso.W13Glue

open Turing.MultiTapeTM
open GroupIso.Deg2 (FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor (IsSmallestMin)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore encTCore CoreOK contr)
open GroupIso.W12T (t4With)

/-! ### The algorithms of Step T4 -/

/-- The cited algorithm of a subspace of maximum deficiency ([IQS18, Theorem 1.5 and
Corollary 1.7(2)], `GroupIso.Cited.iqs18_maxDeficiency`). -/
noncomputable def iqsA : MatSpaceInst → List FVec := Classical.choose GroupIso.Cited.iqs18_maxDeficiency

theorem iqsA_polyTime : ComputableInPolyTime iqsA MatSpaceInst.enc MatSpaceInst.encOut :=
  (Classical.choose_spec GroupIso.Cited.iqs18_maxDeficiency).1

theorem iqsA_spec (I : MatSpaceInst) (h : I.Valid) : I.Spec (iqsA I) :=
  (Classical.choose_spec GroupIso.Cited.iqs18_maxDeficiency).2 I h

/-- **The canonical subspace** of `tensor:g7-canonical-boundary`, computed by
`W12T.canon` from the cited algorithm `iqsA`. -/
noncomputable def canA (z : ℕ × ℕ × ℕ × List FMat) : List FVec :=
  GroupIso.W12T.canon iqsA z.1 z.2.1 z.2.2.1 z.2.2.2

theorem canA_polyTime : ComputableInPolyTime canA GroupIso.W12T.encCanIn (encList QTMTInst.encFVec) :=
  GroupIso.W12T.canon_polyTime iqsA_polyTime

theorem canA_spec (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime] (hb : q ^ n ≤ budget) :
    IsSmallestMin (GroupIso.W12T.matS (GroupIso.W12T.decSet q n Ms))
      (spanVecs (decFp q) n (canA (q, n, budget, Ms))) :=
  GroupIso.W12T.canon_spec iqsA_spec n budget Ms hb

/-- The threshold constant of the algorithm of `transport:frames` used in Step T4. -/
noncomputable def frC : ℕ := Classical.choose (GroupIso.Deg2.transport_frames 2 0 0 1)

/-- An algorithm of `transport:frames` (`r = 2`, `κ = β = 0`, `c = 1`, threshold constant `frC`). -/
noncomputable def frA : FramesInst → TransOut :=
  Classical.choose (Classical.choose_spec (GroupIso.Deg2.transport_frames 2 0 0 1) frC le_rfl)

theorem frA_polyTime : ComputableInPolyTime frA FramesInst.enc QTMTInst.encOut :=
  (Classical.choose_spec (Classical.choose_spec (GroupIso.Deg2.transport_frames 2 0 0 1) frC
    le_rfl)).1

theorem frA_spec (J : FramesInst) (h : J.Valid 2 0 0 1 frC) : J.Spec (frA J) :=
  (Classical.choose_spec (Classical.choose_spec (GroupIso.Deg2.transport_frames 2 0 0 1) frC
    le_rfl)).2 J h

/-- **Step T4** (`tensor:tensor-reductions`) with the canonical subspace `canA` and the subspace match by
`frA`. -/
noncomputable def t4A : CallSt → TCore := t4With canA frA

theorem t4A_polyTime : ComputableInPolyTime t4A encCallSt encTCore :=
  t4With_polyTime canA_polyTime frA_polyTime

/-! ### Step T0 and the specification of the tensor reductions -/

/-- **The specification of Step T0 with Steps T2 and T3** at the comparison `g` (`tensor:tensor-reductions`; `tensor:tensor-reduction`, proof of `tensor:tensor-details`), for an outcome function `t0`:
when both tensors are nonzero, an outcome `t0 g = some o` is correct (`W11DeepT.CoreOK`: the actions
on `A₂` and `A₃^*` have the same type and Steps T2–T3, with Step T4 after Step T3(c), end in
rejection, a complete answer or candidate cosets of a subgroup of at most half the order; or the
reductions were carried out on the comparison with permuted argument positions), and
`t0 g = none` (continue at Step T1) only when the argument `0` has the least dimension (`tensor:T0`). -/
def T0Spec (R : TRoot) (t0 : CallSt → Option TCore) (g : CallSt) : Prop :=
  decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
    (∀ o, t0 g = some o → CoreOK R g o) ∧ (t0 g = none → g.1.d 0 ≤ g.1.d 1 ∧ g.1.d 0 ≤ g.1.d 2)

/-- **Steps T0, T2–T4 meet their specification** with Step T4 = `t4A`: on the input of the tensor
reductions (`W12Glue.TIn`), the specification `T0Spec` of Step T0 with Steps T2 and T3 gives
`W12Glue.TSpec R t0 t4A`. When `t0 g = none` the argument `0` has the least dimension, so the rank
bound `64 r < dim A₁` left by Step T1 gives `4 r < min(dim A₂, dim A₃)`, and Step T4 is correct by
`W12T.t4_spec` (irreducible `V₁`, `V₂` whose actions factor through the original spaces). -/
theorem tSpec_t4A {R : TRoot} {C : ℕ} {t0 : CallSt → Option TCore} {g : CallSt}
    (hT : GroupIso.W12Glue.TIn R C g) (h0 : T0Spec R t0 g) :
    GroupIso.W12Glue.TSpec R t0 t4A g := by
  intro hx hy
  obtain ⟨hs, hn⟩ := h0 hx hy
  refine ⟨hs, fun e hrk => ?_⟩
  obtain ⟨h01, h02⟩ := hn e
  have hp1 := hT.pos 1 (by norm_num)
  have hp2 := hT.pos 2 (by norm_num)
  refine GroupIso.W12T.t4_spec (can := canA) (fun q n b Ms _ hb => canA_spec q n b Ms hb)
    (C := frC) (fr := frA) frA_spec hT.tinv hT.ord (hT.irr 1 (by norm_num)) (hT.irr 2 (by norm_num))
    (hT.fac 1 (by norm_num)) (hT.fac 2 (by norm_num)) hx fun a => ?_
  have h := (hrk a).1
  constructor <;> omega

end GroupIso.W13Glue
