import GroupIso.ThreeTensor.TTI2.Deep.G7P.Main
import GroupIso.ThreeTensor.TTI2.Deep.T.T0Full
import GroupIso.ThreeTensor.TTI2.Deep.W14Run.Local

/-!
# The local conditions of `W3Deep.g7_core_run` from the charges of Steps G7 and T0

The local conditions that `W3Deep.g7_core_run` (`TTI2/Deep/Steps.lean`) asserts about the
remaining alternatives of Step G7 and about Step T0 with Steps T2 and T3, beyond their
specifications, follow from the shapes of the outputs and from the charges of
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) proved or asserted for them:

* `kidsDim_coreOfAlt`: the children of the remaining alternatives `W14G7P.coreOfAlt alt` (with the
  trivial fibres `W11DeepT.fibT`) have argument dimensions at most those of the call
  (`W14Run.KidsDim`; `tensor:G7`: "resulting comparisons whose argument dimensions do not
  increase"): its children are the restricted comparisons `(tensor:restricted-call)`
  `W11DeepT.qT`, which keep the argument spaces, and trivial fibres with zero arguments;
* `t0Count_of_charge`: the charges `W14T23.T0Charge` of Step T0 with Steps T1–T4 bound its families
  of candidate cosets by `p^{6c}`, `c` the least current argument dimension (`W14Run.T0Count`;
  `tensor:T1` for Step T1, `tensor:T2` and `tensor:ordinary-tuples`, for Step T2),
  since the permutation of Step T0 keeps the prime and the least argument dimension
  (`minDim_permC`, `pOf_permC`).

Not a numbered environment.
-/

namespace GroupIso.W15Glue

open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore)
open GroupIso.W12G7 (minDim)

variable {R : TRoot}

/-- **The children of the remaining alternatives `coreOfAlt alt` keep the argument dimensions**
(`tensor:G7`, `tensor:the-tensor-reductions`): the restricted comparisons `W11DeepT.qT` of a family have the
argument spaces of the call, and the trivial fibres have zero arguments. -/
theorem kidsDim_coreOfAlt (alt : CallSt → GroupIso.W14G7P.AltOut) (g : CallSt) :
    GroupIso.W14Run.KidsDim R (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2)
      GroupIso.W11DeepT.fibT g := by
  intro pl hpl
  refine ⟨fun j hj i hi => ?_, fun j _ a gs _ i hi => ?_⟩
  · obtain ⟨-, -, rfl⟩ := GroupIso.W14G7P.locOf_plan hpl
    have hj' : j < (alt g).2.2.1.length := by simpa [GroupIso.W11DeepT.planT] using hj
    rw [(GroupIso.W11DeepT.planT_getD hj').1, GroupIso.W11DeepT.qT_d _ hi]
  · have : (GroupIso.W11DeepT.fibT (g, j, (a, gs))).1.d i = 0 := by
      simp only [GroupIso.W11DeepT.fibT, trivInst, QTMTInst.d]
      interval_cases i <;> rfl
    rw [this]; exact Nat.zero_le _

/-- The permutation of the positions of Step T0 keeps the prime. -/
theorem pOf_permC (f : CallSt) : pOf (GroupIso.W14T23.permC f) = pOf f := by
  unfold GroupIso.W14T23.permC
  split_ifs <;> rfl

/-- The permutation of the positions of Step T0 keeps the least current argument dimension. -/
theorem minDim_permC (f : CallSt) : minDim (GroupIso.W14T23.permC f) = minDim f := by
  rcases GroupIso.W14T23.permC_eq f with e | e | e <;> rw [e]
  · show min (f.1.d 1) (min (f.1.d 2) (f.1.d 0)) = min (f.1.d 0) (min (f.1.d 1) (f.1.d 2))
    omega
  · show min (f.1.d 2) (min (f.1.d 0) (f.1.d 1)) = min (f.1.d 0) (min (f.1.d 1) (f.1.d 2))
    omega

/-- **The charges of Step T0 bound its families by `p^{6c}`** (`W14Run.T0Count`, `tensor:T1`, `tensor:T2`, `tensor:ordinary-tuples`): an outcome of Step T1 between different types has at most `p^{dim A₁}`
cosets, a same-type tuple choice at most `p^{3 dim A₁}`, the other outcomes at most one coset or
none, with `dim A₁` least at the permuted call. -/
theorem t0Count_of_charge {C : ℕ} {alg2 : EvalQTMTInst → TransOut} {t0 : CallSt → Option TCore}
    {g : CallSt} (hp : 1 ≤ pOf g) (h : GroupIso.W14T23.T0Charge R C alg2 t0 g) :
    GroupIso.W14Run.T0Count t0 g := by
  intro hx hy o ho hn
  obtain ⟨-, h01, h02, hc⟩ := (h hx hy).2 o ho
  have hm : minDim (GroupIso.W14T23.permC g) = (GroupIso.W14T23.permC g).1.d 0 :=
    GroupIso.W14Run.minDim_eq_d0 h01 h02
  rw [← minDim_permC g, ← pOf_permC g, hm]
  have hp' : 1 ≤ pOf (GroupIso.W14T23.permC g) := by rw [pOf_permC]; exact hp
  rcases hc with ⟨-, -, hl⟩ | ⟨-, h23⟩ | hl
  · exact hl.trans (Nat.pow_le_pow_right hp' (by omega))
  · rcases h23 with h1 | hl | ht
    · exact absurd hn h1
    · exact hl.trans (Nat.one_le_pow _ _ hp')
    · exact ht.len.trans (Nat.pow_le_pow_right hp' (by omega))
  · exact hl.trans (Nat.one_le_pow _ _ hp')

end GroupIso.W15Glue
