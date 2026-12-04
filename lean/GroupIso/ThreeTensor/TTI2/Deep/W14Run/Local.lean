import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.T
import GroupIso.ThreeTensor.TTI2.Deep.G7.MarkSplit
import GroupIso.ThreeTensor.TTI2.Deep.W14Run.Path

/-!
# The local charges of Steps G7 and T0–T4

The local part of the charges of `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for the outputs
of the remaining alternatives of Step G7 (`core`) and of Steps T0, T2, T3 (`t0`), and the proved
steps of the tensor reductions:

* `KidsDim R loc fib f`: the children of the plans of `loc f` have argument dimensions at most those
  of `f` (Step G7(b), `tensor:G7`: "construct resulting comparisons whose argument dimensions do
  not increase"; the restricted comparisons `(tensor:restricted-call)` keep the argument spaces);
* `T0Count t0 g`: a family of candidate cosets returned by Step T0 with Steps T2 and T3 has at most
  `p^{6c}` members, `c = W12G7.minDim g` (`tensor:T2` and `tensor:ordinary-tuples`: Step T2 covers the solutions by at most `p^{3 dim A₁}` cosets, `dim A₁` least after
  the permutation of Step T0; Steps T3(a) and T4 leave one coset; Step T3(b) completes locally);
* `tStep_count`: the plans of the tensor reductions `W11DeepT.tStep` with Steps T0, T2, T3 `t0`,
  Step T1 `W11DeepT.t1With alg2` and Step T4 (`W12T.t4With`) have at most `p^{6c}` cosets: Step T1
  lists at most `p^{dim A₁}` images of its mark (`W11DeepT.marks`, `tensor:T1`), and `dim A₁` is
  least when Step T0 passes to Step T1 (`W13Glue.T0Spec`); Step T4 returns one coset;
* `tStep_kidsDim`: the children of the tensor reductions keep the argument dimensions (the
  restricted comparisons `W11DeepT.qT`) or are trivial fibres with zero arguments.
-/

namespace GroupIso.W14Run

open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore)
open GroupIso.W12G7 (minDim)

/-- **The children of the plans of `loc f` have no larger argument dimensions** (`tensor:G7`, `tensor:the-tensor-reductions`). -/
def KidsDim (R : TRoot) (loc : CallSt → TLoc) (fib : FibIn → CallSt) (f : CallSt) : Prop :=
  ∀ pl, (loc f).1 = some pl →
    (∀ j < pl.1.length, ∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      ∀ i < 3, (fib (f, j, (a, gs))).1.d i ≤ f.1.d i

/-- **The candidate cosets of Steps T0, T2, T3 are at most `p^{6c}`** at the comparison `g`, when
both tensors are nonzero (`tensor:T2`, `tensor:ordinary-tuples`; `c` the least current argument
dimension). -/
def T0Count (t0 : CallSt → Option TCore) (g : CallSt) : Prop :=
  decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
    ∀ o, t0 g = some o → o.1 = none → o.2.1.length ≤ pOf g ^ (6 * minDim g)

variable {R : TRoot}

/-- The number of candidate cosets of Step T1 is at most `p^{dim A₁}` (`tensor:T1`). -/
theorem t1_count {alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut} {g : CallSt} (hg : TInv R g)
    {o : TCore} (ho : GroupIso.W11DeepT.t1With alg2 g = some o) (hn : o.1 = none) :
    o.2.1.length ≤ pOf g ^ g.1.d 0 := by
  have hb : pOf g ^ g.1.d 0 ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hg (by norm_num)
  have hp1 : 1 ≤ pOf g := hg.ok.1.1.one_lt.le
  have hm : (GroupIso.W11DeepT.marks g.1).length ≤ pOf g ^ g.1.d 0 :=
    GroupIso.W13G7.length_allVecs_le (p := pOf g) hb hp1
  unfold GroupIso.W11DeepT.t1With at ho
  rcases e1 : GroupIso.W11DeepT.firstMark g.1 g.1.x with _ | v
  · rw [e1, Option.elim_none] at ho
    rcases e2 : GroupIso.W11DeepT.firstMark g.1 g.1.y with _ | w
    · rw [e2] at ho; simp at ho
    · rw [e2, Option.elim_some, Option.some.injEq] at ho
      subst ho; simp at hn
  · rw [e1, Option.elim_some] at ho
    rcases e2 : GroupIso.W11DeepT.firstMark g.1 g.1.y with _ | w
    · rw [e2, Option.elim_none, Option.some.injEq] at ho
      subst ho; simp at hn
    · rw [e2, Option.elim_some, Option.some.injEq] at ho
      subst ho
      simp only [GroupIso.W11DeepT.cosT1, List.length_map, GroupIso.W11DeepT.ansT1]
      exact (List.length_filterMap_le _ _).trans hm

/-- Step T4 returns at most one coset (`tensor:T5`), for every algorithm `can` of the
canonical subspace and `fr` of `transport:frames`. -/
theorem t4With_count (can : ℕ × ℕ × ℕ × List FMat → List FVec)
    (fr : GroupIso.Deg2.FramesInst → TransOut) (g : CallSt) :
    (GroupIso.W12T.t4With can fr g).2.1.length ≤ 1 := by
  unfold GroupIso.W12T.t4With
  split_ifs <;>
  · unfold GroupIso.W12T.coreOf
    rcases GroupIso.W12T.subTr _ _ _ _ _ with _ | r <;> simp

theorem minDim_eq_d0 {g : CallSt} (h1 : g.1.d 0 ≤ g.1.d 1) (h2 : g.1.d 0 ≤ g.1.d 2) :
    minDim g = g.1.d 0 := by
  unfold minDim; omega

/-- **The plans of the tensor reductions have at most `p^{6c}` cosets** at a comparison
satisfying the invariant, for Steps T0, T2, T3 `t0` meeting `W13Glue.T0Spec` and `T0Count`, Step T1
`W11DeepT.t1With alg2` and a Step T4 `t4` returning at most one coset (as `W12T.t4With`,
`t4With_count`; the dispatcher uses `W13Glue.t4A`). -/
theorem tStep_count {alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut}
    {t0 : CallSt → Option TCore} {t4 : CallSt → TCore} (h4 : ∀ g, (t4 g).2.1.length ≤ 1)
    {g : CallSt} (hg : TInv R g)
    (h0 : GroupIso.W13Glue.T0Spec R t0 g) (hc : T0Count t0 g) {pl : TPlan}
    (hpl : (GroupIso.W11DeepT.tStep (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2)
      t4) g).1 = some pl) :
    pl.1.length ≤ pOf g ^ (6 * minDim g) := by
  have hp1 : 1 ≤ pOf g := hg.ok.1.1.one_lt.le
  unfold GroupIso.W11DeepT.tStep at hpl
  rcases ez : GroupIso.W11DeepT.zeroT g with _ | a
  swap
  · rw [ez] at hpl; simp at hpl
  rw [ez, Option.elim_none] at hpl
  obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg ez
  set o := GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) t4 g with ho
  -- the plan is that of the candidate cosets of `o`
  have hlen : o.1 = none ∧ pl.1.length = o.2.1.length := by
    unfold GroupIso.W11DeepT.locOf at hpl
    rcases e : o.1 with _ | a
    · rw [e, Option.elim_none] at hpl
      unfold GroupIso.W11DeepT.locT at hpl
      split_ifs at hpl with h
      rw [Option.some.injEq] at hpl
      subst hpl
      exact ⟨rfl, by simp [GroupIso.W11DeepT.planT]⟩
    · rw [e] at hpl; simp at hpl
  rw [hlen.2]
  unfold GroupIso.W12Glue.coreOf at ho
  rcases e0 : t0 g with _ | o0
  · rw [e0, Option.elim_none] at ho
    obtain ⟨h01, h02⟩ := (h0 hx hy).2 e0
    rw [minDim_eq_d0 h01 h02]
    rcases e1 : GroupIso.W11DeepT.t1With alg2 g with _ | o1
    · rw [e1, Option.elim_none] at ho
      rw [ho]
      exact (h4 g).trans (Nat.one_le_pow _ _ hp1)
    · rw [e1, Option.elim_some, id] at ho
      rw [ho] at hlen ⊢
      exact (t1_count hg e1 hlen.1).trans (Nat.pow_le_pow_right hp1 (by omega))
  · rw [e0, Option.elim_some, id] at ho
    rw [ho] at hlen ⊢
    exact hc hx hy o0 e0 hlen.1

/-- **The children of the tensor reductions keep the argument dimensions**: the restricted
comparisons `W11DeepT.qT` have the argument spaces of the call, and the trivial fibres have zero
arguments. -/
theorem tStep_kidsDim (core : CallSt → TCore) (g : CallSt) :
    KidsDim R (GroupIso.W11DeepT.tStep core) GroupIso.W11DeepT.fibT g := by
  intro pl hpl
  refine ⟨fun j hj i hi => ?_, fun j hj a gs _ i hi => ?_⟩
  · unfold GroupIso.W11DeepT.tStep at hpl
    rcases ez : GroupIso.W11DeepT.zeroT g with _ | a
    swap
    · rw [ez] at hpl; simp at hpl
    rw [ez, Option.elim_none] at hpl
    unfold GroupIso.W11DeepT.locOf at hpl
    rcases e : (core g).1 with _ | a
    · rw [e, Option.elim_none] at hpl
      unfold GroupIso.W11DeepT.locT at hpl
      split_ifs at hpl with h
      rw [Option.some.injEq] at hpl
      subst hpl
      have hj' : j < (core g).2.1.length := by simpa [GroupIso.W11DeepT.planT] using hj
      rw [(GroupIso.W11DeepT.planT_getD hj').1, GroupIso.W11DeepT.qT_d _ hi]
    · rw [e] at hpl; simp at hpl
  · have : (GroupIso.W11DeepT.fibT (g, j, (a, gs))).1.d i = 0 := by
      simp only [GroupIso.W11DeepT.fibT, trivInst, QTMTInst.d]
      interval_cases i <;> rfl
    rw [this]; exact Nat.zero_le _

end GroupIso.W14Run
