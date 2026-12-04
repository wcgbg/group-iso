import GroupIso.Deg2.Ctrl.EvalSplit
import GroupIso.Deg2.Ctrl.EvalFlag
import GroupIso.Deg2.Ctrl.EvalPrep
import GroupIso.Deg2.Ctrl.EvalRoot

/-!
# `transport:tree-general` on the evaluation problem: the root call and the steps

`transport:tree-general` (proof of `transport:tree-general`) and `transport:degree-two-evaluation` (its use in the proof of
`transport:degree-two-evaluation`). The recursion `rewrite:common-algorithm` with position set
`[r]` is run on an instance of `quadratic:evaluation-problem` as root call, with the original
modules active and the catalogue modules and semilinear lines that occur in the tensor module
auxiliary (each adjoined once in total, duals through the dual flag of the factor; a catalogue
module or line that occurs in no summand stays formally active, which changes no summand). Its
local step is only
known on the calls with at most two active factors per summand (`ActiveLe2`, `LocalOK2`), so the
recursion needs:

* `eval_root`: the root call, with its invariants (`Pre`) for the root parameters `evalPar`, at
  most two active factors per summand, and its answers answers for the instance (proved in
  `Deg2/Ctrl/EvalRoot*.lean`, from the change of basis of `Deg2/Ctrl/EvalBasis.lean`);
* `step_flag_act`, `step_prepare_act`, `step_split_act`: steps R1, R2, R3 of
  `rewrite:common-algorithm` with the specifications of `Alg.step_flag`, `Alg.step_prepare`,
  `Alg.step_split`, which in addition never increase the number of active factors of a summand:
  every call they create from a call with at most two active factors per summand has at most two
  active factors per summand (`transport:degree-two-evaluation`: "R1 replaces active factors by composition
  factors, R2 keeps them in natural coordinates or gives them auxiliary presentations, and R3 only
  selects summands of auxiliary factors"). They are proved from the algorithms of the three steps
  (`Deg2/Ctrl/EvalFlag.lean`, `EvalPrep.lean`, `EvalSplit.lean`); step R2 rests on the sub-steps
  of `Alg.step_prepare` (`W3Convert.conv_layers`, `W3Convert.conv_altPres`,
  `thm:alternating-dominant-actions`).

The recursion itself, with the invariant `ActiveLe2`, is `W4Eval.solve_correct_inv`
(`Deg2/Ctrl/EvalEngine.lean`); `tree_general_eval` is assembled in `Deg2/Ctrl/Tree.lean`.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.W3Eval Turing.MultiTapeTM

/-- **The root call of `transport:tree-general` on the evaluation problem** (`transport:tree-general`, with the root of `rewrite:common-algorithm`, `deg2:quotient-affine-data`, and the recursive data of
`quadratic:recursive-data`, `transport:group-structure-recursive-data`). From a valid instance of `quadratic:evaluation-problem`,
compute the root call: the instance with the budget
`budget^{rκ}`, the original modules `V_1, …, V_s` active, and the catalogue modules and
semilinear lines auxiliary ("The argument modules enter with their specified decompositions;
they are not reclassified as unrestricted active factors", `transport:degree-two-evaluation`): each catalogue module
`R_t` is written in a basis adapted to its decomposition `⊕_α R_{t,α}`, so that its summands are
coordinate blocks (the representing matrices and the vectors of `N`, `P`, `c`, `x`, `y`
transformed accordingly), a semilinear line is one block, and each such module that occurs in the
tensor module is selected with all its summands in every position where it occurs ("Adjoin each
catalogue module and the required duals to the formal representation list, at most once per
position", `transport:tree-general`; here each module is adjoined once in total and a dual is a factor with
its dual flag set, which `BookOK.uniq` allows; a catalogue module or line that occurs in no
summand keeps kind `0`). For every `κ ≥ 1`, `c_stab ≥ β + 2` (the summand-stabilizer images of
the catalogue have order at most `p^{β d}`, `evaluation:controlled-catalogue`; a
semilinear line image at most
`e (p^e - 1) < p^{2e}`, `transport:joint-core`) and `C_* ≥ C` (the alternating-dominance bound `p^{C d}` of
the catalogue gives `transport:hereditary`, `transport:alternating-dominance-inherited-control`), the root call satisfies the invariants
`Pre` for the parameters `evalPar` and has at most two active factors per summand, and its
complete answers are complete answers for the instance (the coordinate change is an equivariant
isomorphism of the tensor modules, so the group and the transporter are unchanged). The root call
is `rootE` (`Deg2/Ctrl/EvalRootDef.lean`); proved by `pre_rootE`, `activeLe2_rootE` and
`spec_of_post_rootE` (`Deg2/Ctrl/EvalRoot.lean`). -/
theorem eval_root (r κ β : ℕ) (hr : 2 ≤ r) (kap : ℕ) (hkap : 1 ≤ kap) :
    ∃ root : EvalQTMTInst → CallSt, ComputableInPolyTime root EvalQTMTInst.enc encCallSt ∧
      ∀ C cstab Cstar : ℕ, β + 2 ≤ cstab → C ≤ Cstar → ∀ I : EvalQTMTInst, I.Valid r κ β C →
        Pre (root I) (evalPar r kap cstab Cstar I) ∧ ActiveLe2 (root I) ∧
          ∀ out, Post (root I) (evalPar r kap cstab Cstar I) out → I.base.SpecFp out :=
  ⟨rootE r kap, rootE_pt r kap, fun _ _ _ hcs hC _ hI =>
    ⟨pre_rootE hI.toAny hkap (by omega) hcs hC, activeLe2_rootE hI,
      fun _ h => spec_of_post_rootE hI.toAny hkap (by omega) hcs hC h⟩⟩

/-- **Step R1 keeps at most two active factors per summand** (step R1 of
`rewrite:common-algorithm`, `rewrite:step-flag`, with the specification of `Alg.step_flag`; `transport:degree-two-evaluation`: "R1 replaces active factors by composition factors"). There is an R1 step meeting the
specification of `Alg.step_flag` such that, on a call with at most two active factors per summand,
the quotient calls, the fibre calls (after a complete nonempty quotient answer) and the
single-grade call have at most two active factors per summand. Proved with the algorithm of
`Alg2.step_flag'` (`R1.findR1`, `Alg2.fibCall`): the quotient and fibre calls keep the tensor
structure and the bookkeeping, and the single grade keeps the kinds (`activeLe2_findR1`). -/
theorem step_flag_act (r : ℕ) (hr : 2 ≤ r) : ∃ (flag : CallSt → Option Plan × CallSt) (q : QAlg)
    (fa : FAlg),
    ComputableInPolyTime flag encCallSt (encPair (encOption encPlan) encCallSt) ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 1 ≤ mOf f →
      ((∀ pl, (flag f).1 = some pl → SplitOK R f pl q fa ∧ SplitW R f pl q fa 1 1 ∧
        pl.1.length = 1 ∧ 1 ≤ mOf (q (f, pl, 0)) ∧ mOf (q (f, pl, 0)) < mOf f) ∧
      ((flag f).1 = none → FlagSingle R f (flag f).2)) ∧
      (ActiveLe2 f →
        (∀ pl, (flag f).1 = some pl → ∀ j < pl.1.length, ActiveLe2 (q (f, pl, j)) ∧
          ∀ a gs, Post (q (f, pl, j)) R (some (a, gs)) → ActiveLe2 (fa (f, pl, j, (a, gs)))) ∧
        ((flag f).1 = none → ActiveLe2 (flag f).2)) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  have hm' : Alg2.MembOK' memb := fun G σ hG hσ => hmemb G σ hG hσ
  have hfib : ∀ R : RootPar, ∀ f F a gs, Pre f R → Alg2.FibHyp R f F a gs →
      Alg2.FibOK R f F a gs (Alg2.fibCall memb (f, F, (a, gs))) :=
    fun R f F a gs hf hF => Alg2.fibCall_ok hm' hf hF
  refine ⟨Alg2.flagOf (R1.findR1 r), Alg2.q1Of, Alg2.f1Of (Alg2.fibCall memb),
    Alg2.flagOf_polyTime (R1.findR1_polyTime r), Alg2.q1Of_polyTime,
    Alg2.f1Of_polyTime (Alg2.fibCall_polyTime hmembPT), fun R hR hB f hf hm => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro pl hpl
    obtain ⟨hsome, -⟩ := R1.findR1_spec hR (by omega) hB hf hm
    unfold Alg2.flagOf at hpl
    cases hF : (R1.findR1 r f).1 with
    | none => rw [hF] at hpl; simp at hpl
    | some F =>
      rw [hF] at hpl
      simp only [Option.elim_some, Option.some.injEq] at hpl
      subst hpl
      exact Alg2.flag_split hfib hf (hsome F hF)
  · intro hnone
    obtain ⟨-, hnone'⟩ := R1.findR1_spec hR (by omega) hB hf hm
    unfold Alg2.flagOf at hnone ⊢
    cases hF : (R1.findR1 r f).1 with
    | none => exact hnone' hF
    | some F => rw [hF] at hnone; simp at hnone
  · intro ha
    refine ⟨fun pl hpl j _ => ?_, fun hnone => ?_⟩
    · unfold Alg2.flagOf at hpl
      cases hF : (R1.findR1 r f).1 with
      | none => rw [hF] at hpl; simp at hpl
      | some F =>
        rw [hF] at hpl
        simp only [Option.elim_some, Option.some.injEq] at hpl
        subst hpl
        exact ⟨ha, fun _ _ _ => ha⟩
    · unfold Alg2.flagOf at hnone ⊢
      cases hF : (R1.findR1 r f).1 with
      | none => exact activeLe2_findR1 hf hm ha hF
      | some F => rw [hF] at hnone; simp at hnone

/-- **Step R2 keeps at most two active factors per summand** (step R2 of
`rewrite:common-algorithm`, `rewrite:step-evaluate`, with the specification of `Alg.step_prepare`;
`transport:degree-two-evaluation`: "R2 keeps them in natural coordinates or gives them auxiliary
presentations"). There is an R2 step meeting the specification of `Alg.step_prepare` whose output
has at most two active factors per summand whenever its input has. Proved (`step_prepare_act'`)
with the algorithm of `R2.step_prepare'`, whose conversion keeps at most two active factors per
summand for any presentations (`activeLe2_convAlg`); it rests on the sub-steps of
`Alg.step_prepare`. -/
theorem step_prepare_act (r : ℕ) (hr : 2 ≤ r) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ a cst c₁ : ℕ,
    ∃ prep : CallSt → CallSt, ComputableInPolyTime prep encCallSt encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Cstar = Cstar → a + 1 ≤ R.kap → c₁ ≤ R.cstab → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → 1 ≤ mOf f →
          PrepOK R a cst f (prep f) ∧ (ActiveLe2 f → ActiveLe2 (prep f)) :=
  step_prepare_act' r hr

/-- **Step R3 keeps at most two active factors per summand** (step R3 of
`rewrite:common-algorithm`, `rewrite:step-split`, with the specification of `Alg.step_split`;
`transport:degree-two-evaluation`: "R3 only selects summands of auxiliary factors"). There is an R3 step
meeting the specification of `Alg.step_split` such that, on a call with at most two active factors
per summand, the quotient calls and the fibre calls (after a complete nonempty quotient answer)
have at most two active factors per summand. Proved with the algorithm of `Alg2.step_split'`,
whose children are label projections (`activeLe2_lblCall`). -/
theorem step_split_act (r : ℕ) (hr : 2 ≤ r) : ∃ (split : CallSt → Plan) (q : QAlg) (fa : FAlg),
    ComputableInPolyTime split encCallSt encPlan ∧
    ComputableInPolyTime q encQIn encCallSt ∧ ComputableInPolyTime fa encFIn encCallSt ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 3 * r ≤ bnum f → 1 ≤ mOf f →
      (SplitOK R f (split f) q fa ∧ SplitW R f (split f) q fa (3 * r - 1) (3 * r) ∧
        (split f).1.length ≤ 2 ^ bnum f) ∧
      (ActiveLe2 f → ∀ j < (split f).1.length, ActiveLe2 (q (f, split f, j)) ∧
        ∀ a gs, Post (q (f, split f, j)) R (some (a, gs)) →
          ActiveLe2 (fa (f, split f, j, (a, gs)))) := by
  obtain ⟨stab, hst_pt, hst⟩ := Alg2.sel_stab r hr
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  have hm : Alg2.MembOK' memb := fun G σ hG hσ => hmemb G σ hG hσ
  refine ⟨Alg2.splitOf stab, Alg2.q3Of stab (Alg3.qsAlg memb r),
    Alg2.f3Of stab (Alg3.fsAlg memb r), Alg2.splitOf_polyTime hst_pt,
    Alg2.q3Of_polyTime hst_pt (Alg3.qsAlg_polyTime hmembPT r),
    Alg2.f3Of_polyTime hst_pt (Alg3.fsAlg_polyTime hmembPT r),
    fun R hR hB f hf hb _ => ⟨?_, fun ha j _ => ⟨?_, fun a gs _ => ?_⟩⟩⟩
  · have ho := hst R hR hB f hf hb
    subst hR
    exact Alg2.split_ok hf hb ho (Alg3.childOK hm hB ⟨hf, ho.i_lt, ho.A_sub, ho.A_nodup,
      ho.gA_perm, ho.gA_mem, ho.gA_len, ho.stab⟩)
  · exact activeLe2_qsAlg (Alg3.planOK_of_pre hf) ha _ _
  · exact activeLe2_fsAlg (Alg3.planOK_of_pre hf) ha _ _ _

end GroupIso.Deg2.W4Eval
