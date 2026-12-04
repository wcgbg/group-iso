import GroupIso.ThreeTensor.TTI2.Deep.Img
import GroupIso.ThreeTensor.TTI2.Deep.G1.Main
import GroupIso.ThreeTensor.TTI2.Deep.G4.Main
import GroupIso.ThreeTensor.TTI2.Deep.G5.Faithful
import GroupIso.ThreeTensor.TTI2.Deep.Lists6
import GroupIso.ThreeTensor.TTI2.Deep.G6.Solve
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G6.JInv
import GroupIso.ThreeTensor.TTI2.Deep.G6.Solv
import GroupIso.ThreeTensor.TTI2.Deep.G6.G2Exit
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.T
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerRun
import GroupIso.ThreeTensor.TTI2.Deep.G7.Main
import GroupIso.ThreeTensor.TTI2.Deep.W14Run.Local
import GroupIso.ThreeTensor.TTI2.Deep.W15Glue.Local
import GroupIso.ThreeTensor.TTI2.Deep.W16RunFacts.Ker
import GroupIso.ThreeTensor.TTI2.Deep.W17Nu.Basic
import GroupIso.ThreeTensor.TTI2.Deep.W17Nu.Bridge
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.T1
import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Kids
import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Nat
import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.T2

/-!
# The steps of Algorithm `tensor:algorithm` with their cost bounds for fixed reference dimensions

`tensor:algorithm` (Steps G1, G2, G4–G7, T0–T4), `tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`) and
`tensor:recursive-call-bounds` (proof of `tensor:recursive-call-bounds-proof`, with `tensor:g7-image-budget`,
`tensor:paying-repeated-choices-marked-images`, and `tensor:group-local-bounds`, `tensor:group-reduction-proof`).

`deep_steps` states what the paper proves about the steps of the recursion that need structure
theory: their correctness on the calls of a run (Propositions
`tensor:group-reduction` and `tensor:tensor-reduction`), the progress made by the children of
Steps G5–G7 and T0–T4 (`G5Keep`, `G5Shape`: the outcomes (ii) of both propositions), and part
(ii) of `tensor:recursive-call-bounds` for every segment of calls with fixed reference dimensions
(`SegLists`). Parts (i) and (iii) of that lemma are proved from the shapes of the steps
(`W3Deep.segWork`, `TTI2/Deep/Count.lean`), and `tensor_deep` (`TTI2/Deep/Main.lean`) by the
argument of `tensor:algorithm-running-time` (`tensor:cost-recursion`).

`deep_steps` is proved from Step G1, which is constructed and proved in `TTI2/Deep/G1/`
(`W4Deep.g1_spec`, `tensor:G1`), and `deep_rest`: the other steps and the cost bound, for
the dispatcher with this Step G1. `deep_rest` is proved from Step G4, constructed and proved in
`TTI2/Deep/G4/` (`W5Deep.g4_spec`, `tensor:group-reductions`), and `deep_after_g4`: Steps G2
(presentation), G5–G7, T0–T4 and the cost bound, for the dispatcher with these Steps G1 and G4.
`deep_after_g4` is proved from Step G5, constructed and proved in `TTI2/Deep/G5/`
(`W6Deep.g5_spec`, `tensor:G5`), and `deep_after_g5`: Steps G2 (presentation), G6, G7,
T0–T4 and the cost bound, for the dispatcher with these Steps G1, G4 and G5 (`g5With`,
`DeepOK6`). Fixing Steps G1, G4 and G5 fixes the layer comparisons they build in the Kronecker
coordinates of `Z`, which the later steps read (the reason given in the module docstring of
`TTI2/Steps.lean` why the steps were provided together).

`deep_after_g5` is proved from the orbit bound of Step G5 (`W7Deep.orbL5_le_pow`,
`tensor:balanced-subspace`; so the test of Step G5 is the paper's,
`W7Deep.test5_iff_paper`), the payment of the subspace orbits of Steps G4 and G5 in part (ii) of
`tensor:recursive-call-bounds` (`W7Deep.segLists_of_six`, `tensor:g7-image-budget`), both proved in
`TTI2/Deep/G5/OrbitBound.lean` and `TTI2/Deep/Lists6.lean`, and `deep_steps_g6`: Steps G2
(presentation), G6, G7, T0–T4 on the calls on which the paper continues at Step G6, with the cost
bound of their own candidate lists (`DeepOK7`, `W7Deep.SegLists6`).

`deep_steps_g6` is proved from the construction of Step G6 in `TTI2/Deep/G6/` (`tensor:G6`, `tensor:affine-normalization`): the selected classical product `D` of `thm:large-component`(3) for the
joint action on the three arguments (`W9Deep.dG`), the pairing submodule `J(Z)`
(`W9Deep.jBasis`), the change of origin `b` (`W9Deep.bVec`) and the translated comparison
`(tensor:origin-update)` (`W9Deep.tCall`, polynomial-time, valid, with the transporter of the call:
`W9Deep.tCall_polyTime`, `W9Deep.tinv_tCall`, `W9Deep.tr_tCall`), and `deep_steps_g7`: Steps G2
(presentation), G7 and T0–T4 on the translated comparison and the cost bound of the candidate
lists (`DeepOK8`).

`deep_steps_g7` is proved from the input condition of Step G7 (`W10Deep.G7Input`, `tensor:G7`: `J(Z)` is `H`-invariant and every translation `c_h^b`, `h ∈ H`, of the translated
comparison lies in `J(Z)`), which holds on the calls reaching Step G6 once the system of Step G6
is solvable (`W10Deep.g7Input_of`, `TTI2/Deep/G6/JInv.lean`, `tensor:pairing-map-its-parameters`, `tensor:change-origin-h`;
with the lifts of generators of `D` as joint matrices of elements of `H`, `W10Deep.lift_blocks`,
the trivial action of `O_p(H)` on the irreducible arguments, `W10Deep.opc_blocks`, and the
`H`-invariance of the invariant pairings, `W10Deep.bSp_inv`), and `deep_steps_g8`: the solvability of the system of Step G6
(`tensor:affine-normalization`), Steps G2 (presentation), G7 and T0–T4 on the translated
comparison under the input condition of Step G7, and the cost bound of the candidate lists
(`DeepOK9`).

`deep_steps_g8` is proved from three parts:

* (i) `W11Deep.g2_exit` (`TTI2/Deep/G6/G2Exit.lean`, proved from `W11DeepG2.step_G2_pres`): Step
  G2 (presentation) with the exit property of `tensor:degree-two-exit`: when it finds no presentation on a call with irreducible primitive arguments that
  lists its original spaces (`W11DeepG2.OrigListed`), all three arguments have a large classical
  component (`W11Deep.G2ExitOK`, `W11Deep.G2Exit`). That the calls of a run list their original
  spaces is proved together with the invariant along the run (`reach_tinv_origInv`, with the
  invariant `W12Glue.OrigInv` of `TTI2/Deep/W12Glue/Orig.lean`);
* (ii) `W11Deep.g6_solvable` (`TTI2/Deep/G6/Solv.lean`): on these calls, if the translations of
  the kernel of the action on the arguments lie in `J(Z)` (`W11Deep.KerTrans`), the system of
  Step G6 is solvable (`tensor:change-origin-h`); proved from `H¹(D, Z/J(Z)) = 0` and
  `(Z/J(Z))^D = 0` (the elementary sub-step `W11Deep.g6_cubic`, `tensor:cubic-cohomology`), by
  the argument of `tensor:change-origin-h` and the completeness of the linear solver;
* (iii) `g7_steps`: for the dispatcher with any presentation step having the exit property, the
  restriction of the translations to the kernel on the calls of a run (`struct:flag-translations`
  and `tensor:insertion-support`(ii), `tensor:restriction-c-r`), Steps G7 and T0–T4, the original
  spaces carried by their children, and the cost bound of the candidate lists (`G7OK`). It is
  proved (wave 12) from `g7_run`, with the proved Step T1 (`W11DeepT.t1With`, through an algorithm
  of `transport:degree-two-evaluation`) and the proved local step of the tensor reductions
  (`W11DeepT.tStep`) plugged in (`TTI2/Deep/W12Glue/G7.lean`): `g7_run` provides Step G7
  (`G7Loc`), Steps T0, T2–T4 (`W12Glue.TSpec`) and the facts about the calls of a run (`RunOK`: the
  kernel translations, the action through the original spaces, and the cost lists).

`g7_run` is proved (wave 13) from the algorithmic sub-step `g7_core_run`: Step G7 is the step of
`TTI2/Deep/G7/` (`W12G7.ordOf core`: the ordinary test and the direct test (ii) of
`tensor:affine-direct-exits`, then the remaining alternatives `core`, `g7Loc_of_core`); Step T4 is
the proved `W13Glue.t4A` (`TTI2/Deep/T/T4.lean`, with the cited algorithm of [IQS18],
`W13Glue.tSpec_t4A`); and the facts `RunOK.fac`, `RunOK.trans` (the actions on the arguments and
the translations are determined by the action on the original spaces, `tensor:state`) are
proved along the run from the invariant `W13Glue.KerI` (`reach_inv_ker`, `TTI2/Deep/W13Glue/`).
`g7_core_run` asserts the remaining alternatives of Step G7 and Steps T0, T2, T3 with local
specifications (`W12G7.CoreOK7`, `W13Glue.T0Spec`, the original spaces, the invariant `KerI` and
no larger argument dimensions for the children of Step G7, at most `p^{6c}` cosets for Step T0,
`W14Run.KidsDim`, `W14Run.T0Count`), together with the remaining facts about the runs
(`RunCore`: the kernel translations, and the charges of the lists in the measure `ν`).

`g7_core_run` is proved (wave 15) from the case analysis of `tensor:affine-reduction` with its
charges (`W14G7P.g7_alt_paper`, `TTI2/Deep/G7P/`; `core = W14G7P.coreOfAlt alt`), Step T0 with
Steps T2, T3 and its charges (`W14T23.t0_exists`, `TTI2/Deep/T/T0Full.lean`), the local conditions
`W14Run.KidsDim` and `W14Run.T0Count` from them (`TTI2/Deep/W15Glue/Local.lean`), and
`g7_run_facts`: `RunCore` for the dispatcher built from any algorithms `alt`, `t0` meeting these
local specifications (the kernel translations, `tensor:restriction-c-r`, and the charges
`W14Run.NuRun` along the segments, `tensor:g7-image-budget`).

`g7_run_facts` is proved (wave 16) from two statements: the kernel translations from the local
statement `W16RunFacts.kerTrans_local` (`TTI2/Deep/W16RunFacts/Ker.lean`: on a call with the
invariants `TInv`, `W12Glue.OrigInv`, `W16RunFacts.OrigEq` and `W13Glue.KerI` reaching Step G6;
proved from the elementary sub-step `W16RunFacts.kerComm_local`, the translations of the
commutators of `D̂` with the kernel, by `(Z/J(Z))^D = 0`), through the run induction `reach_inv_ker_loc` (the invariants `TInv`, `OrigInv`,
`OrigEq`, `KerI` along the run, with `KerTrans` obtained locally on the way), and
`g7_nu_run`: the charges `W14Run.NuRun`.

`g7_nu_run` is proved (wave 17) by the case analysis of the lists of Steps G7 and T0–T4 at a call
`h` with a list below which another list lies in its segment: such a list is the high-rank marked
family of Step G7 (`W14G7P.NuCharge`) or an outcome of Step T1 (at `h` or at the permuted call of
Step T0); a list of at most one coset or a complete answer is excluded by the count, a tuple choice
by `W17Nu.tuple_final`, and a trivial fibre has no list below it (`W17Nu.segPath_leaf`). The
charges then follow from the decrease of `W14G7P.nuSel` at the children (`W14G7P.NuCharge`, and
`W17Nu.t1_progress` for Step T1), the monotonicity of `nuSel` from a child of `h` to `g`
(`W17Nu.seg_types`, which also gives the merging of the types), and the equality of the two forms of
`ν` on the calls reaching Step G6 (`W17Nu.nu_eq_nuSel`, proved in `TTI2/Deep/W17Nu/Bridge.lean` from
`W13Cover.arg_D` and the Jordan–Hölder argument of `TTI2/Deep/W17Nu/Types.lean`). The calls of a
run with lists are inputs of Step G7 (`W17Nu.g7In_run`). `W17Nu.t1_progress` is proved (wave 18)
in `TTI2/Deep/W18Nu/` (`W18Nu.t1_progress_of`: the Jordan–Hölder bound `W18Nu.nuSel_qT_le` of
`tensor:g7-offdiagonal-progress`). `W17Nu.seg_types` is proved (wave 19)
from `W17Nu.seg_restr` (the calls along a segment are restrictions, `W19Nu.Restr`), the merging of
the types under restriction (`W19Nu.sameType_restr`, `TTI2/Deep/W19Nu/`) and `W17Nu.seg_nu`
(`nuSel` does not increase below a list), which is proved (wave 20) from
`W20Cent.nuSel_le_of_restr` (`tensor:g7-centralizer-progress`, for restrictions;
`TTI2/Deep/W20Cent/`). `W17Nu.tuple_final` is proved (wave 20) from its two parts
`W17Nu.tuple_final_g7` (a bad-tuple family of Step G7 is final, from `W20Cent.natSmall_restr`) and
`W17Nu.tuple_final_t2` (a same-type tuple choice of Step T2 is final, `tensor:g7-image-budget`, from
`W20Cent.natSmall_t2`, `tensor:field-quotient-alternative`(ii) for the test of Step T2, and
`W20Cent.natSmall_restr`).

Part (ii) is stated along paths, as in the paper, and not step by step: the contraction lists of
Steps G7(b), T1 and T2 are paid for by a path argument (`tensor:g7-image-budget`) in the measure `ν`
of the distinct selected natural types (`tensor:tensor-details`), defined from the selected classical
product of `thm:large-component` on the current group (computed by Step G6, `W9Deep.dG`). Since wave
14, `ν` is defined (`W14Run.nu`, `TTI2/Deep/W14Run/Nu.lean`) and the path argument is proved
(`W14Run.segLists6_of_nu`, `TTI2/Deep/W14Run/Path.lean`) from the counts of the lists (`p^{6c}`,
`W14Run.CountRun`), the argument dimensions of the children (`W14Run.DimRun`) and the charges
`W14Run.NuRun` (types only merge; a list followed by another list in its segment is a high-rank
choice paid by the decrease of `ν`), which `g7_nu_run` proves (`RunCore.nu`); see also the module
docstring of `TTI2/Steps.lean`. The subspace orbits of Steps G4 and G5 need no `ν`: they are paid
by the dimension loss at the next reset, and this part is proved.
-/

namespace GroupIso.ThreeTensor.W3Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn encTLoc encFibIn plQ IsRoot)
open GroupIso.ThreeTensor.TTI2

/-- **The children of a plan of Steps G5–G7 and T0–T4 make progress** (the outcomes (ii) of
`tensor:group-reduction`, and of `tensor:tensor-reduction`; `tensor:balanced-subspace`, and `tensor:affine-reduction`): every
quotient call either meets `(tensor:smaller-call)` for the reference dimensions (and is passed
to Step G3), or keeps the argument dimensions at most those of the call, carries its original
spaces (`CarriesOrig`), and its group acts on them through a subgroup of at most half the order
of the image of the group of the call (`H' < H`, `|H'| ≤ |H|/2` for the matrix groups on the
original spaces); every fibre call after a complete answer meets `(tensor:smaller-call)` (a layer
of the split of Step G5) or has `N = 0` (the trivial fibre of a candidate coset). -/
def G5Shape (R : TRoot) (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (f : CallSt) : Prop :=
  ∀ pl, (g5 f).1 = some pl →
    (∀ j < pl.1.length, SmallerNow (plQ f pl j) ∨
      ((∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧ CarriesOrig R f (plQ f pl j) ∧
        2 * imgCard R f (grp (plQ f pl j) R.m) ≤ origCard R f)) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      SmallerNow (fib5 (f, j, (a, gs))) ∨ ZeroN (fib5 (f, j, (a, gs)))

/-- **What the paper proves about the steps of a run** for the root parameters `R`, the catalogue
constants `κ`, `β`, the threshold constant `C`, the step algorithms `A`, and the constant `Cb`
of part (ii) of `tensor:recursive-call-bounds`:

* `g2p`: on every call of a run after Step G1 (initialized, `N ≠ 0`, irreducible arguments),
  a presentation returned by `g2p` is a degree-2 presentation with evaluation arguments
  (`G2Pres`; Step G2, `tensor:G2`, and `tensor:degree-two-exit`, `tensor:G2-proof`);
* `g5`: on every call of a run reaching Steps G5–G7 and T0–T4 (`G5Stage`), `g5` returns a correct
  answer or a correct plan (`LocCorrect`; `tensor:group-reduction` and `tensor:tensor-reduction`,
  with Steps G5–G7 and T0–T4, `tensor:algorithm`);
* `keep`, `shape`: on these calls, the children of the plans of `g5` keep the reference
  dimensions and the prime (`G5Keep`; `tensor:the-tensor-reductions`, `tensor:recursive-call-bounds`) and make progress
  (`G5Shape`; the outcomes (ii) of both propositions). With the shapes of Steps G1 and G4
  (`G1Shape`, `G4Shape`), this gives parts (i) and (iii) of `tensor:recursive-call-bounds`
  (`W3Deep.segWork`);
* `lists_init`, `lists_reset`: part (ii) of `tensor:recursive-call-bounds`
  for the segments starting at the comparison called by the first step of an initial call and at
  every call made at Step G3 (`SegLists`). -/
structure DeepOK (R : TRoot) (κ β C : ℕ) (A : Algs) (Cb : ℕ) : Prop where
  g2p : ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J
  g5 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    LocCorrect R (TInv R) A.fib5 f (A.g5 f)
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → G5Keep R A.g5 A.fib5 f
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → G5Shape R A.g5 A.fib5 f
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    SegLists R A Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    SegLists R A Cb (resetChild f)

/-! ### Step G5 fixed -/

/-- **Steps G5–G7 and T0–T4 with Step G5 fixed** to the proved algorithm `W6Deep.g5A C`
(`tensor:G5`, for the threshold constant `C`): the plan of Step G5 if it applies, otherwise
the output of `g6` (Steps G6, G7 and T0–T4, `tensor:algorithm`). -/
noncomputable def g5With (C : ℕ) (g6 : CallSt → TLoc) (f : CallSt) : TLoc :=
  (GroupIso.W6Deep.g5A C f).elim (g6 f) id

/-- The fibre builder of `g5With`: that of Step G5 (`W6Deep.fib5A C`) if Step G5 applies to the
call, otherwise `fib6`. -/
noncomputable def fib5With (C : ℕ) (fib6 : FibIn → CallSt) (x : FibIn) : CallSt :=
  (GroupIso.W6Deep.g5A C x.1).elim (fib6 x) fun _ => GroupIso.W6Deep.fib5A C x

/-- **What the paper proves about the steps of a run after Step G5**, for the dispatcher `A` whose
Steps G5–G7 and T0–T4 are `g5With C g6` with fibre builder `fib5With C fib6`: the fields of
`DeepOK`, with those about Steps G5–G7 and T0–T4 (`correct`, `keep`, `shape`) restricted to the
calls to which Step G5 does not apply (`W6Deep.g5A C f = none`), where the output is that of `g6`:

* `g2p`: the presentations of Step G2 are correct (as `DeepOK.g2p`);
* `correct`: on every call of a run reaching Steps G5–G7 and T0–T4 to which Step G5 does not apply,
  `g6` returns a correct answer or a correct plan (`LocCorrect`; `tensor:group-reduction` and
  `tensor:tensor-reduction`, with Steps G6, G7 and T0–T4, `tensor:algorithm`);
* `keep`, `shape`: on these calls the children of the plans of `g6` keep the reference dimensions
  and the prime (`G5Keep`) and make progress (`G5Shape`);
* `lists_init`, `lists_reset`: part (ii) of `tensor:recursive-call-bounds` for the segments of the
  whole dispatcher (as `DeepOK.lists_init`, `DeepOK.lists_reset`). -/
structure DeepOK6 (R : TRoot) (κ β C : ℕ) (A : Algs) (g6 : CallSt → TLoc)
    (fib6 : FibIn → CallSt) (Cb : ℕ) : Prop where
  g2p : ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J
  correct : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → LocCorrect R (TInv R) fib6 f (g6 f)
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    G5Keep R g6 fib6 f
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    G5Shape R g6 fib6 f
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    SegLists R A Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    SegLists R A Cb (resetChild f)

/-! ### Congruence of the local specifications in the fibre builder -/

theorem locCorrect_congr {R : TRoot} {Inv : CallSt → Prop} {fib fib' : FibIn → CallSt}
    {f : CallSt} {o : TLoc} (h : ∀ j a gs, fib (f, j, (a, gs)) = fib' (f, j, (a, gs)))
    (ho : LocCorrect R Inv fib f o) : LocCorrect R Inv fib' f o := by
  refine ⟨ho.1, fun pl hpl => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ho.2 pl hpl
  exact ⟨h1, h2, h3, h4, h5, h6, fun j hj a gs hp => by rw [← h j a gs]; exact h7 j hj a gs hp⟩

theorem g5Keep_congr {R : TRoot} {g g' : CallSt → TLoc} {fib fib' : FibIn → CallSt} {f : CallSt}
    (hg : g f = g' f) (h : ∀ j a gs, fib (f, j, (a, gs)) = fib' (f, j, (a, gs)))
    (ho : G5Keep R g fib f) : G5Keep R g' fib' f := by
  intro pl hpl
  rw [← hg] at hpl
  obtain ⟨h1, h2⟩ := ho pl hpl
  exact ⟨h1, fun j hj a gs hp => by rw [← h j a gs]; exact h2 j hj a gs hp⟩

theorem g5Shape_congr {R : TRoot} {g g' : CallSt → TLoc} {fib fib' : FibIn → CallSt} {f : CallSt}
    (hg : g f = g' f) (h : ∀ j a gs, fib (f, j, (a, gs)) = fib' (f, j, (a, gs)))
    (ho : G5Shape R g fib f) : G5Shape R g' fib' f := by
  intro pl hpl
  rw [← hg] at hpl
  obtain ⟨h1, h2⟩ := ho pl hpl
  exact ⟨h1, fun j hj a gs hp => by rw [← h j a gs]; exact h2 j hj a gs hp⟩

/-! ### The orbit bound of Step G5 and the subspace orbits in the cost argument -/

/-- **What the paper proves about Steps G6, G7 and T0–T4**, for the dispatcher `A` whose Steps
G5–G7 and T0–T4 are `g5With C g6` with fibre builder `fib5With C fib6`, once the orbit bound of
Step G5 (`W7Deep.orbL5_le_pow`, `tensor:balanced-subspace`) and the payment of the subspace orbits
of Steps G4 and G5 (`W7Deep.segLists_of_six`, `tensor:g7-image-budget`) are proved:

* `g2p`: the presentations of Step G2 are correct (as `DeepOK.g2p`);
* `correct`, `keep`, `shape`: as in `DeepOK6`, on the calls of a run reaching Steps G5–G7 and T0–T4
  to which Step G5 does not apply and, in addition, on which no argument meets the paper's
  condition of Step G5 (`W7Deep.G5Paper`; for `C ≥ 17` this follows from the first,
  `W7Deep.not_paper_of_none`): these are the calls on which the paper continues at Step G6;
* `lists_init`, `lists_reset`: part (ii) of `tensor:recursive-call-bounds` for the candidate
  lists of Steps G6, G7 and T0–T4 alone (`W7Deep.SegLists6`: along a path in the segment, their
  product up to a call `g` is at most `p^{Cb Σ_i a_i}`, and at most
  `p^{Cb (Σ_i (a_i - dim A_i(g)) + min_i a_i)}` if the local step of `g` is a reset at Step G3 or
  a subspace orbit of Step G4 or G5), for the segments starting at the comparison called by the
  first step of an initial call and at every call made at Step G3. -/
structure DeepOK7 (R : TRoot) (κ β C : ℕ) (A : Algs) (g6 : CallSt → TLoc)
    (fib6 : FibIn → CallSt) (Cb : ℕ) : Prop where
  g2p : ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J
  correct : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
    LocCorrect R (TInv R) fib6 f (g6 f)
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → G5Keep R g6 fib6 f
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → G5Shape R g6 fib6 f
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    GroupIso.W7Deep.SegLists6 R A C Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    GroupIso.W7Deep.SegLists6 R A C Cb (resetChild f)

/-! ### The origin update of Step G6 fixed -/

/-- **Steps G6, G7 and T0–T4 with the origin update of Step G6 fixed** (`tensor:G6`): the
output of `g7` (Steps G7 and T0–T4, `tensor:algorithm`) at the comparison after the change of
origin of Step G6 (`W9Deep.tCall C f`, `(tensor:origin-update)`). -/
noncomputable def g6Of (C : ℕ) (g7 : CallSt → TLoc) (f : CallSt) : TLoc :=
  g7 (GroupIso.W9Deep.tCall C f)

/-- The fibre builder of `g6Of`: that of `g7` at the comparison after the change of origin. -/
noncomputable def fib6Of (C : ℕ) (fib7 : FibIn → CallSt) (x : FibIn) : CallSt :=
  fib7 (GroupIso.W9Deep.tCall C x.1, x.2)

/-- A plan at the translated comparison whose children make progress relative to it makes
progress relative to the call (the translated comparison has the dimensions, the bookkeeping, the
group and the original spaces of the call, and its transporter). -/
theorem g5Shape_tCall {R : TRoot} {C : ℕ} {g7 : CallSt → TLoc} {fib7 : FibIn → CallSt}
    {f : CallSt} (ht : tr (GroupIso.W9Deep.tCall C f) R.m = tr f R.m)
    (h : G5Shape R g7 fib7 (GroupIso.W9Deep.tCall C f)) :
    G5Shape R (g6Of C g7) (fib6Of C fib7) f := by
  set g := GroupIso.W9Deep.tCall C f with hgdef
  intro pl hpl
  obtain ⟨h1, h2⟩ := h pl hpl
  have hq : ∀ j, plQ g pl j = plQ f pl j ∨ (plQ g pl j = g ∧ plQ f pl j = f) := by
    intro j
    by_cases hj : j < pl.2.length
    · exact Or.inl (GroupIso.W9Deep.plQ_transfer hj)
    · right
      simp only [plQ, List.getD_eq_default _ _ (Nat.le_of_not_lt hj), and_self]
  refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
  · rcases hq j with e | ⟨e1, e2⟩
    · rw [← e]
      rcases h1 j hj with hs | ⟨hd, hc, hcard⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hd, ⟨hc.len, hc.field, hc.dim, hc.le, hc.act⟩, hcard⟩
    · rw [e2]
      rcases h1 j hj with hs | ⟨hd, hc, hcard⟩
      · rw [e1] at hs; exact Or.inl hs
      · rw [e1] at hd hc hcard
        exact Or.inr ⟨hd, ⟨hc.len, hc.field, hc.dim, hc.le, hc.act⟩, hcard⟩
  · refine h2 j hj a gs ?_
    rcases hq j with e | ⟨e1, e2⟩
    · rw [e]; exact hpost
    · rw [e1]; rw [e2] at hpost
      exact (GroupIso.W9Deep.postT_transfer (f := f) (g := g) rfl ht _).2 hpost

/-- **What the paper proves about Steps G7 and T0–T4**, for the dispatcher `A` whose Steps
G5–G7 and T0–T4 are `g5With C (g6Of C g7)` with fibre builder `fib5With C (fib6Of C fib7)`: the
fields of `DeepOK7`, with those about the steps after Step G6 (`correct`, `keep`, `shape`) stated
at the comparison after the change of origin of Step G6 (`W9Deep.tCall C f`), where `g7` runs. -/
structure DeepOK8 (R : TRoot) (κ β C : ℕ) (A : Algs) (g7 : CallSt → TLoc)
    (fib7 : FibIn → CallSt) (Cb : ℕ) : Prop where
  g2p : ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J
  correct : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
    LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f))
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → G5Keep R g7 fib7 (GroupIso.W9Deep.tCall C f)
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → G5Shape R g7 fib7 (GroupIso.W9Deep.tCall C f)
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    GroupIso.W7Deep.SegLists6 R A C Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    GroupIso.W7Deep.SegLists6 R A C Cb (resetChild f)

/-- **What the paper proves about the system of Step G6 and about Steps G7 and T0–T4**, for the
dispatcher `A` whose Steps G5–G7 and T0–T4 are `g5With C (g6Of C g7)` with fibre builder
`fib5With C (fib6Of C fib7)`: the fields of `DeepOK8`, with

* `solv`: on the calls of a run on which the paper continues at Step G6, the system of Step G6
  is solvable or every listed translation is zero (`W10Deep.G6Solvable`;
  `tensor:affine-normalization`, proof of `tensor:affine-normalization`);
* `correct`, `keep`, `shape`: as in `DeepOK8`, on these calls, under the input condition of
  Step G7 (`W10Deep.G7Input`, `tensor:G7`): `J(Z)` is `H`-invariant and every translation
  `c_h` (`h ∈ H`) of the translated comparison lies in `J(Z)`. On these calls the input condition
  follows from `solv` (`W10Deep.g7Input_of`). -/
structure DeepOK9 (R : TRoot) (κ β C : ℕ) (A : Algs) (g7 : CallSt → TLoc)
    (fib7 : FibIn → CallSt) (Cb : ℕ) : Prop where
  g2p : ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J
  solv : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
    GroupIso.W10Deep.G6Solvable C f
  correct : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
    GroupIso.W10Deep.G7Input C f →
    LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f))
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W10Deep.G7Input C f →
    G5Keep R g7 fib7 (GroupIso.W9Deep.tCall C f)
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W10Deep.G7Input C f →
    G5Shape R g7 fib7 (GroupIso.W9Deep.tCall C f)
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    GroupIso.W7Deep.SegLists6 R A C Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    GroupIso.W7Deep.SegLists6 R A C Cb (resetChild f)

/-- The dispatcher of Steps G1, G4 (`W4Deep.g1A`, `W5Deep.g4A`), with the presentation step `g2p`,
the solving step `g2s`, and Steps G5–G7 and T0–T4 `g5With C (g6Of C g7)` with fibre builder
`fib5With C (fib6Of C fib7)`. -/
noncomputable def dispG7 (C : ℕ) (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
    (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut) (g7 : CallSt → TLoc)
    (fib7 : FibIn → CallSt) : Algs :=
  ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
    g5With C (g6Of C g7), fib5With C (fib6Of C fib7)⟩

/-- **What the paper proves about the calls reaching Step G6 and about Steps G7 and T0–T4**, for
the dispatcher `A` (in `g7_steps`, `dispG7 C g2p g2s g7 fib7`), on the calls of a run on which
the paper continues at Step G6 (`G5Stage`, Step G5 does not apply, `¬ W7Deep.G5Paper`) and whose
three arguments have a large classical component (`W11Deep.G2Exit`, the exit shape of Step G2):

* `kern`: the translations of the elements of `H` acting trivially on the three arguments lie in
  `J(Z)` (`W11Deep.KerTrans`; the restriction of `c` to the kernel, `tensor:restriction-c-r`:
  `struct:flag-translations` and `tensor:insertion-support`(ii)). This is a property of the
  calls of a run (of the way they arise from `(tensor:initial-call)`), so it is stated with the
  steps that make the run;
* `correct`, `keep`, `shape`: as in `DeepOK9`, under the input condition of Step G7;
* `orig`: under the same conditions, the children of `g7` at the translated comparison carry the
  original spaces and keep the bookkeeping, or are fibres with `N = 0` (`W12Glue.OrigKids`;
  `tensor:state`, `tensor:the-tensor-reductions`: the restricted comparisons keep the original group
  representation). With the shapes of Steps G1, G4 and G5 this shows that every call of a run
  lists its original spaces (`reach_tinv_origInv`), which the exit property of Step G2 needs;
* `lists_init`, `lists_reset`: as in `DeepOK9`. -/
structure G7OK (R : TRoot) (C : ℕ) (A : Algs) (g7 : CallSt → TLoc) (fib7 : FibIn → CallSt)
    (Cb : ℕ) : Prop where
  kern : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W11Deep.KerTrans C f
  correct : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
    GroupIso.W11Deep.G2Exit C f → GroupIso.W10Deep.G7Input C f →
    LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f))
  keep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W10Deep.G7Input C f → G5Keep R g7 fib7 (GroupIso.W9Deep.tCall C f)
  shape : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W10Deep.G7Input C f → G5Shape R g7 fib7 (GroupIso.W9Deep.tCall C f)
  orig : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W10Deep.G7Input C f →
    GroupIso.W12Glue.OrigKids R g7 fib7 (GroupIso.W9Deep.tCall C f)
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    GroupIso.W7Deep.SegLists6 R A C Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    GroupIso.W7Deep.SegLists6 R A C Cb (resetChild f)

/-! ### Step G7 and the tensor reductions: interfaces -/

/-- **The input of Step G7** at the call `f` (`tensor:G7`, and the outcomes of Steps G1–G5
that lead to Step G6), for the threshold constant `C`: `f` satisfies the invariant, is
initialized, has `N ≠ 0`, irreducible arguments without permuted decomposition, fails the reset
test, its three arguments are natural modules of large classical components (`W11Deep.G2Exit`) of
multiplicity one (`¬ W7Deep.G5Paper`) on which the group acts through its action on the original
spaces (`W12Glue.ArgFactorAll`, `tensor:state`), and the translated comparison
`W9Deep.tCall C f` of Step G6 has its translations in the `H`-invariant span `J(Z)`
(`W10Deep.G7Input`); Step G5 does not apply (`W6Deep.g5A C f = none`), and the translations are
determined by the action on the original spaces (`W12G7.TransFactor`, `tensor:state`). (The
last two fields were added in wave 13: they are hypotheses of `W12G7.G7Hyp`, the input condition
of the remaining alternatives of Step G7.) -/
structure G7In (R : TRoot) (C : ℕ) (f : CallSt) : Prop where
  tinv : TInv R f
  init : Initialized f
  nz : ¬ ZeroN f
  irr : ∀ k < 3, IrredArg f k
  prim : ∀ k < 3, PrimArg f k
  ns : ¬ SmallerNow f
  exit : GroupIso.W11Deep.G2Exit C f
  np : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k
  fac : GroupIso.W12Glue.ArgFactorAll R f
  inp : GroupIso.W10Deep.G7Input C f
  g5 : GroupIso.W6Deep.g5A C f = none
  trans : GroupIso.W12G7.TransFactor R f

/-- **The specification of Step G7** (`tensor:algorithm`; `tensor:affine-reduction`, and
the proof of `tensor:group-reduction`, `tensor:G7-proof`) at the call `f`, run on the comparison
`g = W9Deep.tCall C f` produced by Step G6, for an algorithm `ord7` returning the ordinary
comparison (exit (c), or `g` itself when it is ordinary) and an algorithm `ex7` with fibre builder
`fibx7` for exits (a) and (b):

* `ord`: an ordinary comparison `ord7 g = some g'` (`tensor:G7`)
  keeps `H`, the argument spaces and the bookkeeping (`W12Glue.SameFrame`), satisfies the
  invariant, has no translations (`W11DeepT.Ordinary`) and has the transporter of `g`;
* `correct`, `keep`, `shape`, `orig`: otherwise the local output `ex7 g` of exits (a) and (b) is
  correct, its children keep the reference dimensions and the prime (`G5Keep`), make progress
  (`G5Shape`: `(tensor:smaller-call)` or a group of at most half the order on the original spaces
  with dimensions that do not increase, `tensor:G7`, `tensor:group-reduction`), and carry the original
  spaces with the bookkeeping of the call (`W12Glue.OrigKids`). -/
structure G7Loc (R : TRoot) (C : ℕ) (ord7 : CallSt → Option CallSt) (ex7 : CallSt → TLoc)
    (fibx7 : FibIn → CallSt) (f : CallSt) : Prop where
  ord : ∀ g', ord7 (GroupIso.W9Deep.tCall C f) = some g' →
    GroupIso.W12Glue.SameFrame (GroupIso.W9Deep.tCall C f) g' ∧ TInv R g' ∧
      GroupIso.W11DeepT.Ordinary g' ∧ tr g' R.m = tr (GroupIso.W9Deep.tCall C f) R.m
  correct : ord7 (GroupIso.W9Deep.tCall C f) = none →
    LocCorrect R (TInv R) fibx7 (GroupIso.W9Deep.tCall C f) (ex7 (GroupIso.W9Deep.tCall C f))
  keep : ord7 (GroupIso.W9Deep.tCall C f) = none → G5Keep R ex7 fibx7 (GroupIso.W9Deep.tCall C f)
  shape : ord7 (GroupIso.W9Deep.tCall C f) = none →
    G5Shape R ex7 fibx7 (GroupIso.W9Deep.tCall C f)
  orig : ord7 (GroupIso.W9Deep.tCall C f) = none →
    GroupIso.W12Glue.OrigKids R ex7 fibx7 (GroupIso.W9Deep.tCall C f)

/-- Step G7 with the tensor reductions, for the algorithms `ord7`, `ex7` of Step G7, the outcome
functions `t0` (Steps T0, T2, T3) and `t4` (Step T4), and Step T1 `W11DeepT.t1With alg2`. -/
noncomputable def g7Full (ord7 : CallSt → Option CallSt) (ex7 : CallSt → TLoc)
    (t0 : CallSt → Option GroupIso.W11DeepT.TCore)
    (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (t4 : CallSt → GroupIso.W11DeepT.TCore) :
    CallSt → TLoc :=
  GroupIso.W12Glue.g7Of ord7 ex7 (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) t4)

/-- **What the paper proves about the calls of a run reaching Step G6**, for the dispatcher `A`:
on the calls of a run on which the paper continues at Step G6, with the exit shape of Step G2,

* `kern`: the translations of the kernel of the action on the arguments lie in `J(Z)`
  (`W11Deep.KerTrans`, `tensor:restriction-c-r`), as in `G7OK.kern`;
* `fac`: the action on each argument is determined by the action on the original spaces
  (`W12Glue.ArgFactorAll`, `tensor:state`: the arguments are subquotients of the original
  spaces with the induced action);
* `trans`: the translations are determined by the action on the original spaces
  (`W12G7.TransFactor`, `tensor:state`);
* `lists_init`, `lists_reset`: part (ii) of `tensor:recursive-call-bounds` for the candidate lists
  of Steps G6, G7 and T0–T4 (`W7Deep.SegLists6`), as in `G7OK`.

`fac` and `trans` are proved for the dispatcher of `g7_run` from the invariant `W13Glue.KerI`
(`reach_inv_ker`); the lists are proved from the charges `RunCore.nu` (`W14Run.segLists6_of_nu`);
`kern` and the charges are the fields of `RunCore`, through `g7_core_run` and `g7_run_facts`
(`kern` from `W16RunFacts.kerTrans_local`, the charges from `g7_nu_run`, proved in wave 17 from the
sub-steps `W17Nu.seg_types`, `W17Nu.tuple_final`, `W17Nu.t1_progress`; the last is proved in
wave 18, the other two in wave 20). -/
structure RunOK (R : TRoot) (C : ℕ) (A : Algs) (Cb : ℕ) : Prop where
  kern : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W11Deep.KerTrans C f
  fac : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W12Glue.ArgFactorAll R f
  trans : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W12G7.TransFactor R f
  lists_init : ∀ f, TInv R f → Reach R A.loc A.fib f → ¬ Initialized f →
    GroupIso.W7Deep.SegLists6 R A C Cb (initChild f)
  lists_reset : ∀ f, TInv R f → Reach R A.loc A.fib f → Initialized f → A.loc f = resetLoc f →
    GroupIso.W7Deep.SegLists6 R A C Cb (resetChild f)

/-- **The facts about the calls of a run that are not proved from the local specifications**
(restated in wave 14):

* `kern`: the field `kern` of `RunOK` (the translations of the kernel of the action on the
  arguments lie in `J(Z)`, `tensor:restriction-c-r`);
* `nu`: the charges of the candidate lists of Steps G6, G7 and T0–T4 along a segment
  (`W14Run.NuRun`, `tensor:g7-image-budget`): for two calls `h`, `g` of the run with lists of at least
  two cosets, `g` below `h` in its segment, the types of the six occurrences (the arguments and
  their formal duals, for the selected classical product) only merge from `h` to `g`
  (`tensor:g7-image-budget`), and the choice at `h` is a high-rank choice with at most `p^{2 c(h)}` cosets and
  `2 c(h) ≤ 256 (ν(h) - ν(g))` (`tensor:g7-image-budget`, `tensor:g7-offdiagonal-progress`; a tuple choice is
  final, `tensor:g7-image-budget`).

The fields `lists_init`, `lists_reset` of `RunOK` (part (ii) of `tensor:recursive-call-bounds` for
these lists, `tensor:paying-repeated-choices-marked-images`) are proved from `nu` and the local charges of `g7_core_run` by
the path argument of `tensor:g7-image-budget` (`W14Run.segLists6_of_nu`, with the constant `1024`).
Until wave 13 they were fields of `RunCore`. The form of the high-rank charge was weakened in
wave 15 (see `W14Run.NuRun`). Since wave 16 `kern` is proved from the local statement
`W16RunFacts.kerTrans_local` along the run (`reach_inv_ker_loc`, in `g7_run_facts`); `nu` is
`g7_nu_run` (proved in wave 17 from the sub-steps `W17Nu.seg_types`, `W17Nu.tuple_final`,
`W17Nu.t1_progress`; the last is proved in wave 18, the other two in wave 20). -/
structure RunCore (R : TRoot) (C : ℕ) (A : Algs) : Prop where
  kern : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W11Deep.KerTrans C f
  nu : GroupIso.W14Run.NuRun R A C

/-- The calls on which Step G7 runs (`W12G7.G7Hyp`) include the input of Step G7 (`G7In`). -/
theorem g7Hyp_of_in {R : TRoot} {C : ℕ} {f : CallSt} (hf : G7In R C f) :
    GroupIso.W12G7.G7Hyp R C f :=
  ⟨hf.tinv, hf.init, hf.nz, hf.irr, hf.prim, hf.ns, hf.g5, hf.np, hf.exit, hf.inp,
    fun ρ hρ σ τ h k hk => hf.fac k hk ρ hρ σ τ h, hf.trans⟩

/-- **The specification of Step G7 from its remaining alternatives** (`tensor:group-reductions`;
`tensor:affine-reduction`, `tensor:what-failed-scalar-test-returns`): for the step `W12G7.ordOf core` (the input itself when
it is ordinary, the comparison of the direct test (ii) of `tensor:affine-direct-exits`, or the
ordinary comparison of `core`) with exits `(core ·).2` and fibre builder `fibC`, if `core` returns
a correct outcome (`W12G7.CoreOK7`) whose exits carry the original spaces (`W12Glue.OrigKids`)
on the calls on which Step G7 runs (`W12G7.G7Hyp`), then Step G7 meets its specification `G7Loc`
on the input of Step G7 (`G7In`). -/
theorem g7Loc_of_core {C : ℕ} {core : CallSt → Option CallSt × TLoc} {fibC : FibIn → CallSt}
    (hcore : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R fibC (GroupIso.W9Deep.tCall C f)
        (core (GroupIso.W9Deep.tCall C f)) ∧
      ((core (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (core g).2) fibC (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R fibC (GroupIso.W9Deep.tCall C f)
            (core (GroupIso.W9Deep.tCall C f)).2)))
    {R : TRoot} {f : CallSt} (hf : G7In R C f) :
    G7Loc R C (GroupIso.W12G7.ordOf core) (fun g => (core g).2) fibC f := by
  have hH : GroupIso.W12G7.G7Hyp R C f := g7Hyp_of_in hf
  have htc : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.tinv C
  have hc := fun hz hx => (hcore R f hH hz hx).1
  refine ⟨fun g' he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · have hO := GroupIso.W12G7.ordOf_ordOK htc hc he
    exact ⟨hO.pts, hO.inv, hO.ord, hO.tr_eq⟩
  · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hc hz hx).loc hn).1
  · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hc hz hx).loc hn).2.1
  · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hc hz hx).loc hn).2.2
  · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hcore R f hH hz hx).2 hn).1

/-- The dispatcher of `g7_core_run`: Steps G1, G4, G5, G6 (`dispG7`), Step G7 from its remaining
alternatives `core` (`W12G7.ordOf core`, exits `(core ·).2`, fibre builder `fibC`), and the tensor
reductions with Step T0 (with Steps T2, T3) `t0`, Step T1 `W11DeepT.t1With alg2` and Step T4
`W13Glue.t4A` (`g7Full`, `W12Glue.fib7Of`). -/
noncomputable def dispCore (C : ℕ) (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
    (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
    (core : CallSt → Option CallSt × TLoc) (fibC : FibIn → CallSt)
    (t0 : CallSt → Option GroupIso.W11DeepT.TCore)
    (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) : Algs :=
  dispG7 C g2p g2s
    (g7Full (GroupIso.W12G7.ordOf core) (fun g => (core g).2) t0 alg2 GroupIso.W13Glue.t4A)
    (GroupIso.W12Glue.fib7Of (GroupIso.W12G7.ordOf core) fibC)

theorem origKids_congr {R : TRoot} {g g' : CallSt → TLoc} {fib fib' : FibIn → CallSt}
    {f : CallSt} (hg : g f = g' f) (h : ∀ j a gs, fib (f, j, (a, gs)) = fib' (f, j, (a, gs)))
    (ho : GroupIso.W12Glue.OrigKids R g fib f) : GroupIso.W12Glue.OrigKids R g' fib' f := by
  intro pl hpl
  rw [← hg] at hpl
  obtain ⟨h1, h2⟩ := ho pl hpl
  exact ⟨h1, fun j hj a gs hp => by rw [← h j a gs]; exact h2 j hj a gs hp⟩

/-- **Step G7 with the tensor reductions at the translated comparison** (`tensor:algorithm`): on
the input of Step G7 (`G7In`), if Step G7 meets its specification (`G7Loc`) and Steps T0, T2–T4
meet theirs on the input of the tensor reductions (`W12Glue.TSpec`), with Step T1
`W11DeepT.t1With alg2`, then the output of `g7Full` at `W9Deep.tCall C f` is correct, its children
keep the bookkeeping and the prime, make progress and carry the original spaces; and if the call
has the invariant `W13Glue.KerI` and the exits of Step G7 preserve it, so do all children. -/
theorem g7Full_spec {R : TRoot} {C C₀ : ℕ} {ord7 : CallSt → Option CallSt} {ex7 : CallSt → TLoc}
    {fibx7 : FibIn → CallSt} {t0 : CallSt → Option GroupIso.W11DeepT.TCore}
    {t4 : CallSt → GroupIso.W11DeepT.TCore} {alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut}
    (halg : ∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    (hT : ∀ g, GroupIso.W12Glue.TIn R C g → GroupIso.W12Glue.TSpec R t0 t4 g)
    {f : CallSt} (hIn : G7In R C f) (hL : G7Loc R C ord7 ex7 fibx7 f) :
    LocCorrect R (TInv R) (GroupIso.W12Glue.fib7Of ord7 fibx7) (GroupIso.W9Deep.tCall C f)
        (g7Full ord7 ex7 t0 alg2 t4 (GroupIso.W9Deep.tCall C f)) ∧
      G5Keep R (g7Full ord7 ex7 t0 alg2 t4) (GroupIso.W12Glue.fib7Of ord7 fibx7)
        (GroupIso.W9Deep.tCall C f) ∧
      G5Shape R (g7Full ord7 ex7 t0 alg2 t4) (GroupIso.W12Glue.fib7Of ord7 fibx7)
        (GroupIso.W9Deep.tCall C f) ∧
      GroupIso.W12Glue.OrigKids R (g7Full ord7 ex7 t0 alg2 t4)
        (GroupIso.W12Glue.fib7Of ord7 fibx7) (GroupIso.W9Deep.tCall C f) ∧
      (GroupIso.W13Glue.KerI f →
        (ord7 (GroupIso.W9Deep.tCall C f) = none →
          GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R fibx7 (GroupIso.W9Deep.tCall C f)
            (ex7 (GroupIso.W9Deep.tCall C f))) →
        GroupIso.W13Glue.KerOut R (GroupIso.W12Glue.fib7Of ord7 fibx7) (GroupIso.W9Deep.tCall C f)
          (g7Full ord7 ex7 t0 alg2 t4 (GroupIso.W9Deep.tCall C f))) := by
  set g := GroupIso.W9Deep.tCall C f with hg
  set g7 := g7Full ord7 ex7 t0 alg2 t4 with hg7
  set fib7 := GroupIso.W12Glue.fib7Of ord7 fibx7 with hfib7
  have hf := hIn.tinv
  have hgT : TInv R g := GroupIso.W9Deep.tinv_tCall hf C
  rcases e : ord7 g with _ | g'
  · have hgo : ex7 g = g7 g := by
      simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
    have hfb : ∀ j a gs, fibx7 (g, j, (a, gs)) = fib7 (g, j, (a, gs)) := fun j a gs => by
      simp [hfib7, GroupIso.W12Glue.fib7Of, e]
    refine ⟨?_, g5Keep_congr hgo hfb (hL.keep e), g5Shape_congr hgo hfb (hL.shape e),
      origKids_congr hgo hfb (hL.orig e), fun hk hK => ?_⟩
    · rw [← hgo]
      exact locCorrect_congr hfb (hL.correct e)
    · intro pl hpl
      rw [← hgo] at hpl
      obtain ⟨h1, h2⟩ := hK rfl (GroupIso.W13Glue.kerI_tCall hf hk C) pl hpl
      exact ⟨h1, fun j hj a gs hp => by rw [← hfb]; exact h2 j hj a gs hp⟩
  · obtain ⟨hfr, hg', hord, htr⟩ := hL.ord g' e
    have hfr' : GroupIso.W12Glue.SameFrame f g' :=
      (GroupIso.W12Glue.sameFrame_tCall C f).trans hfr
    have hTIn : GroupIso.W12Glue.TIn R C g' :=
      ⟨hg', hfr'.init hIn.init, hord,
        fun k hk => by rw [hfr'.d]; exact GroupIso.W10DeepG2.d_pos hf hIn.nz hk,
        fun k hk => hfr'.irr (hIn.irr k hk), fun k hk => hfr'.prim (hIn.prim k hk),
        fun k hk => hfr'.largeCl (hIn.exit k hk), fun k hk => hfr'.notPaper (hIn.np k hk),
        hfr'.argFactorAll hIn.fac⟩
    have hcore := GroupIso.W12Glue.coreOf_ok halg hTIn (hT g' hTIn)
    obtain ⟨h1, h2, h3, h4⟩ := GroupIso.W12Glue.g7Of_ord e hfr hg' (hfr'.init hIn.init) hord htr
      hcore
    refine ⟨h1, h2, h3, h4, fun hk _ => ?_⟩
    have hgo : g7 g = GroupIso.W11DeepT.tStep
        (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) t4) g' := by
      simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
    have hfb : ∀ j a gs, fib7 (g, j, (a, gs)) = GroupIso.W11DeepT.fibT (g', j, (a, gs)) :=
      fun j a gs => by simp [hfib7, GroupIso.W12Glue.fib7Of, e]
    have hkg : GroupIso.W13Glue.KerI g := GroupIso.W13Glue.kerI_tCall hf hk C
    have hkg' : GroupIso.W13Glue.KerI g' := GroupIso.W13Glue.kerI_ordinary hgT hfr hg' hord hkg
    have hko := GroupIso.W13Glue.kerOut_tStep hg' hkg' hcore
    intro pl hpl
    rw [hgo] at hpl
    obtain ⟨hq, -⟩ := hko pl hpl
    refine ⟨fun j hj => ?_, fun j hj a gs _ => by rw [hfb]; exact GroupIso.W13Glue.kerI_fibT _⟩
    rcases GroupIso.W12G7.plQ_two g' g pl j with e1 | ⟨e1, -⟩
    · rw [e1]; exact hq j hj
    · rw [e1]; exact hkg

/-- **The calls of a run satisfy the invariant, list their original spaces with
`d₀ = 2 Σ_a dim U_a` and act through them** (`tensor:state`, `tensor:the-initial-comparison`, `tensor:algorithm`), as
`reach_inv_ker`, with the kernel translations required only on the calls carrying the invariants
(`hkern`: on a call with `TInv`, `W12Glue.OrigInv`, `W16RunFacts.OrigEq` and `W13Glue.KerI` reaching
Step G6, the translations of the kernel lie in `J(Z)`; this is how `W16RunFacts.kerTrans_local` is
used).

By induction along the run, proving `TInv`, `W12Glue.OrigInv`, `W16RunFacts.OrigEq` and
`W13Glue.KerI` together: the root has all four, and the children preserve them
(`W12Glue.child_origInv`, `W16RunFacts.child_origEq`, `W13Glue.child_kerI`). -/
theorem reach_inv_ker_loc {R : TRoot} {κ β C : ℕ}
    {g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst}
    {g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut} {g7 : CallSt → TLoc}
    {fib7 : FibIn → CallSt} (hC6 : GroupIso.W9Deep.lcC1 ≤ C) (hC17 : 17 ≤ C)
    (hg2s : G2SolveSpec κ β C g2s)
    (hcorr : ∀ f J, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → Initialized f → ¬ ZeroN f →
      (∀ k < 3, IrredArg f k) → g2p f = some J → G2Pres κ β C f J)
    (hexit : GroupIso.W11Deep.G2ExitOK R C (dispG7 C g2p g2s g7 fib7))
    (hkern : ∀ f, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f → GroupIso.W13Glue.KerI f →
      G5Stage (dispG7 C g2p g2s g7 fib7) f →
      GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
      GroupIso.W11Deep.G2Exit C f → GroupIso.W11Deep.KerTrans C f)
    (h7 : ∀ f, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → GroupIso.W13Glue.KerI f →
      G5Stage (dispG7 C g2p g2s g7 fib7) f →
      GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
      GroupIso.W11Deep.G2Exit C f → GroupIso.W10Deep.G7Input C f →
      LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)) ∧
      GroupIso.W12Glue.OrigKids R g7 fib7 (GroupIso.W9Deep.tCall C f) ∧
      GroupIso.W13Glue.KerOut R fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)))
    {f : CallSt} (hr : Reach R (dispG7 C g2p g2s g7 fib7).loc (dispG7 C g2p g2s g7 fib7).fib f) :
    TInv R f ∧ GroupIso.W12Glue.OrigInv f ∧ GroupIso.W16RunFacts.OrigEq f ∧
      GroupIso.W13Glue.KerI f := by
  set A := dispG7 C g2p g2s g7 fib7 with hA
  have hnp : ∀ f, TInv R f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k := fun f hf hs h5 =>
    GroupIso.W7Deep.not_paper_of_none hC17 hf hs h5
  have h5some : ∀ f, ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)) :=
    fun f o h5 => ⟨by simp [A, dispG7, g5With, h5], fun j a gs => by
      simp [A, dispG7, fib5With, h5]⟩
  have h5none : ∀ f, GroupIso.W6Deep.g5A C f = none →
      A.g5 f = g7 (GroupIso.W9Deep.tCall C f) ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib7 (GroupIso.W9Deep.tCall C f, j, (a, gs)) :=
    fun f h5 => ⟨by simp [A, dispG7, g5With, g6Of, h5], fun j a gs => by
      simp [A, dispG7, fib5With, fib6Of, h5]⟩
  have hstage : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f → GroupIso.W13Glue.KerI f →
      G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      GroupIso.W11Deep.G2Exit C f ∧ GroupIso.W10Deep.G7Input C f := by
    intro f hf hr hinv heq hk hs h5
    have hex : GroupIso.W11Deep.G2Exit C f :=
      hexit f hf hr hs.1 hs.2.1 (GroupIso.W12Glue.origListed_of_origInv hinv hs.1 hs.2.1)
        hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1
    have hsolv := GroupIso.W11Deep.g6_solvable hf hC6 hs.1 hs.2.2.1 hs.2.2.2.2.2 hex
      (hnp f hf hs h5) (hkern f hf hr hinv heq hk hs h5 (hnp f hf hs h5) hex)
    exact ⟨hex, GroupIso.W10Deep.g7Input_of hf hC6 hs.2.2.1 hsolv⟩
  have h7' : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)) ∧
      GroupIso.W12Glue.OrigKids R g7 fib7 (GroupIso.W9Deep.tCall C f) ∧
      GroupIso.W13Glue.KerOut R fib7 (GroupIso.W9Deep.tCall C f)
        (g7 (GroupIso.W9Deep.tCall C f)) := fun f hf hr hinv heq hk hs h5 =>
    h7 f hf hr hk hs h5 (hnp f hf hs h5) (hstage f hf hr hinv heq hk hs h5).1
      (hstage f hf hr hinv heq hk hs h5).2
  have hg5 : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → G5Stage A f → LocCorrect R (TInv R) A.fib5 f (A.g5 f) := by
    intro f hf hr hinv heq hk hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      rw [(h5none f h5).1]
      exact GroupIso.W9Deep.locCorrect_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl
        (GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C) (fun j a gs => ((h5none f h5).2 j a gs).symm)
        (h7' f hf hr hinv heq hk hs h5).1
    | some o =>
      rw [(h5some f o h5).1]
      exact locCorrect_congr (fun j a gs => ((h5some f o h5).2 j a gs).symm)
        ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).1
  have hloc : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → LocCorrect R (TInv R) A.fib f (A.loc f) :=
    fun f hf hr hinv heq hk =>
    loc_correct A (fun g => Reach R A.loc A.fib g ∧ GroupIso.W12Glue.OrigInv g ∧
        GroupIso.W16RunFacts.OrigEq g ∧ GroupIso.W13Glue.KerI g)
      W4Deep.g1_spec W5Deep.g4_spec hg2s (fun f J hf hP => hcorr f J hf hP.1)
      (fun f hf hP hi hz hirr hg2 hs hp =>
        hg5 f hf hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 ⟨hi, hz, hirr, hg2, hs, hp⟩)
      hf ⟨hr, hinv, heq, hk⟩
  have hkids : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → G5Stage A f → GroupIso.W12Glue.OrigKids R A.g5 A.fib5 f := by
    intro f hf hr hinv heq hk hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      obtain ⟨hgo, hfb⟩ := h5none f h5
      obtain ⟨hc, hok, -⟩ := h7' f hf hr hinv heq hk hs h5
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨h1, h2⟩ := hok pl hpl
      have hq : ∀ j < pl.1.length, plQ (GroupIso.W9Deep.tCall C f) pl j = plQ f pl j :=
        fun j hj => GroupIso.W9Deep.plQ_transfer (by rw [(hc.2 pl hpl).len]; exact hj)
      refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
      · rw [← hq j hj]
        exact ⟨GroupIso.W9Deep.carriesOrig_tCall (h1 j hj).1, (h1 j hj).2⟩
      · rw [hfb]
        rcases h2 j hj a gs (by rw [hq j hj]; exact hpost) with h0 | ⟨hco, hb⟩
        · exact Or.inl h0
        · exact Or.inr ⟨GroupIso.W9Deep.carriesOrig_tCall hco, hb⟩
    | some o =>
      obtain ⟨hgo, hfb⟩ := h5some f o h5
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨k, -, -, hch⟩ := ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).2 pl hpl
      refine ⟨fun j hj => ⟨(hch j hj).1.2.2, (hch j hj).1.1.book⟩,
        fun j hj a gs hpost => ?_⟩
      rw [hfb]
      obtain ⟨hfl, -, hco⟩ := (hch j hj).2 a gs hpost
      exact Or.inr ⟨hco, hfl.1.book⟩
  have hchild : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → ∀ pl, (A.loc f).1 = some pl →
        (∀ j < pl.1.length, GroupIso.W12Glue.OrigInv (plQ f pl j)) ∧
        (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
          GroupIso.W12Glue.OrigInv (A.fib (f, j, (a, gs)))) := fun f hf hr hinv heq hk pl hpl =>
    GroupIso.W12Glue.child_origInv
      (fun g => Reach R A.loc A.fib g ∧ GroupIso.W16RunFacts.OrigEq g ∧ GroupIso.W13Glue.KerI g)
      W4Deep.g1_spec W5Deep.g4_spec
      (fun f hf hP hinv hs => hkids f hf hP.1 hinv hP.2.1 hP.2.2 hs) hf ⟨hr, heq, hk⟩ hinv hpl
  have hceq : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → ∀ pl, (A.loc f).1 = some pl →
        (∀ j < pl.1.length, GroupIso.W16RunFacts.OrigEq (plQ f pl j)) ∧
        (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
          GroupIso.W16RunFacts.OrigEq (A.fib (f, j, (a, gs)))) :=
    fun f hf hr hinv heq hk pl hpl =>
    GroupIso.W16RunFacts.child_origEq
      (fun g => Reach R A.loc A.fib g ∧ GroupIso.W16RunFacts.OrigEq g ∧ GroupIso.W13Glue.KerI g)
      W4Deep.g1_spec W5Deep.g4_spec
      (fun f hf hP hinv hs => hkids f hf hP.1 hinv hP.2.1 hP.2.2 hs) hf ⟨hr, heq, hk⟩ hinv heq hpl
  have hk5 : ∀ f, TInv R f → (Reach R A.loc A.fib f ∧ GroupIso.W12Glue.OrigInv f ∧
      GroupIso.W16RunFacts.OrigEq f) →
      GroupIso.W13Glue.KerI f → G5Stage A f → GroupIso.W13Glue.KerOut R A.fib5 f (A.g5 f) := by
    intro f hf hP hk hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      obtain ⟨hgo, hfb⟩ := h5none f h5
      have hko := (h7' f hf hP.1 hP.2.1 hP.2.2 hk hs h5).2.2
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨h1, h2⟩ := hko pl hpl
      have hgrp : grp (GroupIso.W9Deep.tCall C f) R.m = grp f R.m := rfl
      have htr := GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C
      refine ⟨fun j hj => ?_, fun j hj a gs hp => ?_⟩
      · rcases GroupIso.W12G7.plQ_two (GroupIso.W9Deep.tCall C f) f pl j with e1 | ⟨e1, -⟩
        · rw [e1]; exact h1 j hj
        · rw [e1]; exact hk
      · rw [hfb]
        refine h2 j hj a gs ?_
        rcases GroupIso.W12G7.plQ_two (GroupIso.W9Deep.tCall C f) f pl j with e1 | ⟨e1, e2⟩
        · rw [← e1]; exact hp
        · rw [e2]; rw [e1] at hp
          exact (GroupIso.W9Deep.postT_transfer hgrp htr _).2 hp
    | some o =>
      obtain ⟨hgo, hfb⟩ := h5some f o h5
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨h1, h2⟩ := GroupIso.W13Glue.kerOut_g5 C hf hs.1 hk h5 pl hpl
      exact ⟨h1, fun j hj a gs hp => by rw [hfb]; exact h2 j hj a gs hp⟩
  have hkchild : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      GroupIso.W16RunFacts.OrigEq f →
      GroupIso.W13Glue.KerI f → GroupIso.W13Glue.KerOut R A.fib f (A.loc f) :=
    fun f hf hr hinv heq hk =>
      GroupIso.W13Glue.child_kerI (A := A)
        (fun g => Reach R A.loc A.fib g ∧ GroupIso.W12Glue.OrigInv g ∧
          GroupIso.W16RunFacts.OrigEq g) W4Deep.g1_spec
        W5Deep.g4_spec (fun f hf hi hz hk o ho => GroupIso.W13Glue.kerOut_g1 hf hi hz hk ho)
        (fun f hf hi hz hirr hk o ho => GroupIso.W13Glue.kerOut_g4 hf hi hz hirr hk ho) hk5 hf
        ⟨hr, hinv, heq⟩ hk
  induction hr with
  | root hroot =>
    exact ⟨tinv_root hroot, GroupIso.W12Glue.origInv_root hroot,
      GroupIso.W16RunFacts.origEq_root hroot, GroupIso.W13Glue.kerI_root hroot⟩
  | @quot f pl j hrf hpl hj ih =>
    exact ⟨((hloc f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2).2 pl hpl).quot j hj |>.1,
      (hchild f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).1 j hj,
      (hceq f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).1 j hj,
      (hkchild f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).1 j hj⟩
  | @fibre f pl j a gs hrf hpl hj hpost ih =>
    exact ⟨((hloc f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2).2 pl hpl).fib j hj a gs hpost |>.1,
      (hchild f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).2 j hj a gs hpost,
      (hceq f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).2 j hj a gs hpost,
      (hkchild f ih.1 hrf ih.2.1 ih.2.2.1 ih.2.2.2 pl hpl).2 j hj a gs hpost⟩

/-- **The calls of a run satisfy the invariant, list their original spaces and act through them**
(`tensor:state`, `tensor:the-initial-comparison`, `tensor:algorithm`), for the dispatcher of Steps G1, G4, G5, G6 and of
`g7`, when the presentations of `g2p` are correct, `g2p` has the exit property, the translations
of the kernel lie in `J(Z)` on the calls reaching Step G6 (`hkern`), and the output of `g7` at the
translated comparisons is correct, has children carrying the original spaces and, on a call with
the invariant `W13Glue.KerI`, children with that invariant (`h7`), with
`C ≥ max(W9Deep.lcC1, 17)`.

A special case of `reach_inv_ker_loc` (wave 16), the run induction proving `TInv`,
`W12Glue.OrigInv`, `W16RunFacts.OrigEq` and `W13Glue.KerI` together (the children of Steps G1, G4,
G5 and of the tensor reductions preserve `KerI`: `W13Glue.child_kerI`). -/
theorem reach_inv_ker {R : TRoot} {κ β C : ℕ}
    {g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst}
    {g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut} {g7 : CallSt → TLoc}
    {fib7 : FibIn → CallSt} (hC6 : GroupIso.W9Deep.lcC1 ≤ C) (hC17 : 17 ≤ C)
    (hg2s : G2SolveSpec κ β C g2s)
    (hcorr : ∀ f J, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → Initialized f → ¬ ZeroN f →
      (∀ k < 3, IrredArg f k) → g2p f = some J → G2Pres κ β C f J)
    (hexit : GroupIso.W11Deep.G2ExitOK R C (dispG7 C g2p g2s g7 fib7))
    (hkern : ∀ f, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → G5Stage (dispG7 C g2p g2s g7 fib7) f →
      GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
      GroupIso.W11Deep.G2Exit C f → GroupIso.W11Deep.KerTrans C f)
    (h7 : ∀ f, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → GroupIso.W13Glue.KerI f →
      G5Stage (dispG7 C g2p g2s g7 fib7) f →
      GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
      GroupIso.W11Deep.G2Exit C f → GroupIso.W10Deep.G7Input C f →
      LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)) ∧
      GroupIso.W12Glue.OrigKids R g7 fib7 (GroupIso.W9Deep.tCall C f) ∧
      GroupIso.W13Glue.KerOut R fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)))
    {f : CallSt} (hr : Reach R (dispG7 C g2p g2s g7 fib7).loc (dispG7 C g2p g2s g7 fib7).fib f) :
    TInv R f ∧ GroupIso.W12Glue.OrigInv f ∧ GroupIso.W13Glue.KerI f := by
  obtain ⟨h1, h2, -, h4⟩ := reach_inv_ker_loc hC6 hC17 hg2s hcorr hexit
    (fun f hf hr _ _ _ hs h5 hnp hex => hkern f hf hr hs h5 hnp hex) h7 hr
  exact ⟨h1, h2, h4⟩

/-! ### The charges `W14Run.NuRun` along the runs: the sub-steps of `g7_nu_run` (wave 17) -/

end GroupIso.ThreeTensor.W3Deep

namespace GroupIso.W17Nu

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn encTLoc encFibIn plQ IsRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep

/-- The dispatcher of `W3Deep.g7_nu_run` and `W3Deep.g7_run_facts`: Steps G1, G4, G5, G6, Step G7
from the remaining alternatives `W14G7P.coreOfAlt alt` (with the trivial fibres
`W11DeepT.fibT`), and the tensor reductions with Step T0 (with Steps T2, T3) `t0`, Step T1
`W11DeepT.t1With alg2` and Step T4 `W13Glue.t4A`. -/
noncomputable abbrev nuDisp (C : ℕ) (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
    (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
    (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) :
    Algs :=
  dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2

/-- **The hypotheses of `W3Deep.g7_nu_run`** (and of `W3Deep.g7_run_facts`) for the catalogue
constants `κ`, `β`, the threshold constant `C`, the algorithms `g2s`, `g2p`, `alg2`, `alt`, `t0`
and the root parameter `R`, bundled: `g2s` meets the specification of the solving part of Step G2;
`g2p` is polynomial-time; `alg2` is a polynomial-time algorithm of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`); `alt` is a
polynomial-time case analysis of `tensor:affine-reduction` with correct outcomes and the charges
`W14G7P.G7Charge` (the specification of `W14G7P.g7_alt_paper`); `t0` is a polynomial-time Step T0
(with Steps T2, T3) meeting `W13Glue.T0Spec` with the charges `W14T23.T0Charge` (the specification
of `W14T23.t0_exists`); the presentations of `g2p` are correct on the calls of a run of the
dispatcher `nuDisp C g2p g2s alt t0 alg2`, and `g2p` has the exit property of
`tensor:degree-two-exit` on them (`W11Deep.G2ExitOK`). -/
structure NuHyp (κ β C : ℕ) (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
    (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
    (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
    (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot) : Prop where
  hg2s : G2SolveSpec κ β C g2s
  hg2pP : ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc)
  halg2P : ComputableInPolyTime alg2 GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.encOut
  halg2 : ∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)
  haltP : ComputableInPolyTime alt encCallSt GroupIso.W14G7P.encAlt
  halt : ∀ (R : TRoot) (f : CallSt), GroupIso.W12G7.G7Hyp R C f →
    GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
    GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
    GroupIso.W14G7P.AltOK R (GroupIso.W9Deep.tCall C f) (alt (GroupIso.W9Deep.tCall C f)) ∧
    ((alt (GroupIso.W9Deep.tCall C f)).1 = none →
      GroupIso.W14G7P.G7Charge C (GroupIso.W9Deep.tCall C f)
        (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C f) (alt (GroupIso.W9Deep.tCall C f)).2))
  ht0P : ComputableInPolyTime t0 encCallSt (encOption GroupIso.W11DeepT.encTCore)
  ht0 : ∀ R g, GroupIso.W12Glue.TIn R C g →
    GroupIso.W13Glue.T0Spec R t0 g ∧ GroupIso.W14T23.T0Charge R C alg2 t0 g
  hcorr : ∀ f J, TInv R f →
    Reach R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J → G2Pres κ β C f J
  hexit : GroupIso.W11Deep.G2ExitOK R C (nuDisp C g2p g2s alt t0 alg2)

/-- **The calls of a run of `nuDisp` reaching Step G6 are inputs of Step G7** (`G7In`; `tensor:group-reductions`): on a call of a run reaching Steps G5–G7 and T0–T4 to which Step G5 does not apply, the
invariants `TInv`, `W12Glue.OrigInv`, `W16RunFacts.OrigEq`, `W13Glue.KerI` hold along the run
(`reach_inv_ker_loc`, with the kernel translations of `W16RunFacts.kerTrans_local`), the arguments
are natural modules of large classical components (the exit property of Step G2), Step G5 does not
apply in the paper's form (`W7Deep.not_paper_of_none`), and the system of Step G6 is solvable
(`W11Deep.g6_solvable`), so the translated comparison has its translations in `J(Z)`
(`W10Deep.g7Input_of`). As in the proofs of `g7_run` and `g7_run_facts`. -/
theorem g7In_run : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ f, Reach R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib f →
      G5Stage (nuDisp C g2p g2s alt t0 alg2) f → GroupIso.W6Deep.g5A C f = none →
      G7In R C f := by
  intro κ β
  obtain ⟨Ck, hker⟩ := GroupIso.W16RunFacts.kerTrans_local
  refine ⟨max Ck (max GroupIso.W9Deep.lcC1 17), fun C hC g2s g2p C₀ alg2 alt t0 R H => ?_⟩
  have hCk : Ck ≤ C := le_trans (le_max_left _ _) hC
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC17 : 17 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
        (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)) ∧
      ((GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).2)) := by
    intro R f hf hz hx
    have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := H.halt R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
      fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
  have hT : ∀ R g, GroupIso.W12Glue.TIn R C g →
      GroupIso.W12Glue.TSpec R t0 GroupIso.W13Glue.t4A g :=
    fun R g hg => GroupIso.W13Glue.tSpec_t4A hg (H.ht0 R g hg).1
  have hinv : ∀ f, Reach R (nuDisp C g2p g2s alt t0 alg2).loc
      (nuDisp C g2p g2s alt t0 alg2).fib f →
      TInv R f ∧ GroupIso.W12Glue.OrigInv f ∧ GroupIso.W16RunFacts.OrigEq f ∧
        GroupIso.W13Glue.KerI f := by
    intro f hr
    refine reach_inv_ker_loc hC6 hC17 H.hg2s H.hcorr H.hexit
      (fun f hf _ horig heq hk hs h5 hnp hex => hker C hCk R f hf horig heq hk hs.1 hs.2.1
        hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.2.1 h5 hnp hex) ?_ hr
    intro f hf _ hk hs h5 hnp hex hin
    have hIn : G7In R C f := ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
      GroupIso.W13Glue.kerI_argFactorAll hf hk, hin, h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩
    obtain ⟨h1, -, -, h4, h5'⟩ := g7Full_spec H.halg2 (hT R) hIn (g7Loc_of_core hspec hIn)
    refine ⟨h1, h4, h5' hk fun he hkg => ?_⟩
    obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hspec R f (g7Hyp_of_in hIn) hz hx).2 hn).2 hkg
  intro f hr hs h5
  obtain ⟨hf, horig, heq, hk⟩ := hinv f hr
  have hex : GroupIso.W11Deep.G2Exit C f :=
    H.hexit f hf hr hs.1 hs.2.1 (GroupIso.W12Glue.origListed_of_origInv horig hs.1 hs.2.1)
      hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1
  have hnp := GroupIso.W7Deep.not_paper_of_none hC17 hf hs h5
  have hkt := hker C hCk R f hf horig heq hk hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.2.1 h5
    hnp hex
  have hsolv := GroupIso.W11Deep.g6_solvable hf hC6 hs.1 hs.2.2.1 hs.2.2.2.2.2 hex hnp hkt
  exact ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
    GroupIso.W13Glue.kerI_argFactorAll hf hk, GroupIso.W10Deep.g7Input_of hf hC6 hs.2.2.1 hsolv,
    h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩

/-- **The calls of a run of `nuDisp` satisfy the invariant** (`TInv`; with `W12Glue.OrigInv`,
`W16RunFacts.OrigEq` and `W13Glue.KerI`, by the run induction `reach_inv_ker_loc`), as in the proof
of `g7In_run`. -/
theorem nu_inv : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ f, Reach R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib f →
      TInv R f := by
  intro κ β
  obtain ⟨Ck, hker⟩ := GroupIso.W16RunFacts.kerTrans_local
  refine ⟨max Ck (max GroupIso.W9Deep.lcC1 17), fun C hC g2s g2p C₀ alg2 alt t0 R H => ?_⟩
  have hCk : Ck ≤ C := le_trans (le_max_left _ _) hC
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC17 : 17 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
        (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)) ∧
      ((GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).2)) := by
    intro R f hf hz hx
    have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := H.halt R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
      fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
  have hT : ∀ R g, GroupIso.W12Glue.TIn R C g →
      GroupIso.W12Glue.TSpec R t0 GroupIso.W13Glue.t4A g :=
    fun R g hg => GroupIso.W13Glue.tSpec_t4A hg (H.ht0 R g hg).1
  intro f hr
  refine (reach_inv_ker_loc hC6 hC17 H.hg2s H.hcorr H.hexit
    (fun f hf _ horig heq hk hs h5 hnp hex => hker C hCk R f hf horig heq hk hs.1 hs.2.1
      hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.2.1 h5 hnp hex) ?_ hr).1
  intro f hf _ hk hs h5 hnp hex hin
  have hIn : G7In R C f := ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
    GroupIso.W13Glue.kerI_argFactorAll hf hk, hin, h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩
  obtain ⟨h1, -, -, h4, h5'⟩ := g7Full_spec H.halg2 (hT R) hIn (g7Loc_of_core hspec hIn)
  refine ⟨h1, h4, h5' hk fun he hkg => ?_⟩
  obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
  exact ((hspec R f (g7Hyp_of_in hIn) hz hx).2 hn).2 hkg

/-- A child `ch` of the call `q` in its segment is a trivial call (`N = 0`), or has argument
dimensions at most those of `q` and meets the reset test or is a restriction of `q`
(`W19Nu.Restr`). -/
def SegKid (q ch : CallSt) : Prop :=
  ZeroN ch ∨ ((∀ i < 3, ch.1.d i ≤ q.1.d i) ∧ (SmallerNow ch ∨ GroupIso.W19Nu.Restr q ch))

/-- A trivial fibre has `N = 0`. -/
theorem zeroN_trivFib (x : FibIn) : ZeroN (trivFib x) :=
  (Submodule.eq_bot_iff _).2 fun v _ => trivInst_vec x.1.1 x.2.2.2 v

/-- **The children of a call of a run of `nuDisp` in its segment** (`tensor:g7-image-budget`: "the
calls along the path are restrictions of the call to subgroups and to subquotients of its
arguments"): every child keeping the bookkeeping is a trivial call, a call meeting the reset test
(the layers of Steps G4 and G5), or a restriction (the layers of Step G1, `W19Nu.restr_qCall`,
`W19Nu.restr_fCall`; the restricted comparisons of Steps G7 and T0–T4, `W19Nu.restr_qT`, at a
comparison with the frame of the call). -/
theorem nu_kids : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ q, Reach R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib q →
      Initialized q → ∀ pl, ((nuDisp C g2p g2s alt t0 alg2).loc q).1 = some pl →
      (∀ j < pl.1.length, (plQ q pl j).2 = q.2 → SegKid q (plQ q pl j)) ∧
      ∀ j < pl.1.length, ∀ a gs, PostT R (plQ q pl j) (some (a, gs)) →
        ((nuDisp C g2p g2s alt t0 alg2).fib (q, j, (a, gs))).2 = q.2 →
        SegKid q ((nuDisp C g2p g2s alt t0 alg2).fib (q, j, (a, gs))) := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ci, hIn⟩ := g7In_run κ β
  refine ⟨max Cv Ci, fun C hC g2s g2p C₀ alg2 alt t0 R H => ?_⟩
  have hCv : Cv ≤ C := le_trans (le_max_left _ _) hC
  have hCi : Ci ≤ C := le_trans (le_max_right _ _) hC
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  intro q hrq hi pl hpl
  have hq : TInv R q := hinv C hCv g2s g2p C₀ alg2 alt t0 R H q hrq
  have : Fact (pOf q).Prime := ⟨hq.ok.1.1⟩
  have hib : initB q = true := initB_iff.2 hi
  have hz : zeroB q = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN q := fun h => by rw [(zeroB_iff hq).2 h] at hz; cases hz
  have hloc : A.loc q = A.afterZero q := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = q → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hk : W4Deep.findK q.1 with _ | k
  · -- Step G1 passes: all arguments are irreducible
    have hg1 : A.g1 q = none := by show W4Deep.g1A q = none; simp [W4Deep.g1A, hk]
    have hirr : ∀ k < 3, IrredArg q k :=
      ((W4Deep.g1_spec.2.2 R q hq hi hnz).1).1 hg1
    rw [hg1] at hpl
    simp only [Option.elim_none] at hpl
    unfold Algs.afterG1 at hpl
    rcases hg2 : A.g2p q with _ | J
    swap
    · rw [hg2] at hpl; simp at hpl
    rw [hg2] at hpl
    simp only [Option.elim_none] at hpl
    unfold Algs.afterG2 at hpl
    by_cases hsm : smallerB q = true
    · -- Step G3: the reset call
      simp only [hsm, ↓reduceIte] at hpl
      have hpl' : pl = ([idL q.1.m], [resetChild q]) := by
        simp [resetLoc, oneLoc] at hpl; exact hpl.symm
      subst hpl'
      refine ⟨fun j hj hb => ?_, fun j hj a gs _ _ => ?_⟩
      · have hj0 : j = 0 := by simpa using hj
        subst hj0
        have e : plQ q ([idL q.1.m], [resetChild q]) 0 = q := Prod.ext rfl hb
        rw [e]
        exact Or.inr ⟨fun i _ => le_rfl, Or.inr (GroupIso.W19Nu.Restr.refl q)⟩
      · rw [hfib _ rfl]
        simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hsm,
          ↓reduceIte]
        exact Or.inl (zeroN_trivFib _)
    simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hpl
    have hns : ¬ SmallerNow q := fun h => hsm (smallerB_iff.2 h)
    rcases hg4 : A.g4 q with _ | o
    swap
    · -- Step G4: the layers meet the reset test
      rw [hg4] at hpl
      simp only [Option.elim_some, id] at hpl
      have hg4' : W5Deep.g4A q = some o := hg4
      obtain ⟨-, hsh⟩ := (W5Deep.g4_spec.2.2 R q hq hi hnz hirr).2 o hg4'
      obtain ⟨k, s, -, -, -, hch⟩ := hsh pl hpl
      have hsm' := W5Deep.g4_children_smaller hq hi hnz hirr hg4' pl hpl
      have e : ∀ j a gs, A.fib (q, j, (a, gs)) = W5Deep.fib4A (q, j, (a, gs)) := fun j a gs => by
        rw [hfib _ rfl]
        simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hsm,
          Bool.false_eq_true, ↓reduceIte, hg4, Option.elim_some]
        rfl
      refine ⟨fun j hj _ => Or.inr ⟨fun i hi3 => ?_, Or.inl (hsm' j hj).1⟩,
        fun j hj a gs hpost _ => ?_⟩
      · obtain ⟨⟨hl, -, -⟩, -⟩ := hch j hj
        by_cases hik : i = k
        · subst hik; exact hl.lt.le
        · exact (hl.other i hi3 hik).le
      · rw [e]
        refine Or.inr ⟨fun i hi3 => ?_, Or.inl ((hsm' j hj).2 a gs hpost)⟩
        obtain ⟨-, hfl⟩ := hch j hj
        obtain ⟨⟨hl, -⟩, -, -⟩ := hfl a gs hpost
        by_cases hik : i = k
        · subst hik; exact hl.lt.le
        · exact (hl.other i hi3 hik).le
    have hprim : ∀ k < 3, PrimArg q k := ((W5Deep.g4_spec.2.2 R q hq hi hnz hirr).1).1 hg4
    have hst : G5Stage A q := ⟨hi, hnz, hirr, hg2, hns, hprim⟩
    rw [hg4] at hpl
    simp only [Option.elim_none] at hpl
    have hfib5 : ∀ j a gs, A.fib (q, j, (a, gs)) = A.fib5 (q, j, (a, gs)) := fun j a gs =>
      (GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hq hst).2 _ rfl
    rcases h5 : GroupIso.W6Deep.g5A C q with _ | o
    swap
    · -- Step G5: the layers meet the reset test
      have hpl5 : o.1 = some pl := by
        have e5 : A.g5 q = o := by
          show g5With C _ q = o
          simp [g5With, h5]
        rwa [e5] at hpl
      obtain ⟨hcorr5, hlay⟩ := (GroupIso.W6Deep.g5_spec C).2.2 R q hq hi o h5
      obtain ⟨k, hk3, hd, hch⟩ := hlay pl hpl5
      have hS := hcorr5.2 pl hpl5
      have hfe : ∀ j a gs, A.fib (q, j, (a, gs)) = GroupIso.W6Deep.fib5A C (q, j, (a, gs)) :=
        fun j a gs => by
          rw [hfib5]
          show fib5With C _ (q, j, (a, gs)) = _
          simp [fib5With, h5]
      refine ⟨fun j hj _ => ?_, fun j hj a gs hpost _ => ?_⟩
      · obtain ⟨⟨hl, h3, -⟩, -⟩ := hch j hj
        refine Or.inr ⟨fun i hi3 => ?_, Or.inl (W5Deep.smallerNow_of_layer hq hi
          (hS.quot j hj).1 hl h3 hd)⟩
        by_cases hik : i = k
        · subst hik; exact hl.lt.le
        · exact (hl.other i hi3 hik).le
      · rw [hfe]
        obtain ⟨-, hfl⟩ := hch j hj
        obtain ⟨⟨hl, -⟩, h3, -⟩ := hfl a gs hpost
        refine Or.inr ⟨fun i hi3 => ?_, Or.inl (W5Deep.smallerNow_of_layer hq hi
          (hS.fib j hj a gs hpost).1 hl h3 hd)⟩
        by_cases hik : i = k
        · subst hik; exact hl.lt.le
        · exact (hl.other i hi3 hik).le
    -- Steps G6, G7 and T0–T4: restricted comparisons and trivial fibres
    have hInq : G7In R C q := hIn C hCi g2s g2p C₀ alg2 alt t0 R H q hrq hst h5
    have e5 : A.g5 q = g7Full (GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt))
        (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2) t0 alg2 GroupIso.W13Glue.t4A
        (GroupIso.W9Deep.tCall C q) := by
      show g5With C _ q = _
      simp [g5With, g6Of, h5]
    rw [e5] at hpl
    -- the fibres are trivial
    have hfz : ∀ j a gs, ZeroN (A.fib (q, j, (a, gs))) := by
      intro j a gs
      rw [hfib5]
      show ZeroN (fib5With C _ (q, j, (a, gs)))
      simp only [fib5With, h5, Option.elim_none, fib6Of, GroupIso.W12Glue.fib7Of]
      rcases GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C q) with
        _ | g' <;> exact GroupIso.W11DeepT.zeroN_fibT _
    -- a restricted comparison at a comparison with the frame of `q` is a restriction of `q`
    have hkidT : ∀ (g : CallSt) (us gs : List (List ℕ)), GroupIso.W12Glue.SameFrame q g →
        TInv R g → GroupIso.W11DeepT.CoverOK R g us gs →
        pl = GroupIso.W11DeepT.planT g us gs →
        ∀ j < pl.1.length, SegKid q (plQ q pl j) := by
      intro g us gs hfr hg hcov hpleq j hj
      subst hpleq
      have hj' : j < us.length := by simpa [GroupIso.W11DeepT.planT] using hj
      have e : plQ q (GroupIso.W11DeepT.planT g us gs) j =
          GroupIso.W11DeepT.qT g gs (us.getD j []) := by
        simp only [plQ, GroupIso.W11DeepT.planT]
        rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
          List.getD_eq_getElem _ _ hj']
      rw [e]
      have hu : us.getD j [] ∈ us := by
        rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
      refine Or.inr ⟨fun i hi3 => ?_, Or.inr (GroupIso.W19Nu.Restr.trans hg
        (GroupIso.W19Nu.restr_sameFrame hfr) (GroupIso.W19Nu.restr_qT hg hcov hu))⟩
      rw [GroupIso.W11DeepT.qT_d _ hi3]
      obtain ⟨N, c, x, y, rfl⟩ := hfr
      exact le_rfl
    refine ⟨fun j hj _ => ?_, fun j hj a gs _ _ => Or.inl (hfz j a gs)⟩
    have hfr0 := GroupIso.W12Glue.sameFrame_tCall C q
    rcases e : GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C q)
      with _ | g'
    · -- exits (a), (b) of Step G7: the cosets of the remaining alternatives
      obtain ⟨hz7, hx7, hn7⟩ := GroupIso.W12G7.ordOf_none e
      have hplA : (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C q)
          (alt (GroupIso.W9Deep.tCall C q)).2).1 = some pl := by
        simpa [g7Full, GroupIso.W12Glue.g7Of, e, GroupIso.W14G7P.coreOfAlt] using hpl
      obtain ⟨hao, -⟩ := H.halt R q (g7Hyp_of_in hInq) hz7 hx7
      have hco := hao.core hn7
      obtain ⟨hon, -, hpleq⟩ := GroupIso.W14G7P.locOf_plan hplA
      exact hkidT _ _ _ hfr0 (GroupIso.W9Deep.tinv_tCall hq C) (hco.cover hon) hpleq j hj
    · -- the tensor reductions on the ordinary comparison `g'`
      have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
          GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
          GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
          GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)) ∧
          ((GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).1 = none →
            GroupIso.W12Glue.OrigKids R (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2)
              GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
            (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
              GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
                (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).2)) := by
        intro R f hf hz hx
        have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
        have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
        obtain ⟨ho, hch⟩ := H.halt R f hf hz hx
        have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
        exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
          fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
          fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn,
            GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
      obtain ⟨hfr', hg', hord, -⟩ := (g7Loc_of_core hspec hInq).ord g' e
      have hfr'' : GroupIso.W12Glue.SameFrame q g' := hfr0.trans hfr'
      have hTIn : GroupIso.W12Glue.TIn R C g' :=
        ⟨hg', hfr''.init hInq.init, hord,
          fun k hk => by rw [hfr''.d]; exact GroupIso.W10DeepG2.d_pos hq hInq.nz hk,
          fun k hk => hfr''.irr (hInq.irr k hk), fun k hk => hfr''.prim (hInq.prim k hk),
          fun k hk => hfr''.largeCl (hInq.exit k hk), fun k hk => hfr''.notPaper (hInq.np k hk),
          hfr''.argFactorAll hInq.fac⟩
      have hplT : (GroupIso.W11DeepT.tStep (GroupIso.W12Glue.coreOf t0
          (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A) g').1 = some pl := by
        simpa [g7Full, GroupIso.W12Glue.g7Of, e] using hpl
      unfold GroupIso.W11DeepT.tStep at hplT
      rcases ez : GroupIso.W11DeepT.zeroT g' with _ | a
      swap
      · rw [ez] at hplT; simp at hplT
      rw [ez, Option.elim_none] at hplT
      obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg' ez
      obtain ⟨hon, -, hpleq⟩ := GroupIso.W14G7P.locOf_plan hplT
      have hco := GroupIso.W12Glue.coreOf_ok H.halg2 hTIn
        (GroupIso.W13Glue.tSpec_t4A hTIn (H.ht0 R g' hTIn).1) hx hy
      exact hkidT _ _ _ hfr'' hg' (hco.cover hon) hpleq j hj
  · -- Step G1: the layers of the split
    have hs := W4Deep.SplitData.of_findK hq hi hnz hk
    have hg1 : A.g1 q = some (oneLoc q (W4Deep.qCall q k)) := by
      show W4Deep.g1A q = _
      simp [W4Deep.g1A, hk]
    rw [hg1] at hpl
    simp only [Option.elim_some, id, oneLoc, Option.some.injEq] at hpl
    subst hpl
    obtain ⟨-, -, hql, -, -⟩ := hs.q_props
    refine ⟨fun j hj _ => ?_, fun j hj a gs hpost _ => ?_⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      refine Or.inr ⟨fun i hi3 => ?_, Or.inr (GroupIso.W19Nu.restr_qCall hs)⟩
      by_cases hik : i = k
      · subst hik; exact hql.lt.le
      · exact (hql.other i hi3 hik).le
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      have e : A.fib (q, 0, (a, gs)) = W4Deep.fCall W4Deep.membA (q, 0, (a, gs)) k := by
        rw [hfib _ rfl]
        simp only [Algs.fibZero, hg1, Option.elim_some]
        show W4Deep.fib1A W4Deep.membA (q, 0, (a, gs)) = _
        simp [W4Deep.fib1A, hk]
      rw [e]
      obtain ⟨-, -, hfl, -, -⟩ := hs.fib_props hpost
      refine Or.inr ⟨fun i hi3 => ?_, Or.inr (GroupIso.W19Nu.restr_fCall hs hpost)⟩
      by_cases hik : i = k
      · subst hik; exact hfl.1.lt.le
      · exact (hfl.1.other i hi3 hik).le

/-- **Along a segment the calls are restrictions** (`tensor:g7-image-budget`: "Follow these unique
constituents through restrictions"): for a call `c` of a run of `nuDisp` and a path from `c` in its
segment to `g`, the call `g` is a trivial call (`N = 0`), or has argument dimensions at most those
of `c` and meets the reset test or is a restriction of `c` (`W19Nu.Restr`). By induction along the
path from `nu_kids`, with `W19Nu.Restr.trans` and the persistence of the reset test
(`W7Deep.smallerNow_of_le'`). -/
theorem seg_restr : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ c g π, Reach R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib c →
      Initialized c →
      SegPath R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib c g π →
      ZeroN g ∨ ((∀ i < 3, g.1.d i ≤ c.1.d i) ∧ (SmallerNow g ∨ GroupIso.W19Nu.Restr c g)) := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ck, hkids⟩ := nu_kids κ β
  refine ⟨max Cv Ck, fun C hC g2s g2p C₀ alg2 alt t0 R H => ?_⟩
  have hCv : Cv ≤ C := le_trans (le_max_left _ _) hC
  have hCk : Ck ≤ C := le_trans (le_max_right _ _) hC
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  intro c g π hrc hic hp
  -- the invariant along the path
  have key : Reach R A.loc A.fib g ∧ g.2 = c.2 ∧
      (ZeroN g ∨ ((∀ i < 3, g.1.d i ≤ c.1.d i) ∧ (SmallerNow g ∨ GroupIso.W19Nu.Restr c g))) := by
    -- one step from `q` to a child `ch` keeping the bookkeeping
    have step : ∀ q ch, Reach R A.loc A.fib q → q.2 = c.2 →
        (ZeroN q ∨ ((∀ i < 3, q.1.d i ≤ c.1.d i) ∧ (SmallerNow q ∨ GroupIso.W19Nu.Restr c q))) →
        (A.loc q).1 ≠ none → ch.2 = c.2 → SegKid q ch →
        ZeroN ch ∨ ((∀ i < 3, ch.1.d i ≤ c.1.d i) ∧ (SmallerNow ch ∨ GroupIso.W19Nu.Restr c ch)) := by
      intro q ch hrq hqb hP hpl hchb hk
      have hq : TInv R q := hinv C hCv g2s g2p C₀ alg2 alt t0 R H q hrq
      have hiq : Initialized q := by unfold Initialized; rw [hqb]; exact hic
      rcases hP with hz | ⟨hdq, hsq⟩
      · exact absurd (GroupIso.W17Nu.loc_none_of_zeroB A hiq ((zeroB_iff hq).2 hz)) hpl
      rcases hk with hz | ⟨hdk, hsk⟩
      · exact Or.inl hz
      refine Or.inr ⟨fun i hi => (hdk i hi).trans (hdq i hi), ?_⟩
      rcases hsk with hs | hr
      · exact Or.inl hs
      rcases hsq with hs | hrq'
      · exact Or.inl (GroupIso.W7Deep.smallerNow_of_le' hs (hchb.trans hqb.symm) hdk)
      · exact Or.inr (GroupIso.W19Nu.Restr.trans hq hrq' hr)
    induction hp with
    | start => exact ⟨hrc, rfl, Or.inr ⟨fun i _ => le_rfl, Or.inr (GroupIso.W19Nu.Restr.refl c)⟩⟩
    | @quot q pl j π _ hpl hj hb ih =>
      obtain ⟨hrq, hqb, hP⟩ := ih
      have hiq : Initialized q := by unfold Initialized; rw [hqb]; exact hic
      refine ⟨Reach.quot hrq hpl hj, hb, step q _ hrq hqb hP (by rw [hpl]; simp) hb ?_⟩
      exact (hkids C hCk g2s g2p C₀ alg2 alt t0 R H q hrq hiq pl hpl).1 j hj (hb.trans hqb.symm)
    | @fibre q pl j π a gs _ hpl hj hpost hb ih =>
      obtain ⟨hrq, hqb, hP⟩ := ih
      have hiq : Initialized q := by unfold Initialized; rw [hqb]; exact hic
      refine ⟨Reach.fibre hrq hpl hj hpost, hb, step q _ hrq hqb hP (by rw [hpl]; simp) hb ?_⟩
      exact (hkids C hCk g2s g2p C₀ alg2 alt t0 R H q hrq hiq pl hpl).2 j hj a gs hpost
        (hb.trans hqb.symm)
  exact key.2.2

/-- **The measure `ν` does not increase below a list** (the path argument of
`tensor:g7-image-budget`, with `tensor:g7-centralizer-progress`, when
the selected classical product changes; the measure `ν` of `tensor:tensor-details`). The second part of
`seg_types`, split off in wave 19 and proved in wave 20 from `W20Cent.nuSel_le_of_restr`
(`TTI2/Deep/W20Cent/Call.lean`).

Under the hypotheses of `W3Deep.g7_nu_run` (`NuHyp`, for `C` large), for two calls `h`, `g` of a
run of the dispatcher `nuDisp C g2p g2s alt t0 alg2` with lists of at least two cosets of Steps G6,
G7, T0–T4 (`W14Run.Multi`), `g` below `h` in its segment, and every restricted comparison `c` of the
plan of `h` (a quotient child, with the bookkeeping of `h`) from which `g` is reached by a path in
the segment, the measure `W14G7P.nuSel` at `g` is at most its value at `c`. The facts proved in wave
19 are given as hypotheses: `g` is a restriction of `c` (`W19Nu.Restr`, `seg_restr`), with argument
dimensions at most those of `c`.

Why it is true (`tensor:g7-image-budget`, `tensor:what-matching-contraction-operators-forces`). The group of `g` acts on its arguments through
a subgroup of the group of `c` and subquotients of its arguments. By
`tensor:g7-centralizer-progress`, the new selected classical product of `g` is the image of a
subgroup lying in the full preimage of the selected product of `c` (the large quasisimple
components of a subgroup cannot map nontrivially into the bounded quotient by the old product);
hence every nontrivial simple constituent of the new product on the arguments of `g` and their
duals is a composition factor of the restriction of a nontrivial simple constituent of the product
of `c` on its arguments and their duals, and distinct new constituents coming from one old
constituent are distinct composition factors of its restriction (the unique large constituents,
`tensor:g7-image-budget`), so their dimensions sum to at most its dimension. -/
theorem seg_nu : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ h g, GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C h →
      GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C g →
      GroupIso.W14Run.Below R (nuDisp C g2p g2s alt t0 alg2) h g →
      ∀ (pl : TPlan) (j π : ℕ), ((nuDisp C g2p g2s alt t0 alg2).loc h).1 = some pl →
        j < pl.1.length → (plQ h pl j).2 = h.2 →
        SegPath R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib
          (plQ h pl j) g π →
        GroupIso.W19Nu.Restr (plQ h pl j) g → (∀ i < 3, g.1.d i ≤ (plQ h pl j).1.d i) →
        GroupIso.W14G7P.nuSel C g ≤ GroupIso.W14G7P.nuSel C (plQ h pl j) := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ci, hIn⟩ := g7In_run κ β
  obtain ⟨Cn, hnu⟩ := GroupIso.W20Cent.nuSel_le_of_restr
  refine ⟨max (max Cv Ci) Cn, fun C hC g2s g2p C₀ alg2 alt t0 R H h g hh hg hb pl j π hpl hj
    hcb hpath hrg hdg => ?_⟩
  have hCv : Cv ≤ C := by omega
  have hCi : Ci ≤ C := by omega
  have hCn : Cn ≤ C := by omega
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  have hInh : G7In R C h := hIn C hCi g2s g2p C₀ alg2 alt t0 R H h hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hIng : G7In R C g := hIn C hCi g2s g2p C₀ alg2 alt t0 R H g hg.2.1 hg.2.2.1 hg.2.2.2.1
  have hrc : Reach R A.loc A.fib (plQ h pl j) := Reach.quot hh.2.1 hpl hj
  have hc : TInv R (plQ h pl j) := hinv C hCv g2s g2p C₀ alg2 alt t0 R H _ hrc
  have hic : Initialized (plQ h pl j) := by unfold Initialized; rw [hcb]; exact hInh.init
  have hgb : g.2 = (plQ h pl j).2 := by
    clear hrg hdg
    induction hpath with
    | start => rfl
    | quot _ _ _ hb' _ => exact hb'
    | fibre _ _ _ _ hb' _ => exact hb'
  have hO : GroupIso.W19Nu.Occ7 R C g :=
    ⟨hIng.tinv, hIng.init, hIng.nz, hIng.irr, hIng.prim, hIng.exit, hIng.np⟩
  -- every argument of `g` has more than half the dimension of that of the restricted comparison
  have hd2 : ∀ k < 3, (plQ h pl j).1.d k < 2 * g.1.d k := by
    intro k hk
    have h1 := GroupIso.W14Run.dim_le_ref hc rfl hic k hk
    have h2 := GroupIso.W14Run.dim_le_ref hIng.tinv rfl hIng.init
    have hr : refDim g k = refDim (plQ h pl j) k := GroupIso.W7Deep.refDim_eq_of_book hgb k
    have hpos := GroupIso.W4Deep.dims_pos' hIng.tinv hIng.nz k hk
    have hns : ¬ (0 < refDim g k ∧ 128 * g.1.d k ≤ 127 * refDim g k) := by
      rintro ⟨h3, h4⟩
      exact hIng.ns ⟨fun i => h2 i i.2, ⟨k, hk⟩, h3, h4⟩
    have := h2 k hk
    omega
  have horig : origDim g = origDim (plQ h pl j) := by
    show g.2.2.2.2.2.2 = (plQ h pl j).2.2.2.2.2.2
    rw [hgb]
  exact hnu C hCn R _ g hc hic hO hrg hdg hd2 horig

/-- **The types of the six occurrences only merge along a segment, and `ν` does not increase
below a list** (the path argument of `tensor:g7-image-budget`, with
`tensor:g7-centralizer-progress`, when the selected classical product changes; the measure
`ν` of `tensor:tensor-details`).

Under the hypotheses of `W3Deep.g7_nu_run` (`NuHyp`, for `C` large), for two calls `h`, `g` of a
run of the dispatcher `nuDisp C g2p g2s alt t0 alg2` with lists of at least two cosets of Steps
G6, G7, T0–T4 (`W14Run.Multi`), `g` below `h` in its segment (`W14Run.Below`):

* occurrences (the three arguments and their formal duals) of the same type at `h` have the same
  type at `g`, for the selected classical products of `h` and of `g` (`W14Run.SameType`; this is
  the field `W14Run.NuRun.merge`);
* for every restricted comparison `c` of the plan of `h` (a quotient child, with the bookkeeping of
  `h`) from which `g` is reached by a path in the segment, the measure `W14G7P.nuSel` (the sum of
  the prime-field dimensions of the distinct nontrivial simple constituents of the selected
  classical product on the arguments and their duals) is at `g` at most its value at `c`.

Why it is true (`tensor:g7-image-budget`). Until the reset test holds, the argument dimensions stay
above `127/128` of the reference dimensions, so each occurrence has at most one continuing
constituent of dimension greater than `127 a_i/128`; the calls along the path are restrictions of
the call to subgroups (`(tensor:restricted-call)`) and to subquotients of its arguments (Step G1),
and the occurrences of `g` are these unique large constituents. When the selected classical
product changes, `tensor:g7-centralizer-progress` gives a subgroup `L` of the new group lying in
the old product's full preimage and mapping onto the new product; the old intertwiners commute
with `L` and pass to its simple constituents, so two previously isomorphic occurrences remain
isomorphic. Likewise every nontrivial simple constituent of the new product on the arguments of
`g` and their duals is a composition factor of the restriction to `L` of a nontrivial simple
constituent of the product of `c` on its arguments and their duals, and distinct new constituents
coming from one old constituent are distinct composition factors of its restriction, so their
dimensions sum to at most its dimension.

Proved (wave 19) from the second part, `seg_nu` (proved in wave 20), and the following. Along the segment
the calls are restrictions (`seg_restr`, from `nu_kids`: the children of Steps G1, G6, G7 and T0–T4
keeping the bookkeeping are restrictions, `W19Nu.restr_qCall`, `W19Nu.restr_fCall`,
`W19Nu.restr_qT`, `W19Nu.restr_sameFrame`; those of Steps G4, G5 meet the reset test), so `g` is a
restriction of `h` (`W19Nu.Restr`) with arguments of more than half the dimension; then the types
merge by `W19Nu.sameType_restr`. Instead of the subgroup `L`, the proof uses the second derived
subgroup `E` of the preimage of the new product (perfect modulo `O_p`, `W18Nu.Dh_perf`), which
keeps the old intertwiners (`W18Nu.kappa`), and the uniqueness of the large constituents
(`W19Nu.merge`, Jordan–Hölder). -/
theorem seg_types : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ h g, GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C h →
      GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C g →
      GroupIso.W14Run.Below R (nuDisp C g2p g2s alt t0 alg2) h g →
      (∀ a b, GroupIso.W14Run.SameType C h a b → GroupIso.W14Run.SameType C g a b) ∧
      ∀ (pl : TPlan) (j π : ℕ), ((nuDisp C g2p g2s alt t0 alg2).loc h).1 = some pl →
        j < pl.1.length → (plQ h pl j).2 = h.2 →
        SegPath R (nuDisp C g2p g2s alt t0 alg2).loc (nuDisp C g2p g2s alt t0 alg2).fib
          (plQ h pl j) g π →
        GroupIso.W14G7P.nuSel C g ≤ GroupIso.W14G7P.nuSel C (plQ h pl j) := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ck, hkids⟩ := nu_kids κ β
  obtain ⟨Cr, hsr⟩ := seg_restr κ β
  obtain ⟨Ci, hIn⟩ := g7In_run κ β
  obtain ⟨Cn, hnu⟩ := seg_nu κ β
  refine ⟨max (max (max Cv Ck) (max Cr Ci)) (max Cn GroupIso.W9Deep.lcC1),
    fun C hC g2s g2p C₀ alg2 alt t0 R H h g hh hg hb => ?_⟩
  have hCv : Cv ≤ C := by omega
  have hCk : Ck ≤ C := by omega
  have hCr : Cr ≤ C := by omega
  have hCi : Ci ≤ C := by omega
  have hCn : Cn ≤ C := by omega
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C := by omega
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  -- `g` is a restriction of `h` with argument dimensions at most those of `h`
  have hInh : G7In R C h := hIn C hCi g2s g2p C₀ alg2 alt t0 R H h hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hIng : G7In R C g := hIn C hCi g2s g2p C₀ alg2 alt t0 R H g hg.2.1 hg.2.2.1 hg.2.2.2.1
  have hrestr : GroupIso.W19Nu.Restr h g ∧ ∀ i < 3, g.1.d i ≤ h.1.d i := by
    obtain ⟨pl, j, c, π, hpl, hj, hkid, hcb, hpath⟩ := hb
    have hrh := hh.2.1
    have hih := hInh.init
    have hkc : SegKid h c ∧ Reach R A.loc A.fib c := by
      rcases hkid with rfl | ⟨a, gs, hpost, rfl⟩
      · exact ⟨(hkids C hCk g2s g2p C₀ alg2 alt t0 R H h hrh hih pl hpl).1 j hj hcb,
          Reach.quot hrh hpl hj⟩
      · exact ⟨(hkids C hCk g2s g2p C₀ alg2 alt t0 R H h hrh hih pl hpl).2 j hj a gs hpost hcb,
          Reach.fibre hrh hpl hj hpost⟩
    obtain ⟨hk, hrc⟩ := hkc
    have hic : Initialized c := by unfold Initialized; rw [hcb]; exact hih
    have hc : TInv R c := hinv C hCv g2s g2p C₀ alg2 alt t0 R H c hrc
    have hgb : g.2 = c.2 := by
      clear hk
      induction hpath with
      | start => rfl
      | quot _ _ _ hb' _ => exact hb'
      | fibre _ _ _ _ hb' _ => exact hb'
    rcases hsr C hCr g2s g2p C₀ alg2 alt t0 R H c g π hrc hic hpath with hz | ⟨hdg, hsg⟩
    · exact absurd hz hIng.nz
    rcases hsg with hs | hrg
    · exact absurd hs hIng.ns
    rcases hk with hz | ⟨hdc, hsc⟩
    · exfalso
      have e := GroupIso.W17Nu.segPath_leaf
        (GroupIso.W17Nu.loc_none_of_zeroB A hic ((zeroB_iff hc).2 hz)) hpath
      subst e
      exact hIng.nz hz
    rcases hsc with hs | hrc'
    · exact absurd (GroupIso.W7Deep.smallerNow_of_le' hs hgb hdg) hIng.ns
    exact ⟨GroupIso.W19Nu.Restr.trans hc hrc' hrg, fun i hi => (hdg i hi).trans (hdc i hi)⟩
  refine ⟨fun a b hab => ?_, fun pl j π hpl hj hcb hpath => ?_⟩
  · -- types only merge (`W19Nu.sameType_restr`)
    have hgb : g.2 = h.2 := by
      obtain ⟨pl, j, c, π, -, -, -, hcb, hpath⟩ := hb
      rw [← hcb]
      clear hcb
      induction hpath with
      | start => rfl
      | quot _ _ _ hb' _ => exact hb'
      | fibre _ _ _ _ hb' _ => exact hb'
    have hd : ∀ k < 3, h.1.d k < 2 * g.1.d k := by
      intro k hk
      have h1 := GroupIso.W14Run.dim_le_ref hInh.tinv rfl hInh.init k hk
      have h2 := GroupIso.W14Run.dim_le_ref hIng.tinv rfl hIng.init
      have hr : refDim g k = refDim h k := GroupIso.W7Deep.refDim_eq_of_book hgb k
      have hpos := GroupIso.W4Deep.dims_pos' hIng.tinv hIng.nz k hk
      have hns : ¬ (0 < refDim g k ∧ 128 * g.1.d k ≤ 127 * refDim g k) := by
        rintro ⟨h3, h4⟩
        exact hIng.ns ⟨fun i => h2 i i.2, ⟨k, hk⟩, h3, h4⟩
      have := h2 k hk
      omega
    have hO : ∀ f, G7In R C f → GroupIso.W19Nu.Occ7 R C f := fun f hf =>
      ⟨hf.tinv, hf.init, hf.nz, hf.irr, hf.prim, hf.exit, hf.np⟩
    exact GroupIso.W19Nu.sameType_restr hC6 (hO h hInh) (hO g hIng) hrestr.1 hd hab
  · -- `ν` does not increase below a list (`seg_nu`)
    have hrc : Reach R A.loc A.fib (plQ h pl j) := Reach.quot hh.2.1 hpl hj
    have hic : Initialized (plQ h pl j) := by unfold Initialized; rw [hcb]; exact hInh.init
    rcases hsr C hCr g2s g2p C₀ alg2 alt t0 R H _ g π hrc hic hpath with hz | ⟨hdg, hsg⟩
    · exact absurd hz hIng.nz
    rcases hsg with hs | hrg
    · exact absurd hs hIng.ns
    exact hnu C hCn g2s g2p C₀ alg2 alt t0 R H h g hh hg hb pl j π hpl hj hcb hpath hrg hdg

/-- **On the input of Step G7 the two forms of the measure `ν` agree** (from
`thm:large-component`(3), `thm:large-component`, and the Jordan–Hölder theorem; the measure `ν` of
`tensor:tensor-details`, with the required duals of `tensor:g7-offdiagonal-progress` and the tagging of `tensor:g7-image-budget`).

For `C` large, on every call `f` that is an input of Step G7 (`G7In`: the arguments are irreducible
natural modules of large classical components, of multiplicity one), the measure `W14Run.nu`
(the sum of the dimensions of the distinct types of the six occurrences for the preimage of the
selected classical product, each counted once) equals `W14G7P.nuSel` (the sum of the prime-field
dimensions of the distinct nontrivial simple constituents of the selected classical product on the
three arguments and their duals, each counted once).

Why it is true. The selected classical product `D` acts on `V_0 ⊕ V_1 ⊕ V_2` through the joint
matrices of elements of its preimage `D̂ ≤ H`, so `V ⊕ V^*` is, as a `D`-module, the direct sum of
the six occurrences. Each argument `V_k` is the natural module of a large classical component
`S_k` (`W11Deep.G2Exit`), which is the image of a factor selected in `D` (`thm:large-component`(3),
`DSpec.covers`); so each occurrence is a simple `D`-module on which `D` acts nontrivially. By
Jordan–Hölder every simple subquotient of `V ⊕ V^*` is isomorphic to one of the occurrences, and two
occurrences are isomorphic as `D`-modules exactly when they have the same type. Hence a largest
family of pairwise non-isomorphic nontrivial simple subquotients consists of one occurrence of each
type, and its total dimension is `ν`.

Proved (wave 17) with `C₁ = W9Deep.lcC1` from `W17Nu.nu_eq_nuSel_of` (`TTI2/Deep/W17Nu/Bridge.lean`):
the irreducibility and nontriviality of `D̂` on each argument is `W13Cover.arg_D`, on the duals by
orthogonality (`W17Nu.dual_irr`), and the count is `W17Nu.Decomp.typeSum_eq`
(`TTI2/Deep/W17Nu/Types.lean`). -/
theorem nu_eq_nuSel : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt), G7In R C f →
    GroupIso.W14Run.nu C f = GroupIso.W14G7P.nuSel C f :=
  ⟨GroupIso.W9Deep.lcC1, fun _ hC _ _ hf =>
    nu_eq_nuSel_of hf.tinv hC hf.init hf.irr hf.prim hf.exit hf.np⟩

/-- **A bad-tuple family of Step G7 is final** (`tensor:g7-image-budget`,
with `tensor:g7-centralizer-progress`): the first part of `tuple_final`.

Under the hypotheses of `W3Deep.g7_nu_run` (`NuHyp`, for `C` large), if a call `g` of a run of the
dispatcher `nuDisp C g2p g2s alt t0 alg2` with a list of at least two cosets of Steps G6, G7,
T0–T4 lies below such a call `h` in its segment and Step G7 does not reach an ordinary comparison
at `h`, then the plan of `h` is not a bad-tuple family (`W14G7P.TupleCharge`).

Proof. The list of `h` is a family of restricted comparisons `qT` of `tCall C h` with trivial
fibres (as in `nu_kids`), so `g` lies below a restricted comparison `c` of the plan, of which it is
a restriction (`seg_restr`; a trivial fibre has no list below it, and `g` fails the reset test).
If the plan were a bad-tuple family, `W14G7P.NatSmall` would hold at `c` for an argument `k`, and
`W20Cent.natSmall_restr` (`tensor:g7-centralizer-progress`) would give
`64 dim V_k(g) ≤ 63 dim V_k(h)`, while `g` fails the reset test: `128 dim V_k(g) > 127 a_k` with
`dim V_k(h) ≤ a_k` ("a flag quotient already this small meets the test", `tensor:g7-image-budget`). -/
theorem tuple_final_g7 : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ h g, GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C h →
      GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C g →
      GroupIso.W14Run.Below R (nuDisp C g2p g2s alt t0 alg2) h g →
      GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C h) = none →
        ∀ pl, ((nuDisp C g2p g2s alt t0 alg2).loc h).1 = some pl →
          ¬ GroupIso.W14G7P.TupleCharge C (GroupIso.W9Deep.tCall C h) pl := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ci, hIn⟩ := g7In_run κ β
  obtain ⟨Cr, hsr⟩ := seg_restr κ β
  obtain ⟨Cn, hnsr⟩ := GroupIso.W20Cent.natSmall_restr
  refine ⟨max (max Cv Ci) (max Cr Cn), fun C hC g2s g2p C₀ alg2 alt t0 R H h g hh hg hb he pl
    hpl htc => ?_⟩
  have hCv : Cv ≤ C := by omega
  have hCi : Ci ≤ C := by omega
  have hCr : Cr ≤ C := by omega
  have hCn : Cn ≤ C := by omega
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  have hInh : G7In R C h := hIn C hCi g2s g2p C₀ alg2 alt t0 R H h hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hIng : G7In R C g := hIn C hCi g2s g2p C₀ alg2 alt t0 R H g hg.2.1 hg.2.2.1 hg.2.2.2.1
  have hls := GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hh.1 hh.2.2.1
  have h5 : GroupIso.W6Deep.g5A C h = none := hh.2.2.2.1
  -- the plan of `h`: restricted comparisons of `tCall C h`, with trivial fibres
  have e5 : A.g5 h = g7Full (GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt))
      (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2) t0 alg2 GroupIso.W13Glue.t4A
      (GroupIso.W9Deep.tCall C h) := by
    show g5With C _ h = _
    simp [g5With, g6Of, h5]
  have hpl5 : (A.g5 h).1 = some pl := by rw [← hls.1]; exact hpl
  rw [e5] at hpl5
  have hplA : (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C h)
      (alt (GroupIso.W9Deep.tCall C h)).2).1 = some pl := by
    simpa [g7Full, GroupIso.W12Glue.g7Of, he, GroupIso.W14G7P.coreOfAlt] using hpl5
  obtain ⟨-, -, hpleq⟩ := GroupIso.W14G7P.locOf_plan hplA
  have hfz : ∀ j a gs, ZeroN (A.fib (h, j, (a, gs))) := by
    intro j a gs
    rw [hls.2 _ rfl]
    show ZeroN (fib5With C _ (h, j, (a, gs)))
    simp only [fib5With, h5, Option.elim_none, fib6Of, GroupIso.W12Glue.fib7Of]
    rcases GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C h) with
      _ | g' <;> exact GroupIso.W11DeepT.zeroN_fibT _
  obtain ⟨-, k, hk, hNS⟩ := htc
  obtain ⟨pl', j, c, π, hpl', hj, hkid, hcb, hpath⟩ := hb
  have hpp : pl' = pl := by rw [hpl] at hpl'; exact (Option.some.inj hpl').symm
  subst hpp
  have hgb : g.2 = c.2 := by
    clear hkid
    induction hpath with
    | start => rfl
    | quot _ _ _ hb' _ => exact hb'
    | fibre _ _ _ _ hb' _ => exact hb'
  rcases hkid with rfl | ⟨a, gs, hpost, rfl⟩
  swap
  · -- a trivial fibre has no list below it
    have hic : Initialized (A.fib (h, j, (a, gs))) := by
      unfold Initialized; rw [hcb]; exact hInh.init
    have hcT : TInv R (A.fib (h, j, (a, gs))) :=
      hinv C hCv g2s g2p C₀ alg2 alt t0 R H _ (Reach.fibre hh.2.1 hpl hj hpost)
    have e := GroupIso.W17Nu.segPath_leaf
      (GroupIso.W17Nu.loc_none_of_zeroB A hic ((zeroB_iff hcT).2 (hfz j a gs))) hpath
    subst e
    exact hIng.nz (hfz j a gs)
  -- `g` lies below the restricted comparison `c` of the plan
  have hrc : Reach R A.loc A.fib (plQ h pl' j) := Reach.quot hh.2.1 hpl hj
  have hc : TInv R (plQ h pl' j) := hinv C hCv g2s g2p C₀ alg2 alt t0 R H _ hrc
  have hic : Initialized (plQ h pl' j) := by unfold Initialized; rw [hcb]; exact hInh.init
  rcases hsr C hCr g2s g2p C₀ alg2 alt t0 R H _ g π hrc hic hpath with hz | ⟨hdg, hsg⟩
  · exact hIng.nz hz
  rcases hsg with hs | hrg
  · exact hIng.ns hs
  have horig : origDim g = origDim (plQ h pl' j) := by
    show g.2.2.2.2.2.2 = (plQ h pl' j).2.2.2.2.2.2
    rw [hgb]
  have hlen : j < pl'.2.length := by
    rw [hpleq] at hj ⊢
    simpa [GroupIso.W11DeepT.planT] using hj
  have hpq : plQ (GroupIso.W9Deep.tCall C h) pl' j = plQ h pl' j := by
    simp only [plQ]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  have hNSc := hNS j hj
  rw [hpq] at hNSc
  have hO : GroupIso.W19Nu.Occ7 R C g :=
    ⟨hIng.tinv, hIng.init, hIng.nz, hIng.irr, hIng.prim, hIng.exit, hIng.np⟩
  have hbound := hnsr C hCn R _ g _ k hc hic hO hrg hdg horig hk hNSc
  have hdt : (GroupIso.W9Deep.tCall C h).1.d k = h.1.d k := by
    obtain ⟨N, c', x, y, e⟩ := GroupIso.W12Glue.sameFrame_tCall C h
    rw [e]
    rfl
  rw [hdt] at hbound
  -- `g` fails the reset test
  have h1 := GroupIso.W14Run.dim_le_ref hInh.tinv rfl hInh.init k hk
  have h2 := GroupIso.W14Run.dim_le_ref hIng.tinv rfl hIng.init
  have hr : refDim g k = refDim h k := GroupIso.W7Deep.refDim_eq_of_book (hgb.trans hcb) k
  have hpos := GroupIso.W4Deep.dims_pos' hIng.tinv hIng.nz k hk
  have hns : ¬ (0 < refDim g k ∧ 128 * g.1.d k ≤ 127 * refDim g k) := by
    rintro ⟨h3, h4⟩
    exact hIng.ns ⟨fun i => h2 i i.2, ⟨k, hk⟩, h3, h4⟩
  have := h2 k hk
  omega

/-- **A same-type tuple choice of Step T2 is final** (`tensor:g7-image-budget`,
with `tensor:field-quotient-alternative`(ii), and `tensor:g7-centralizer-progress`):
the second part of `tuple_final`. Split off and proved in wave 20.

Under the hypotheses of `W3Deep.g7_nu_run` (`NuHyp`, for `C` large), if a call `g` of a run of the
dispatcher `nuDisp C g2p g2s alt t0 alg2` with a list of at least two cosets of Steps G6, G7,
T0–T4 lies below such a call `h` in its segment, Step G7 reaches the ordinary comparison `g'` at
`h`, and Step T0 returns an outcome `o` after finding the same type, then `o` is not a same-type
tuple choice of Step T2 (`W14T23.TupleCharge`: the group `K` of the cosets fixes a triple `S`
failing the test of Step T2).

Why it is true (`tensor:g7-image-budget`, `tensor:g7-centralizer-progress`, `tensor:field-quotient-alternative`). The children of `h` are the
restricted comparisons in the cosets of `K`, and `g` is a restriction of one of them
(`seg_restr`), with the occurrence `A₂` of `g` simple for the third derived subgroup of the
selected product of `g`, which maps into `K⁽³⁾` and has more than `127/128` of the dimension of
`A₂` (`g` fails the reset test). The third derived subgroup of `K` centralizes the algebra
`𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` (`K` fixes the marks and the contractions, `[K, K]` centralizes
`𝔽 = End_D(A₂)`, and the multiplier of the recorded pairing is a homomorphism to `𝔽^×` on
`[K, K]`; as in `W19NatSmall.derived_comm_tAlg`). A simple constituent of more than half the
dimension of `A₂` commuting with `𝓑_S` gives a field quotient of `𝓑_S` whose kernel annihilates a
subspace of dimension at least `f (a - ⌊a/32⌋)` (`W19NatSmall.qpass_of_simple`), so `S` would pass
the test of Step T2.

Proof. As in `tuple_final_g7`, `g` is a restriction of a child `c = qT g' gs u` of `h`, `u` a coset
representative of the outcome `o` (correct at `g'` by `W13Glue.T0Spec`, with the charge
`W14T23.ChargeOut` at the permuted call). `W20Cent.natSmall_t2` gives `W14G7P.NatSmall` at `c` for
the argument that is `A₂` of the permuted call (the dual simple constituents of `V₂` and the test
of Step T2 in the setting of `W19NatSmall.derived_comm_tAlg`), and `W20Cent.natSmall_restr` with
the reset test gives the contradiction. -/
theorem tuple_final_t2 : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ h g, GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C h →
      GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C g →
      GroupIso.W14Run.Below R (nuDisp C g2p g2s alt t0 alg2) h g →
      ∀ (g' : CallSt) (o : GroupIso.W11DeepT.TCore),
        GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C h) =
          some g' →
        t0 g' = some o → GroupIso.W13T.sameType C (GroupIso.W14T23.permC g').1 ≠ none →
        ¬ GroupIso.W14T23.TupleCharge R C (GroupIso.W14T23.permC g') o := by
  intro κ β
  obtain ⟨Cv, hinv⟩ := nu_inv κ β
  obtain ⟨Ci, hIn⟩ := g7In_run κ β
  obtain ⟨Cr, hsr⟩ := seg_restr κ β
  obtain ⟨Cn, hnsr⟩ := GroupIso.W20Cent.natSmall_restr
  refine ⟨max (max (max Cv Ci) (max Cr Cn)) GroupIso.W9Deep.lcC1, fun C hC g2s g2p C₀ alg2 alt t0 R
    H h g hh hg hb g' o e e0 hst htc => ?_⟩
  have hCv : Cv ≤ C := by omega
  have hCi : Ci ≤ C := by omega
  have hCr : Cr ≤ C := by omega
  have hCn : Cn ≤ C := by omega
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := by omega
  set core := GroupIso.W14G7P.coreOfAlt alt with hcore
  set A := nuDisp C g2p g2s alt t0 alg2 with hA
  -- the specification of the remaining alternatives of Step G7 from that of `alt`
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
        (core (GroupIso.W9Deep.tCall C f)) ∧
      ((core (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (core g).2)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (core (GroupIso.W9Deep.tCall C f)).2)) := by
    intro R f hf hz hx
    have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := H.halt R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
      fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
  have hInh : G7In R C h := hIn C hCi g2s g2p C₀ alg2 alt t0 R H h hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hIng : G7In R C g := hIn C hCi g2s g2p C₀ alg2 alt t0 R H g hg.2.1 hg.2.2.1 hg.2.2.2.1
  obtain ⟨hfh, hrh, hsh, h5h, pl, hpl, -⟩ := hh
  obtain ⟨hlg, hfg⟩ := GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hfh hsh
  have hloc : A.loc h = g7Full (GroupIso.W12G7.ordOf core) (fun g => (core g).2) t0 alg2
      GroupIso.W13Glue.t4A (GroupIso.W9Deep.tCall C h) := by
    rw [hlg]; simp [A, dispCore, dispG7, g5With, g6Of, h5h, ← hcore]
  -- the child of `h` above `g` is a restricted comparison: below a trivial fibre there is no list
  obtain ⟨pl', j, c, π, hpl', hj, hkid, hcb, hpath⟩ := hb
  rw [hpl, Option.some.injEq] at hpl'
  subst hpl'
  have hcq : c = plQ h pl j := by
    rcases hkid with hc | ⟨a, gs, -, hc⟩
    · exact hc
    · exfalso
      have hfe : A.fib (h, j, (a, gs)) = GroupIso.W12Glue.fib7Of (GroupIso.W12G7.ordOf core)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C h, j, (a, gs)) := by
        rw [hfg _ rfl]; simp [A, dispCore, dispG7, fib5With, fib6Of, h5h, ← hcore]
      have hz : zeroB c = true := by
        rw [hc, hfe]
        unfold GroupIso.W12Glue.fib7Of
        rcases GroupIso.W12G7.ordOf core (GroupIso.W9Deep.tCall C h) with _ | g' <;> rfl
      have hi : Initialized c := by unfold Initialized; rw [hcb]; exact hsh.1
      have he := GroupIso.W17Nu.segPath_leaf (GroupIso.W17Nu.loc_none_of_zeroB A hi hz) hpath
      subst he
      exact hg.2.2.1.2.1 ((zeroB_iff hg.1).1 hz)
  subst hcq
  have hgb : g.2 = (plQ h pl j).2 := by
    clear hkid
    induction hpath with
    | start => rfl
    | quot _ _ _ hb' _ => exact hb'
    | fibre _ _ _ _ hb' _ => exact hb'
  -- the ordinary comparison `g'` and the outcome `o` of Step T0
  have hfr := GroupIso.W12Glue.sameFrame_tCall C h
  obtain ⟨hfr', hg', hord, -⟩ := (g7Loc_of_core hspec hInh).ord g' e
  have hfr'' : GroupIso.W12Glue.SameFrame h g' := hfr.trans hfr'
  have hTIn : GroupIso.W12Glue.TIn R C g' :=
    ⟨hg', hfr''.init hInh.init, hord,
      fun k hk => by rw [hfr''.d]; exact GroupIso.W10DeepG2.d_pos hfh hInh.nz hk,
      fun k hk => hfr''.irr (hInh.irr k hk), fun k hk => hfr''.prim (hInh.prim k hk),
      fun k hk => hfr''.largeCl (hInh.exit k hk), fun k hk => hfr''.notPaper (hInh.np k hk),
      hfr''.argFactorAll hInh.fac⟩
  rw [hloc] at hpl
  have hplT : (GroupIso.W11DeepT.tStep (GroupIso.W12Glue.coreOf t0
      (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A) g').1 = some pl := by
    simpa [g7Full, GroupIso.W12Glue.g7Of, e] using hpl
  unfold GroupIso.W11DeepT.tStep at hplT
  rcases ez : GroupIso.W11DeepT.zeroT g' with _ | a
  swap
  · rw [ez] at hplT; simp at hplT
  rw [ez, Option.elim_none] at hplT
  obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg' ez
  have hoo : GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A g' =
      o := by simp [GroupIso.W12Glue.coreOf, e0]
  rw [hoo] at hplT
  obtain ⟨hon, -, hpleq⟩ := GroupIso.W14G7P.locOf_plan hplT
  have hcore0 := ((H.ht0 R g' hTIn).1 hx hy).1 o e0
  have hcov := hcore0.cover hon
  obtain ⟨hT'', -, -, -⟩ := ((H.ht0 R g' hTIn).2 hx hy).2 o e0
  have hj' : j < o.2.1.length := by
    rw [hpleq] at hj
    simpa [GroupIso.W11DeepT.planT] using hj
  set u := o.2.1.getD j [] with hu
  have huo : u ∈ o.2.1 := GroupIso.Deg2.Alg.getD_mem_of_lt hj' []
  have hcqT : plQ h pl j = GroupIso.W11DeepT.qT g' o.2.2 u := by
    have := (GroupIso.W11DeepT.planT_getD (f := g') (gs := o.2.2) hj').1
    rw [← hpleq] at this
    rw [← this]
    simp only [plQ]
    have hlen : j < pl.2.length := by
      rw [hpleq]; simpa [GroupIso.W11DeepT.planT] using hj'
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  -- the restricted comparison `c` and the restriction `g` of it
  have hrc : Reach R A.loc A.fib (plQ h pl j) := Reach.quot hrh (by rw [hloc]; exact hpl) hj
  have hc : TInv R (plQ h pl j) := hinv C hCv g2s g2p C₀ alg2 alt t0 R H _ hrc
  have hic : Initialized (plQ h pl j) := by unfold Initialized; rw [hcb]; exact hInh.init
  rcases hsr C hCr g2s g2p C₀ alg2 alt t0 R H _ g π hrc hic hpath with hz | ⟨hdg, hsg⟩
  · exact hIng.nz hz
  rcases hsg with hs | hrg
  · exact hIng.ns hs
  have horig : origDim g = origDim (plQ h pl j) := by
    show g.2.2.2.2.2.2 = (plQ h pl j).2.2.2.2.2.2
    rw [hgb]
  have horig' : origDim (GroupIso.W11DeepT.qT g' o.2.2 u) = origDim g' := by
    rw [← hcqT]
    show (plQ h pl j).2.2.2.2.2.2 = g'.2.2.2.2.2.2
    rw [hcb, hfr''.book]
  -- the bad-tuple alternative of `tensor:field-quotient-alternative` at the children
  rw [hcqT] at hc
  obtain ⟨k, hk, hNS⟩ := GroupIso.W20Cent.natSmall_t2 hC1 hTIn hT'' hst htc hcov huo hc horig'
  have hO : GroupIso.W19Nu.Occ7 R C g :=
    ⟨hIng.tinv, hIng.init, hIng.nz, hIng.irr, hIng.prim, hIng.exit, hIng.np⟩
  rw [hcqT] at hrg hdg horig hic
  have hbound := hnsr C hCn R _ g _ k hc hic hO hrg hdg horig hk hNS
  rw [hfr''.d] at hbound
  -- `g` fails the reset test
  have h2 := GroupIso.W14Run.dim_le_ref hIng.tinv rfl hIng.init
  have hr : refDim g k = refDim h k := GroupIso.W7Deep.refDim_eq_of_book (hgb.trans hcb) k
  have h1 := GroupIso.W14Run.dim_le_ref hInh.tinv rfl hInh.init k hk
  have hpos := GroupIso.W4Deep.dims_pos' hIng.tinv hIng.nz k hk
  have hns : ¬ (0 < refDim g k ∧ 128 * g.1.d k ≤ 127 * refDim g k) := by
    rintro ⟨h3, h4⟩
    exact hIng.ns ⟨fun i => h2 i i.2, ⟨k, hk⟩, h3, h4⟩
  have := h2 k hk
  omega

/-- **A tuple choice is final** (`tensor:g7-image-budget`, with
`tensor:field-quotient-alternative`(ii), and `tensor:g7-centralizer-progress`).
Proved (wave 20) from its two parts `tuple_final_g7` and `tuple_final_t2`.

Under the hypotheses of `W3Deep.g7_nu_run` (`NuHyp`, for `C` large), if a call `g` of a run of the
dispatcher `nuDisp C g2p g2s alt t0 alg2` with a list of at least two cosets of Steps G6, G7,
T0–T4 lies below such a call `h` in its segment, then the list of `h` is not a tuple choice:

* if Step G7 does not reach an ordinary comparison at `h` (exits (a), (b)), its plan is not a
  bad-tuple family (`W14G7P.TupleCharge`: at most `p^{6c}` cosets and an argument `k` on which
  every child has only large natural constituents of dimension at most `63/64 dim V_k`,
  `W14G7P.NatSmall`);
* if Step G7 reaches the ordinary comparison `g'` and Step T0 returns an outcome `o` after finding
  the same type, `o` is not a same-type tuple choice of Step T2 (`W14T23.TupleCharge`: the group of
  the cosets fixes a triple failing the test of Step T2).

Why it is true (`tensor:g7-image-budget`). The bad-tuple alternative of
`tensor:field-quotient-alternative` (with `r = ⌊n/32⌋`, `n ≥ 64`; for Step T2 from the failed test,
for Step G7 by `W14G7P.NatSmall`) bounds every new large natural constituent of the operator
argument by `f(n - r) ≤ (63/64) fn`, and `tensor:g7-centralizer-progress` passes the bound to the
complete stabilizer and to the further restrictions. A call `g` with a list below `h` reaches Step
G6, so its arguments are irreducible natural modules of large classical components
(`W11Deep.G2Exit`) of multiplicity one; the operator argument of `g` would be such a constituent, of
dimension at most `63/64` of the reference dimension, and `g` would meet the reset test
`(tensor:smaller-call)` (`128 dim A_k ≤ 127 a_k`), which a call reaching Step G6 fails: "a flag
quotient already this small meets the test; a nontrivial permuted decomposition or multiplicity
reduction meets it by Steps G4 and G5". -/
theorem tuple_final : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ (g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst) (C₀ : ℕ)
      (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut) (alt : CallSt → GroupIso.W14G7P.AltOut)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (R : TRoot),
    NuHyp κ β C g2s g2p C₀ alg2 alt t0 R →
    ∀ h g, GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C h →
      GroupIso.W14Run.Multi R (nuDisp C g2p g2s alt t0 alg2) C g →
      GroupIso.W14Run.Below R (nuDisp C g2p g2s alt t0 alg2) h g →
      (GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C h) = none →
        ∀ pl, ((nuDisp C g2p g2s alt t0 alg2).loc h).1 = some pl →
          ¬ GroupIso.W14G7P.TupleCharge C (GroupIso.W9Deep.tCall C h) pl) ∧
      ∀ (g' : CallSt) (o : GroupIso.W11DeepT.TCore),
        GroupIso.W12G7.ordOf (GroupIso.W14G7P.coreOfAlt alt) (GroupIso.W9Deep.tCall C h) =
          some g' →
        t0 g' = some o → GroupIso.W13T.sameType C (GroupIso.W14T23.permC g').1 ≠ none →
        ¬ GroupIso.W14T23.TupleCharge R C (GroupIso.W14T23.permC g') o := by
  intro κ β
  obtain ⟨C1, h1⟩ := tuple_final_g7 κ β
  obtain ⟨C2, h2⟩ := tuple_final_t2 κ β
  exact ⟨max C1 C2, fun C hC g2s g2p C₀ alg2 alt t0 R H h g hh hg hb =>
    ⟨h1 C (le_trans (le_max_left _ _) hC) g2s g2p C₀ alg2 alt t0 R H h g hh hg hb,
      h2 C (le_trans (le_max_right _ _) hC) g2s g2p C₀ alg2 alt t0 R H h g hh hg hb⟩⟩

/-- **The loss in `ν` of a high-rank contraction of Step T1** (proved in wave 18; formerly an
algorithmic sub-step:
`tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`, for the observation of Step T1, `tensor:T1`; its charge in `tensor:g7-image-budget`).

For `C` large and every algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`,
`κ = β = 0`, threshold `C₀`), let `g` be an input of the tensor reductions (`W12Glue.TIn`) whose
permuted call `g'' = W14T23.permC g` of Step T0 is an input with `dim A₁` least and the types of
`A₂` and `A₃^*` different (`W13T.sameType C g''.1 = none`), and let `o = W11DeepT.t1With alg2 g''`
be the outcome of Step T1 there. Then every restricted comparison `c` of the plan of the cosets of
`o` at `g` (`W11DeepT.locOf g o`) has `2 c(g) + 256 ν(c) ≤ 256 ν(g)` for the measure
`W14G7P.nuSel` (`c(g) = W12G7.minDim g` the least argument dimension).

Why it is true (`tensor:g7-offdiagonal-progress`, `tensor:g7-image-budget`). The group of the cosets is the stabilizer `K`
of the mark `v ∈ A₁` and of the contraction `C_v(T) : A₂ → A₃^*`, whose rank is
`ρ ≥ dim A₁/64 = c/64` (the rank test of Step T1). The contraction is a `K`-map between the two
distinct types `A₂` and `A₃^*`, so by `tensor:g7-offdiagonal-progress` (with the subgroup `L` of
`tensor:g7-centralizer-progress`) the sum of the distinct new selected natural types satisfies
`ν' ≤ ν - ρ`; hence `2c ≤ 128 ρ ≤ 256 (ν - ν')`.

Proved (wave 18) as `W18Nu.t1_progress_of` (`TTI2/Deep/W18Nu/T1.lean`), with `C₁ = W9Deep.lcC1`.
Instead of the subgroup `L` of `tensor:g7-centralizer-progress` (which uses
`lem:joint-separation`), the proof uses the second derived subgroup `E` of the new selected product
`D'`: `D'` is perfect modulo `O_p` (`thm:large-component`(2)–(3); `W18Nu.selD_perf`), `O_p` acts
trivially on simple subquotients (`W18Nu.pgroup_triv`), and `E` keeps the isomorphisms between old
occurrences of the same type (`W18Nu.sameType_derived`: the commutant of the old product on an
irreducible occurrence is a finite field, on which `H` acts through a cyclic Galois group) and the
contraction. The Jordan–Hölder count (`W18Nu.sum_le_of_decomp`) then gives `ν' + ρ ≤ ν`
(`W18Nu.nuSel_qT_le`); the type test of Step T0 at the permuted call detects the types of `g` by the
same argument (`W18Nu.notSame_of`). -/
theorem t1_progress : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (C₀ : ℕ) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
    (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∀ (R : TRoot) (g : CallSt) (o : GroupIso.W11DeepT.TCore),
      GroupIso.W12Glue.TIn R C g → GroupIso.W12Glue.TIn R C (GroupIso.W14T23.permC g) →
      (GroupIso.W14T23.permC g).1.d 0 ≤ (GroupIso.W14T23.permC g).1.d 1 →
      (GroupIso.W14T23.permC g).1.d 0 ≤ (GroupIso.W14T23.permC g).1.d 2 →
      GroupIso.W13T.sameType C (GroupIso.W14T23.permC g).1 = none →
      GroupIso.W11DeepT.t1With alg2 (GroupIso.W14T23.permC g) = some o →
      ∀ pl, (GroupIso.W11DeepT.locOf g o).1 = some pl → ∀ j < pl.1.length,
        2 * GroupIso.W12G7.minDim g + 256 * GroupIso.W14G7P.nuSel C (plQ g pl j) ≤
          256 * GroupIso.W14G7P.nuSel C g :=
  GroupIso.W18Nu.t1_progress_of

end GroupIso.W17Nu

namespace GroupIso.ThreeTensor.W3Deep

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn encTLoc encFibIn plQ IsRoot)
open GroupIso.ThreeTensor.TTI2

/-- **The charges of the candidate lists along a segment, for any remaining alternatives of Step G7
and any Step T0 meeting their local specifications and charges** (the path
argument of `tensor:g7-image-budget`, with the measure `ν` of `tensor:tensor-details`,
`tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`, `tensor:g7-centralizer-progress`, and
`tensor:field-quotient-alternative`(ii), for the tuple choices).

Under the hypotheses of `g7_run_facts` (the same quantifiers and the same local specifications of
`g2s`, `g2p`, `alg2`, `alt`, `t0`), the dispatcher
`dispCore C g2p g2s (W14G7P.coreOfAlt alt) W11DeepT.fibT t0 alg2` satisfies `W14Run.NuRun`: for two
calls `h`, `g` of a run with lists of at least two cosets of Steps G6, G7, T0–T4, `g` below a child
of `h` in its segment, the types of the six occurrences (the arguments and their formal duals, for
the selected classical product) only merge from `h` to `g`, and the choice at `h` is a high-rank
choice with at most `p^{2 c(h)}` cosets and `2 c(h) ≤ 256 (ν(h) - ν(g))`.

Split off from `g7_run_facts` in wave 16 (its field `RunCore.nu`; the field `RunCore.kern` is
proved there from `W16RunFacts.kerTrans_local`).

Why it is true (`tensor:g7-image-budget`). Along a segment the calls are restrictions of the call to
subgroups of `H` (`W11DeepT.CoverOK`, `W12G7.OrdOK`) and to subquotients of its arguments (Step
G1), and their argument dimensions stay above `127/128` of the reference dimensions (the reset
test `(tensor:smaller-call)`, `TTI2.SmallerNow`); so each occurrence has a unique large
constituent, and types only merge under restriction and selection of these constituents
(`tensor:g7-image-budget`, with `tensor:g7-centralizer-progress` when the selected product changes: a subgroup
of the old preimage maps onto the new product). A list with at least two cosets is a high-rank
choice or a tuple choice. A high-rank choice is the marked family of Step G7 (its charge
`W14G7P.NuCharge` gives `2c ≤ 256 (ν - ν')` for `ν = W14G7P.nuSel` at its children, which is `ν` of
`W14Run.nu` at the calls reaching Step G6, where the arguments are single natural modules), or Step
T1 (`W11DeepT.t1With alg2`, at most `p^{dim A₁}` images of a mark of rank `ρ ≥ dim A₁/64` between
two different types, `ν' ≤ ν - ρ` by `tensor:g7-offdiagonal-progress`); in both cases `ν` does not
increase further along the path. A tuple choice (the bad-tuple family of Step G7,
`W14G7P.TupleCharge`, or Step T2, `W14T23.TupleCharge`) leaves only large natural constituents of
dimension at most `63/64` of an argument (`W14G7P.NatSmall`; for Step T2 by
`tensor:field-quotient-alternative`(ii)), so the group reductions complete the comparison or reach
a reset before another list (`tensor:g7-image-budget`) and no list lies below it in its segment. These facts
concern restrictions of calls and the fixed Step T1, not the particular algorithms `alt`, `t0`.

Proved (wave 17) from `W17Nu.g7In_run` (proved: the calls of a run with lists are inputs of Step
G7), `W17Nu.nu_eq_nuSel` (proved: `W14Run.nu = W14G7P.nuSel` there), `W17Nu.t1_progress` (proved
in wave 18: the loss in `nuSel` of Step T1), `W17Nu.seg_types` (the types only merge, and `nuSel`
does not increase from a child of `h` to `g`; proved in wave 20 with `W17Nu.seg_nu`) and
`W17Nu.tuple_final` (no list lies below a tuple choice; proved in wave 20). The case analysis: the list of `h` comes from exits (a), (b) of Step G7
(`W14G7P.G7Charge`: at most one coset, a bad-tuple family, or a high-rank marked family with
`W14G7P.NuCharge`), or from the tensor reductions on the ordinary comparison `g'` (Step T0 with its
charge `W14T23.T0Charge`: an outcome of Step T1 at the permuted call, an outcome of Steps T2–T3 with
`W14T23.Charge23`, or at most one coset; or Step T1 at `g'` itself, or Step T4 with one coset); the
child of `h` above `g` is a restricted comparison, since below a trivial fibre (`N = 0`) there is no
list (`W17Nu.segPath_leaf`). Then `2c(h) + 256 ν(g) = 2c(h) + 256 nuSel(g) ≤ 2c(h) + 256 nuSel(c) ≤
256 nuSel(h) = 256 ν(h)` for the child `c`. -/
theorem g7_nu_run : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∀ g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) →
    ∀ (C₀ : ℕ) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
      ComputableInPolyTime alg2 GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.encOut →
      (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∀ alt : CallSt → GroupIso.W14G7P.AltOut,
      ComputableInPolyTime alt encCallSt GroupIso.W14G7P.encAlt →
      (∀ (R : TRoot) (f : CallSt), GroupIso.W12G7.G7Hyp R C f →
        GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
        GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
        GroupIso.W14G7P.AltOK R (GroupIso.W9Deep.tCall C f) (alt (GroupIso.W9Deep.tCall C f)) ∧
        ((alt (GroupIso.W9Deep.tCall C f)).1 = none →
          GroupIso.W14G7P.G7Charge C (GroupIso.W9Deep.tCall C f)
            (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C f)
              (alt (GroupIso.W9Deep.tCall C f)).2))) →
    ∀ t0 : CallSt → Option GroupIso.W11DeepT.TCore,
      ComputableInPolyTime t0 encCallSt (encOption GroupIso.W11DeepT.encTCore) →
      (∀ R g, GroupIso.W12Glue.TIn R C g →
        GroupIso.W13Glue.T0Spec R t0 g ∧ GroupIso.W14T23.T0Charge R C alg2 t0 g) →
    ∀ R : TRoot,
      (∀ f J, TInv R f →
          Reach R (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0
            alg2).loc
          (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2).fib
            f →
        Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J →
        G2Pres κ β C f J) →
      GroupIso.W11Deep.G2ExitOK R C
        (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2) →
      GroupIso.W14Run.NuRun R
        (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2) C := by
  intro κ β
  obtain ⟨Ci, hIn⟩ := GroupIso.W17Nu.g7In_run κ β
  obtain ⟨Cs, hseg⟩ := GroupIso.W17Nu.seg_types κ β
  obtain ⟨Ct, htup⟩ := GroupIso.W17Nu.tuple_final κ β
  obtain ⟨C1, ht1⟩ := GroupIso.W17Nu.t1_progress
  obtain ⟨Cb, hbr⟩ := GroupIso.W17Nu.nu_eq_nuSel
  refine ⟨max (max (max Ci Cs) (max Ct C1)) Cb,
    fun C hC g2s hg2s g2p hp C₀ alg2 hpt halg alt haltP hspecA t0 ht0P hT0 R hcorr hexit => ?_⟩
  have hCi : Ci ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hC)
  have hCs : Cs ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hC)
  have hCt : Ct ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hC)
  have hC1 : C1 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hC)
  have hCb : Cb ≤ C := le_trans (le_max_right _ _) hC
  have H : GroupIso.W17Nu.NuHyp κ β C g2s g2p C₀ alg2 alt t0 R :=
    ⟨hg2s, hp, hpt, halg, haltP, hspecA, ht0P, hT0, hcorr, hexit⟩
  set core := GroupIso.W14G7P.coreOfAlt alt with hcore
  set A := dispCore C g2p g2s core GroupIso.W11DeepT.fibT t0 alg2 with hA
  -- the specification of the remaining alternatives of Step G7 from that of `alt`
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
        (core (GroupIso.W9Deep.tCall C f)) ∧
      ((core (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (core g).2)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (core (GroupIso.W9Deep.tCall C f)).2)) := by
    intro R f hf hz hx
    have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := hspecA R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
      fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
  refine ⟨fun h g hh hg hb => (hseg C hCs g2s g2p C₀ alg2 alt t0 R H h g hh hg hb).1,
    fun h g hh hg hb => ?_⟩
  have hseg2 := (hseg C hCs g2s g2p C₀ alg2 alt t0 R H h g hh hg hb).2
  obtain ⟨htupG, htupT⟩ := htup C hCt g2s g2p C₀ alg2 alt t0 R H h g hh hg hb
  have hInh : G7In R C h := hIn C hCi g2s g2p C₀ alg2 alt t0 R H h hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hIng : G7In R C g := hIn C hCi g2s g2p C₀ alg2 alt t0 R H g hg.2.1 hg.2.2.1 hg.2.2.2.1
  have hnuh := hbr C hCb R h hInh
  have hnug := hbr C hCb R g hIng
  obtain ⟨hfh, -, hsh, h5h, pl, hpl, h2⟩ := hh
  obtain ⟨hlg, hfg⟩ := GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hfh hsh
  have hloc : A.loc h = g7Full (GroupIso.W12G7.ordOf core) (fun g => (core g).2) t0 alg2
      GroupIso.W13Glue.t4A (GroupIso.W9Deep.tCall C h) := by
    rw [hlg]; simp [A, dispCore, dispG7, g5With, g6Of, h5h]
  have hp1 : 1 ≤ pOf h := hfh.ok.1.1.one_lt.le
  -- the child of `h` above `g` is a restricted comparison: below a trivial fibre there is no list
  obtain ⟨pl', j, c, π, hpl', hj, hkid, hcb, hpath⟩ := hb
  rw [hpl, Option.some.injEq] at hpl'
  subst hpl'
  have hcq : c = plQ h pl j := by
    rcases hkid with hc | ⟨a, gs, -, hc⟩
    · exact hc
    · exfalso
      have hfe : A.fib (h, j, (a, gs)) = GroupIso.W12Glue.fib7Of (GroupIso.W12G7.ordOf core)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C h, j, (a, gs)) := by
        rw [hfg _ rfl]; simp [A, dispCore, dispG7, fib5With, fib6Of, h5h]
      have hz : zeroB c = true := by
        rw [hc, hfe]
        unfold GroupIso.W12Glue.fib7Of
        rcases GroupIso.W12G7.ordOf core (GroupIso.W9Deep.tCall C h) with _ | g' <;> rfl
      have hi : Initialized c := by unfold Initialized; rw [hcb]; exact hsh.1
      have he := GroupIso.W17Nu.segPath_leaf (GroupIso.W17Nu.loc_none_of_zeroB A hi hz) hpath
      subst he
      exact hg.2.2.1.2.1 ((zeroB_iff hg.1).1 hz)
  subst hcq
  have hgc := hseg2 pl j π hpl hj hcb hpath
  have hfr := GroupIso.W12Glue.sameFrame_tCall C h
  rw [hloc] at hpl
  rcases e : GroupIso.W12G7.ordOf core (GroupIso.W9Deep.tCall C h) with _ | g'
  · -- exits (a), (b) of Step G7: a marked family with its charge
    obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none e
    have hplA : (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C h)
        (alt (GroupIso.W9Deep.tCall C h)).2).1 = some pl := by
      simpa [g7Full, GroupIso.W12Glue.g7Of, e, core, GroupIso.W14G7P.coreOfAlt] using hpl
    rcases (hspecA R h (g7Hyp_of_in hInh) hz hx).2 hn pl hplA with h1 | htc | ⟨hcnt, hdec⟩
    · omega
    · exact absurd htc (htupG e pl (by rw [hloc]; simpa [g7Full, GroupIso.W12Glue.g7Of, e]
        using hpl))
    · refine ⟨fun pl'' hpl'' => ?_, ?_⟩
      · rw [hloc, hpl, Option.some.injEq] at hpl''
        subst hpl''
        rwa [GroupIso.W17Nu.minDim_sameFrame hfr, GroupIso.W17Nu.pOf_sameFrame hfr] at hcnt
      · have hd := hdec j hj
        rw [GroupIso.W17Nu.minDim_sameFrame hfr, ← GroupIso.W17Nu.nuSel_plQ C hfr pl j,
          GroupIso.W17Nu.nuSel_sameFrame C hfr] at hd
        rw [hnuh, hnug]
        omega
  · -- the tensor reductions on the ordinary comparison `g'`
    obtain ⟨hfr', hg', hord, -⟩ := (g7Loc_of_core hspec hInh).ord g' e
    have hfr'' : GroupIso.W12Glue.SameFrame h g' := hfr.trans hfr'
    have hTIn : GroupIso.W12Glue.TIn R C g' :=
      ⟨hg', hfr''.init hInh.init, hord,
        fun k hk => by rw [hfr''.d]; exact GroupIso.W10DeepG2.d_pos hfh hInh.nz hk,
        fun k hk => hfr''.irr (hInh.irr k hk), fun k hk => hfr''.prim (hInh.prim k hk),
        fun k hk => hfr''.largeCl (hInh.exit k hk), fun k hk => hfr''.notPaper (hInh.np k hk),
        hfr''.argFactorAll hInh.fac⟩
    have hplT : (GroupIso.W11DeepT.tStep (GroupIso.W12Glue.coreOf t0
        (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A) g').1 = some pl := by
      simpa [g7Full, GroupIso.W12Glue.g7Of, e] using hpl
    unfold GroupIso.W11DeepT.tStep at hplT
    rcases ez : GroupIso.W11DeepT.zeroT g' with _ | a
    swap
    · rw [ez] at hplT; simp at hplT
    rw [ez, Option.elim_none] at hplT
    obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg' ez
    set o := GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A g'
      with ho
    obtain ⟨hon, -, hpleq⟩ := GroupIso.W14G7P.locOf_plan hplT
    have hlen : pl.1.length = o.2.1.length := by rw [hpleq]; simp [GroupIso.W11DeepT.planT]
    have hnuc := GroupIso.W17Nu.nuSel_plQ C hfr'' pl j
    have hTC0 := (hT0 R g' hTIn).2 hx hy
    -- a high-rank contraction of Step T1 at the permuted call
    have hfin : ∀ q, GroupIso.W14T23.permC g' = q → GroupIso.W12Glue.TIn R C q →
        q.1.d 0 ≤ q.1.d 1 → q.1.d 0 ≤ q.1.d 2 → GroupIso.W13T.sameType C q.1 = none →
        GroupIso.W11DeepT.t1With alg2 q = some o → o.2.1.length ≤ pOf q ^ q.1.d 0 →
        (∀ pl, (A.loc h).1 = some pl → pl.1.length ≤ pOf h ^ (2 * GroupIso.W12G7.minDim h)) ∧
          2 * GroupIso.W12G7.minDim h + 256 * GroupIso.W14Run.nu C g ≤
            256 * GroupIso.W14Run.nu C h := by
      intro q hq hTq h01 h02 hst ht1q hcnt
      subst hq
      have hmq : GroupIso.W12G7.minDim (GroupIso.W14T23.permC g') =
          (GroupIso.W14T23.permC g').1.d 0 := GroupIso.W14Run.minDim_eq_d0 h01 h02
      refine ⟨fun pl'' hpl'' => ?_, ?_⟩
      · rw [hloc, hpl, Option.some.injEq] at hpl''
        subst hpl''
        rw [hlen]
        calc o.2.1.length ≤ pOf (GroupIso.W14T23.permC g') ^ (GroupIso.W14T23.permC g').1.d 0 :=
              hcnt
          _ = pOf h ^ GroupIso.W12G7.minDim h := by
              rw [GroupIso.W15Glue.pOf_permC, ← hmq, GroupIso.W15Glue.minDim_permC,
                GroupIso.W17Nu.pOf_sameFrame hfr'', GroupIso.W17Nu.minDim_sameFrame hfr'']
          _ ≤ pOf h ^ (2 * GroupIso.W12G7.minDim h) := Nat.pow_le_pow_right hp1 (by omega)
      · have hd := ht1 C hC1 C₀ alg2 halg R g' o hTIn hTq h01 h02 hst ht1q pl hplT j hj
        rw [GroupIso.W17Nu.minDim_sameFrame hfr'', ← hnuc,
          GroupIso.W17Nu.nuSel_sameFrame C hfr''] at hd
        rw [hnuh, hnug]
        omega
    rcases e0 : t0 g' with _ | o0
    · -- Step T0 passes to Step T1 at `g'` itself
      obtain ⟨h01, h02, hst⟩ := hTC0.1 e0
      have hpc : GroupIso.W14T23.permC g' = g' := by simp [GroupIso.W14T23.permC, h01, h02]
      have ho' : o = (GroupIso.W11DeepT.t1With alg2 g').elim (GroupIso.W13Glue.t4A g') id := by
        simp [ho, GroupIso.W12Glue.coreOf, e0]
      rcases e1 : GroupIso.W11DeepT.t1With alg2 g' with _ | o1
      · exfalso
        have h4 : o.2.1.length ≤ 1 := by
          rw [ho', e1]
          exact GroupIso.W14Run.t4With_count GroupIso.W13Glue.canA GroupIso.W13Glue.frA g'
        omega
      · have hoo : o = o1 := by rw [ho', e1]; rfl
        rw [← hoo] at e1
        exact hfin g' hpc hTIn h01 h02 hst e1 (GroupIso.W14Run.t1_count hg' e1 hon)
    · -- an outcome of Step T0 with its charge
      have hoo : o = o0 := by simp [ho, GroupIso.W12Glue.coreOf, e0]
      obtain ⟨hTq, h01, h02, hc⟩ := hTC0.2 o0 e0
      rw [← hoo] at hc
      rcases hc with ⟨hst, ht1q, hcnt⟩ | ⟨hst, h23⟩ | hl
      · exact hfin _ rfl hTq h01 h02 hst ht1q hcnt
      · rcases h23 with hne | hl | htc
        · exact absurd hon hne
        · omega
        · rw [hoo] at htc
          exact absurd htc (htupT g' o0 e e0 hst)
      · omega

/-- **What the paper proves about the runs, for any remaining alternatives of Step G7 and any Step
T0 meeting their local specifications and charges** (the restriction of `c`
to the kernel in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`, with
`struct:flag-translations`, and `tensor:insertion-support`(ii), for the kernel of the
action on the arguments, see `W11Deep.KerTrans`; the path argument of `tensor:g7-image-budget`, with the measure `ν` of `tensor:tensor-details`, `tensor:g7-offdiagonal-progress`,
`tensor:what-matching-contraction-operators-forces`, and `tensor:g7-centralizer-progress`).

For all catalogue constants `κ`, `β` there is `C₁` such that for every threshold constant
`C ≥ C₁`, every implementation `g2s` of the solving part of Step G2 meeting its specification,
every polynomial-time presentation step `g2p`, every polynomial-time algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`; Step T1 is
`W11DeepT.t1With alg2`), every polynomial-time case analysis `alt` of `tensor:affine-reduction`
meeting the specification of `W14G7P.g7_alt_paper` (correct outcomes, `W14G7P.AltOK`, with the
charges `W14G7P.G7Charge`: at most one coset, a bad-tuple family whose children have only small
natural constituents on one argument, or a high-rank marked family whose children have `ν`
smaller by at least `2c/256`), and every polynomial-time Step T0 (with Steps T2, T3) `t0` meeting
the specification of `W14T23.t0_exists` (`W13Glue.T0Spec`, with the charges `W14T23.T0Charge`),
for every root parameter `R`: if the presentations of `g2p` are correct on the calls of a run of
the dispatcher `dispCore C g2p g2s (W14G7P.coreOfAlt alt) W11DeepT.fibT t0 alg2` and `g2p` has the
exit property of `tensor:degree-two-exit` on them (`W11Deep.G2ExitOK`), then this dispatcher
satisfies `RunCore`: on the calls of a run reaching Step G6 the translations of the kernel of the
action on the arguments lie in `J(Z)` (`RunCore.kern`), and the charges of the lists along a
segment satisfy `W14Run.NuRun` (the types of the six occurrences only merge, and a list followed by
another list in its segment is a high-rank choice with at most `p^{2c}` cosets and
`2c ≤ 256 (ν - ν')`).

Introduced in wave 15: the run facts that `g7_core_run` bundled with the existence of its
algorithms, now for all algorithms meeting the local specifications that `W14G7P.g7_alt_paper`
and `W14T23.t0_exists` provide. Every child of these steps is a restricted comparison
`(tensor:restricted-call)` built by the fixed construction `W11DeepT.qT` with a subgroup of `H`
(`W11DeepT.CoverOK`), or a trivial fibre, and the ordinary comparison of exit (c) has the group,
argument spaces and transporter of its input (`W12G7.OrdOK`), so these facts concern the
restrictions along the runs, the charges of the lists and the fixed Step T1, not the particular
algorithms; the paper's argument uses nothing else about them (wave 16: no counterexample, and no
property of the paper's algorithms beyond these local specifications enters the argument below).

Proved (wave 16):

* `kern` from the local statement `W16RunFacts.kerTrans_local` (`KerTrans` on a call with the
  invariants `TInv`, `W12Glue.OrigInv`, `W16RunFacts.OrigEq`, `W13Glue.KerI` reaching Step G6;
  proved from the elementary sub-step `W16RunFacts.kerComm_local` by `(Z/J(Z))^D = 0`,
  `W11Deep.g6_cubic`) and the invariants along the run (`reach_inv_ker_loc`, by the run induction of
  `reach_inv_ker`, with the new invariant `W16RunFacts.OrigEq`: `d₀ = 2 Σ_a dim U_a`); the children
  of `W14G7P.coreOfAlt alt` preserve `KerI` and carry the original spaces (`W14G7P.kerOut_of_alt`,
  `W14G7P.origKids_of_alt`), and Steps T0–T4 meet `W12Glue.TSpec` (`W13Glue.tSpec_t4A`);
* `nu` from `g7_nu_run` (proved in wave 17 from the sub-steps `W17Nu.seg_types`,
  `W17Nu.tuple_final` and `W17Nu.t1_progress`; the last is proved in wave 18, the other two in
  wave 20).

Why it is true. `kern`: on the calls of a run the translations of `R = O_p(H)` have composition
factors in spaces `Hom(X_{a,j}, X_{a,i})` of the original flag quotients
(`struct:flag-translations`), hence lie in `J(Z)` by `tensor:insertion-support`(ii) (`tensor:restriction-c-r`); for the kernel `K ⊇ R` of the action on the arguments it then follows from the
conclusion of `tensor:affine-normalization`, as `c_k^b = c_k` for `k ∈ K`. `nu`: see `g7_nu_run`. -/
theorem g7_run_facts : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∀ g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) →
    ∀ (C₀ : ℕ) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
      ComputableInPolyTime alg2 GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.encOut →
      (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∀ alt : CallSt → GroupIso.W14G7P.AltOut,
      ComputableInPolyTime alt encCallSt GroupIso.W14G7P.encAlt →
      (∀ (R : TRoot) (f : CallSt), GroupIso.W12G7.G7Hyp R C f →
        GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
        GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
        GroupIso.W14G7P.AltOK R (GroupIso.W9Deep.tCall C f) (alt (GroupIso.W9Deep.tCall C f)) ∧
        ((alt (GroupIso.W9Deep.tCall C f)).1 = none →
          GroupIso.W14G7P.G7Charge C (GroupIso.W9Deep.tCall C f)
            (GroupIso.W11DeepT.locOf (GroupIso.W9Deep.tCall C f)
              (alt (GroupIso.W9Deep.tCall C f)).2))) →
    ∀ t0 : CallSt → Option GroupIso.W11DeepT.TCore,
      ComputableInPolyTime t0 encCallSt (encOption GroupIso.W11DeepT.encTCore) →
      (∀ R g, GroupIso.W12Glue.TIn R C g →
        GroupIso.W13Glue.T0Spec R t0 g ∧ GroupIso.W14T23.T0Charge R C alg2 t0 g) →
    ∀ R : TRoot,
      (∀ f J, TInv R f →
          Reach R (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0
            alg2).loc
          (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2).fib
            f →
        Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J →
        G2Pres κ β C f J) →
      GroupIso.W11Deep.G2ExitOK R C
        (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2) →
      RunCore R C
        (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2) := by
  intro κ β
  obtain ⟨Ck, hker⟩ := GroupIso.W16RunFacts.kerTrans_local
  obtain ⟨Cn, hnu⟩ := g7_nu_run κ β
  refine ⟨max (max Ck Cn) (max GroupIso.W9Deep.lcC1 17),
    fun C hC g2s hg2s g2p hp C₀ alg2 hpt halg alt haltP hspecA t0 ht0P hT0 R hcorr hexit => ?_⟩
  have hCk : Ck ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hCn : Cn ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC17 : 17 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  refine ⟨?_, hnu C hCn g2s hg2s g2p hp C₀ alg2 hpt halg alt haltP hspecA t0 ht0P hT0 R hcorr
    hexit⟩
  -- the specification of the remaining alternatives of Step G7 from that of `alt`
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
        (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)) ∧
      ((GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (GroupIso.W14G7P.coreOfAlt alt g).2)
          GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R GroupIso.W11DeepT.fibT (GroupIso.W9Deep.tCall C f)
            (GroupIso.W14G7P.coreOfAlt alt (GroupIso.W9Deep.tCall C f)).2)) := by
    intro R f hf hz hx
    have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := hspecA R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    exact ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn),
      fun hn => ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn⟩⟩
  have hT : ∀ R g, GroupIso.W12Glue.TIn R C g →
      GroupIso.W12Glue.TSpec R t0 GroupIso.W13Glue.t4A g :=
    fun R g hg => GroupIso.W13Glue.tSpec_t4A hg (hT0 R g hg).1
  -- the invariants along the run, with the kernel translations from the local statement
  have hinv : ∀ f, Reach R (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt)
        GroupIso.W11DeepT.fibT t0 alg2).loc
      (dispCore C g2p g2s (GroupIso.W14G7P.coreOfAlt alt) GroupIso.W11DeepT.fibT t0 alg2).fib f →
      TInv R f ∧ GroupIso.W12Glue.OrigInv f ∧ GroupIso.W16RunFacts.OrigEq f ∧
        GroupIso.W13Glue.KerI f := by
    intro f hr
    refine reach_inv_ker_loc hC6 hC17 hg2s hcorr hexit
      (fun f hf _ horig heq hk hs h5 hnp hex => hker C hCk R f hf horig heq hk hs.1 hs.2.1
        hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.2.1 h5 hnp hex) ?_ hr
    intro f hf _ hk hs h5 hnp hex hin
    have hIn : G7In R C f := ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
      GroupIso.W13Glue.kerI_argFactorAll hf hk, hin, h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩
    obtain ⟨h1, -, -, h4, h5'⟩ := g7Full_spec halg (hT R) hIn (g7Loc_of_core hspec hIn)
    refine ⟨h1, h4, h5' hk fun he hkg => ?_⟩
    obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hspec R f (g7Hyp_of_in hIn) hz hx).2 hn).2 hkg
  intro f hf hr hs h5 hnp hex
  obtain ⟨-, horig, heq, hk⟩ := hinv f hr
  exact hker C hCk R f hf horig heq hk hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.2.1 h5 hnp hex

/-- **The remaining alternatives of Step G7, Steps T0, T2, T3, and what the paper proves about
the calls of a run reaching Step G6** (algorithmic sub-step: `tensor:algorithm` (G7), `tensor:tensor-reductions`
(T0, T2, T3); `tensor:affine-reduction` (statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`) for the
remaining alternatives of Step G7, `tensor:tensor-reduction` (proof of `tensor:tensor-details`) for Steps
T0, T2, T3; the restriction of `c` to the kernel in the proof of `tensor:affine-normalization`
(`tensor:restriction-c-r`, with `struct:flag-translations`, and `tensor:insertion-support`(ii)); `tensor:state` for the actions and translations through the original spaces;
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for the charges of the candidate lists, with the measure `ν`
of `tensor:tensor-details` and `tensor:g7-offdiagonal-progress` (`tensor:what-matching-contraction-operators-forces`)).

For all catalogue constants `κ`, `β` there is `C₁` such that for every threshold constant
`C ≥ C₁`, every implementation `g2s` of the solving part of Step G2 meeting its specification,
every polynomial-time presentation step `g2p` and every polynomial-time algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`; Step T1 is
`W11DeepT.t1With alg2`), there are polynomial-time algorithms

* `core`, `fibC` of the remaining alternatives of Step G7, returning a correct outcome
  (`W12G7.CoreOK7`, as in `W12G7.g7_core`; its plans have at most `p^{6c}` cosets, `CountOut`,
  `tensor:affine-reduction`) on the calls on which Step G7 runs (`W12G7.G7Hyp`) when the comparison
  `W9Deep.tCall C f` of Step G6 is not ordinary and the direct test (ii) fails, and whose exits
  (a), (b) have children carrying the original spaces with the bookkeeping of the call, or fibres
  with `N = 0` (`W12Glue.OrigKids`), preserve the invariant `W13Glue.KerI` (`W13Glue.KerOut`;
  `tensor:G7`, `tensor:the-tensor-reductions`: the resulting comparisons are restrictions `(tensor:restricted-call)`
  of the call, which keep the original group representation and act on subquotients of its
  arguments with the restricted translations, `tensor:state`), and have argument dimensions at most
  those of the call (`W14Run.KidsDim`; `tensor:G7`: "resulting comparisons whose argument
  dimensions do not increase");
* `t0` of Step T0 with Steps T2 and T3 meeting `W13Glue.T0Spec` on the input of the tensor
  reductions (`W12Glue.TIn`), whose families of candidate cosets have at most `p^{6c}` members
  (`W14Run.T0Count`; Step T2 gives at most `p^{3 dim A₁}`, `tensor:ordinary-tuples`),

such that for every root parameter `R`, if the presentations of `g2p` are correct on the calls of
a run of the dispatcher `dispCore C g2p g2s core fibC t0 alg2` (Steps G1, G4, G5, G6, Step G7 from
`core`, the tensor reductions with Steps T0, T2, T3 from `t0`, Step T1 `W11DeepT.t1With alg2`, Step
T4 `W13Glue.t4A`) and `g2p` has the exit property of `tensor:degree-two-exit` on them
(`W11Deep.G2ExitOK`), then this dispatcher satisfies `RunCore`: the translations of the kernel of
the action on the arguments lie in `J(Z)`, and the charges of the lists along a segment satisfy
`W14Run.NuRun` (the types of the six occurrences only merge, and a list followed by another list
in its segment is a high-rank choice paid by the decrease of `ν`).

From these, `g7_run` proves the remaining run facts: the actions and translations through the
original spaces (`reach_inv_ker`), and part (ii) of `tensor:recursive-call-bounds` for the lists
of Steps G6, G7, T0–T4 (`W14Run.segLists6_of_nu`, the path argument of `tensor:g7-image-budget`, with
the counts `CountOut`, `T0Count`, the count of Step T1 and Step T4, `W14Run.tStep_count`).

Restated in wave 14: the fields `lists_init`, `lists_reset` of `RunCore` (the bounds
`W7Deep.SegLists6`) were replaced by `RunCore.nu`, and the local conditions `W14Run.KidsDim` (for
`core`) and `W14Run.T0Count` (for `t0`) were added; the constant `Cb` is no longer part of the
statement (`g7_run` takes `512`; `1024` since wave 15).

Why `RunCore.nu` is a fact about the runs: it compares two contraction comparisons along a path
(the paper measures `ν` on the unique large constituents of the six tagged occurrences at the next
contraction comparison, after the restrictions of Steps G1, G4, G5 and the single-coset exits in
between, `tensor:g7-image-budget`); the local outputs of `core` and `t0` fix their own lists, not the
types at the next contraction comparison. A one-mark `core` meeting `CoreOK7` (as `W12G7.g7_core`)
need not meet it.

Why it is true: the remaining alternatives of Step G7 as in the proof of `tensor:affine-reduction`
meet `CoreOK7` (see `W12G7.g7_core`), their resulting comparisons are restrictions of the call with
no larger argument dimensions, and only the marked contraction alternatives produce families of
cosets (`tensor:affine-reduction`); Steps T0, T2, T3 as in the paper (`tensor:tensor-reductions`) meet
`T0Spec` by `tensor:tensor-reduction` and list at most `p^{3 dim A₁}` cosets in Step T2; on the
calls of a run the translations of `R = O_p(H)` have composition factors in spaces
`Hom(X_{a,j}, X_{a,i})` of the original flag quotients, hence lie in `J(Z)`
(`tensor:insertion-support`(ii)), and the kernel `K ⊇ R` of the action on the three arguments is
handled since the components of `D` lie in `K/R` or centralize it and `(Z/J(Z))^D = 0`; the
charges are those of the proof of `tensor:g7-image-budget`: an ordinary high-rank contraction
(Step T1, or Step G7) uses one mark with rank `ρ ≥ c/64`, a projected off-diagonal contraction
two marks with `ρ ≥ c/64`, and `ν' ≤ ν - ρ` by `tensor:g7-offdiagonal-progress` (`tensor:g7-image-budget`);
types only merge under restriction and selection of the unique large constituents
(`tensor:g7-image-budget`); a tuple choice (Step T2 or the bad-tuple alternative of Step G7) is followed by
completion or a reset before another image choice (`tensor:g7-image-budget`, `tensor:ordinary-tuples`).

Proved (wave 15) from three statements: `W14G7P.g7_alt_paper` (the case analysis `alt` of
`tensor:affine-reduction` with the charges `W14G7P.G7Charge`; `core = W14G7P.coreOfAlt alt` with
the trivial fibres `W11DeepT.fibT`, as in `W14G7P.g7_core_paper`), `W14T23.t0_exists` (Step T0 with
Steps T2, T3 and the charges `W14T23.T0Charge`) and the sub-step `g7_run_facts` (`RunCore` for any
such algorithms). The local conditions are proved: `W14Run.KidsDim` from the shape of
`coreOfAlt alt` (`W15Glue.kidsDim_coreOfAlt`: the restricted comparisons keep the argument spaces)
and `W14Run.T0Count` from the charges of Step T0 (`W15Glue.t0Count_of_charge`). Restated in wave
15: the high-rank charge of `RunCore.nu` asks for `2c ≤ 256 (ν - ν')` instead of a rank `ρ ≥ c/64`
with `ν' ≤ ν - ρ` (`W14Run.NuRun`; weaker, and the form of `W14G7P.NuCharge`). -/
theorem g7_core_run : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∀ g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) →
    ∀ (C₀ : ℕ) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
      ComputableInPolyTime alg2 GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.encOut →
      (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ (core : CallSt → Option CallSt × TLoc) (fibC : FibIn → CallSt)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore),
      ComputableInPolyTime core encCallSt GroupIso.W12G7.encCore ∧
      ComputableInPolyTime fibC encFibIn encCallSt ∧
      ComputableInPolyTime t0 encCallSt (encOption GroupIso.W11DeepT.encTCore) ∧
      (∀ R f, GroupIso.W12G7.G7Hyp R C f →
        GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
        GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
        GroupIso.W12G7.CoreOK7 R fibC (GroupIso.W9Deep.tCall C f)
          (core (GroupIso.W9Deep.tCall C f)) ∧
        ((core (GroupIso.W9Deep.tCall C f)).1 = none →
          GroupIso.W12Glue.OrigKids R (fun g => (core g).2) fibC (GroupIso.W9Deep.tCall C f) ∧
          (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
            GroupIso.W13Glue.KerOut R fibC (GroupIso.W9Deep.tCall C f)
              (core (GroupIso.W9Deep.tCall C f)).2) ∧
          GroupIso.W14Run.KidsDim R (fun g => (core g).2) fibC (GroupIso.W9Deep.tCall C f))) ∧
      (∀ R g, GroupIso.W12Glue.TIn R C g →
        GroupIso.W13Glue.T0Spec R t0 g ∧ GroupIso.W14Run.T0Count t0 g) ∧
      ∀ R : TRoot,
        (∀ f J, TInv R f → Reach R (dispCore C g2p g2s core fibC t0 alg2).loc
            (dispCore C g2p g2s core fibC t0 alg2).fib f →
          Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J →
          G2Pres κ β C f J) →
        GroupIso.W11Deep.G2ExitOK R C (dispCore C g2p g2s core fibC t0 alg2) →
        RunCore R C (dispCore C g2p g2s core fibC t0 alg2) := by
  intro κ β
  obtain ⟨C₁a, halt⟩ := GroupIso.W14G7P.g7_alt_paper
  obtain ⟨C₁r, hrun⟩ := g7_run_facts κ β
  refine ⟨max (max C₁a C₁r) GroupIso.W9Deep.lcC1,
    fun C hC g2s hg2s g2p hp C₀ alg2 hpt halg => ?_⟩
  have hCa : C₁a ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hCr : C₁r ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC1 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_right _ _) hC
  obtain ⟨alt, haltP, hspec⟩ := halt C hCa
  obtain ⟨t0, ht0P, hT0, hT0c⟩ := GroupIso.W14T23.t0_exists C hC1 C₀ alg2 hpt halg
  refine ⟨GroupIso.W14G7P.coreOfAlt alt, GroupIso.W11DeepT.fibT, t0,
    GroupIso.W14G7P.coreOfAlt_polyTime haltP, GroupIso.W11DeepT.fibT_polyTime, ht0P,
    fun R f hf hz hx => ?_, fun R g hg => ⟨hT0 R g hg, ?_⟩,
    hrun C hCr g2s hg2s g2p hp C₀ alg2 hpt halg alt haltP hspec t0 ht0P
      (fun R g hg => ⟨hT0 R g hg, hT0c R g hg⟩)⟩
  · have hg : TInv R (GroupIso.W9Deep.tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
    have hi : Initialized (GroupIso.W9Deep.tCall C f) := hf.init
    obtain ⟨ho, hch⟩ := hspec R f hf hz hx
    have hp0 : 0 < pOf (GroupIso.W9Deep.tCall C f) := hg.ok.1.1.pos
    refine ⟨GroupIso.W14G7P.coreOK7_of_alt hg hi ho
      fun hn => GroupIso.W14G7P.countOut_of_charge hp0 (hch hn), fun hn => ?_⟩
    exact ⟨GroupIso.W14G7P.origKids_of_alt hg ho hn, GroupIso.W14G7P.kerOut_of_alt hg ho hn,
      GroupIso.W15Glue.kidsDim_coreOfAlt alt _⟩
  · exact GroupIso.W15Glue.t0Count_of_charge hg.tinv.ok.1.1.one_lt.le (hT0c R g hg)

/-- **Step G7, Steps T0, T2–T4, and what the paper proves about the calls of a run reaching Step
G6** (`tensor:algorithm` (G7), `tensor:tensor-reductions` (T0–T4); the proof of `tensor:group-reduction` for Step
G7 (`tensor:G7-proof`, `tensor:affine-reduction`) and `tensor:tensor-reduction` (proof of `tensor:tensor-details`); the restriction of `c` to the kernel in the proof of `tensor:affine-normalization`
(`tensor:restriction-c-r`, with `struct:flag-translations`, and `tensor:insertion-support`(ii)); `tensor:state` for the action through the original spaces; `tensor:g7-image-budget`
(`tensor:paying-repeated-choices-marked-images`) for the contraction lists, with the measure `ν` of `tensor:tensor-details`, and
`tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

For all catalogue constants `κ`, `β` there is `C₁` such that for every threshold constant
`C ≥ C₁`, every implementation `g2s` of the solving part of Step G2 meeting its specification,
every polynomial-time presentation step `g2p` and every polynomial-time algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`, threshold `C₀`; Step T1 is
`W11DeepT.t1With alg2`), there are polynomial-time algorithms

* `ord7`, `ex7`, `fibx7` of Step G7 meeting its specification on its input (`G7Loc`, `G7In`),
* `t0` (Step T0 with Steps T2 and T3) and `t4` (Step T4 after Step T1) meeting their specification
  on the input of the tensor reductions (`W12Glue.TSpec`, `W12Glue.TIn`),

and a constant `Cb` such that for every root parameter `R`, if the presentations of `g2p` are
correct on the calls of a run of the dispatcher `A` of Steps G1, G4, G5, G6 and of Step G7 with
the tensor reductions (`g7Full`, `W12Glue.fib7Of`), and `g2p` has the exit property of
`tensor:degree-two-exit` on them (`W11Deep.G2ExitOK`), then `A` satisfies `RunOK`.

Proved (wave 13) from the sub-step `g7_core_run`, with `C₁` at least `W9Deep.lcC1` and `17`:

* Step G7 is `W12G7.ordOf core` with exits `(core ·).2` and fibre builder `fibC`: the ordinary test
  and the direct test (ii) of `tensor:affine-direct-exits` are the proved ones of `TTI2/Deep/G7/`,
  and `G7Loc` follows from the specification of `core` (`g7Loc_of_core`);
* Step T4 is the proved `W13Glue.t4A` (`W12T.t4With` with the canonical subspace from the cited
  algorithm of [IQS18], `GroupIso.Cited.iqs18_maxDeficiency`, and `transport:frames`), and
  `W12Glue.TSpec` follows from the specification `W13Glue.T0Spec` of Steps T0, T2, T3
  (`W13Glue.tSpec_t4A`);
* the field `kern` of `RunOK` is that of `RunCore`;
* the fields `lists_init`, `lists_reset` (part (ii) of `tensor:recursive-call-bounds` for the lists
  of Steps G6, G7, T0–T4, with `Cb = 1024`) are proved (wave 14) by the path argument of
  `tensor:g7-image-budget` (`W14Run.segLists6_of_nu`, `tensor:g7-image-budget`) from the charges
  `RunCore.nu`, the counts of the lists (`CoreOK7.count` for Step G7, `W14Run.tStep_count` for the
  tensor reductions: `W14Run.T0Count`, at most `p^{dim A₁}` images in Step T1 with `dim A₁` least,
  one coset in Step T4) and the argument dimensions of the children (`W14Run.KidsDim` for Step G7,
  `W14Run.tStep_kidsDim`);
* the fields `fac` and `trans` (the actions on the arguments and the translations are determined
  by the action on the original spaces, `tensor:state`) are proved along the run from the
  invariant `W13Glue.KerI` (`reach_inv_ker`): it holds at the initial calls and is preserved by the
  children of Steps G1, G4, G5, G6 and of the tensor reductions (proved, `TTI2/Deep/W13Glue/`) and
  of the exits of Step G7 (asserted locally by `g7_core_run`). -/
theorem g7_run : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∀ g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) →
    ∀ (C₀ : ℕ) (alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut),
      ComputableInPolyTime alg2 GroupIso.Deg2.EvalQTMTInst.enc QTMTInst.encOut →
      (∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ (ord7 : CallSt → Option CallSt) (ex7 : CallSt → TLoc) (fibx7 : FibIn → CallSt)
      (t0 : CallSt → Option GroupIso.W11DeepT.TCore) (t4 : CallSt → GroupIso.W11DeepT.TCore)
      (Cb : ℕ),
      ComputableInPolyTime ord7 encCallSt (encOption encCallSt) ∧
      ComputableInPolyTime ex7 encCallSt encTLoc ∧
      ComputableInPolyTime fibx7 encFibIn encCallSt ∧
      ComputableInPolyTime t0 encCallSt (encOption GroupIso.W11DeepT.encTCore) ∧
      ComputableInPolyTime t4 encCallSt GroupIso.W11DeepT.encTCore ∧
      (∀ R f, G7In R C f → G7Loc R C ord7 ex7 fibx7 f) ∧
      (∀ R g, GroupIso.W12Glue.TIn R C g → GroupIso.W12Glue.TSpec R t0 t4 g) ∧
      ∀ R : TRoot,
        (∀ f J, TInv R f → Reach R (dispG7 C g2p g2s (g7Full ord7 ex7 t0 alg2 t4)
            (GroupIso.W12Glue.fib7Of ord7 fibx7)).loc
            (dispG7 C g2p g2s (g7Full ord7 ex7 t0 alg2 t4)
              (GroupIso.W12Glue.fib7Of ord7 fibx7)).fib f →
          Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J →
          G2Pres κ β C f J) →
        GroupIso.W11Deep.G2ExitOK R C (dispG7 C g2p g2s (g7Full ord7 ex7 t0 alg2 t4)
          (GroupIso.W12Glue.fib7Of ord7 fibx7)) →
        RunOK R C (dispG7 C g2p g2s (g7Full ord7 ex7 t0 alg2 t4)
          (GroupIso.W12Glue.fib7Of ord7 fibx7)) Cb := by
  intro κ β
  obtain ⟨C₁, h⟩ := g7_core_run κ β
  refine ⟨max C₁ (max GroupIso.W9Deep.lcC1 17), fun C hC g2s hg2s g2p hp C₀ alg2 hpt halg => ?_⟩
  have hC1 : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC17 : 17 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  obtain ⟨core, fibC, t0, hcore, hfibC, ht0, hspecK, hT0, hrun⟩ :=
    h C hC1 g2s hg2s g2p hp C₀ alg2 hpt halg
  have hspec : ∀ R f, GroupIso.W12G7.G7Hyp R C f →
      GroupIso.W9Deep.zeroC (GroupIso.W9Deep.tCall C f).1 = false →
      GroupIso.W12G7.exitC (GroupIso.W9Deep.tCall C f) = none →
      GroupIso.W12G7.CoreOK7 R fibC (GroupIso.W9Deep.tCall C f)
        (core (GroupIso.W9Deep.tCall C f)) ∧
      ((core (GroupIso.W9Deep.tCall C f)).1 = none →
        GroupIso.W12Glue.OrigKids R (fun g => (core g).2) fibC (GroupIso.W9Deep.tCall C f) ∧
        (GroupIso.W13Glue.KerI (GroupIso.W9Deep.tCall C f) →
          GroupIso.W13Glue.KerOut R fibC (GroupIso.W9Deep.tCall C f)
            (core (GroupIso.W9Deep.tCall C f)).2)) := fun R f hH hz hx =>
    ⟨(hspecK R f hH hz hx).1, fun hn => ⟨((hspecK R f hH hz hx).2 hn).1,
      ((hspecK R f hH hz hx).2 hn).2.1⟩⟩
  have hT : ∀ R g, GroupIso.W12Glue.TIn R C g → GroupIso.W12Glue.TSpec R t0 GroupIso.W13Glue.t4A g :=
    fun R g hg => GroupIso.W13Glue.tSpec_t4A hg (hT0 R g hg).1
  refine ⟨GroupIso.W12G7.ordOf core, fun g => (core g).2, fibC, t0, GroupIso.W13Glue.t4A, 1024,
    GroupIso.W12G7.ordOf_polyTime hcore, (ComputableInPolyTime.snd _ _).comp hcore, hfibC, ht0,
    GroupIso.W13Glue.t4A_polyTime, fun R f hf => g7Loc_of_core hspec hf, hT,
    fun R hcorr hexit => ?_⟩
  have HC := hrun R hcorr hexit
  set A := dispCore C g2p g2s core fibC t0 alg2 with hA
  set g7 := g7Full (GroupIso.W12G7.ordOf core) (fun g => (core g).2) t0 alg2 GroupIso.W13Glue.t4A
    with hg7
  set fib7 := GroupIso.W12Glue.fib7Of (GroupIso.W12G7.ordOf core) fibC with hfib7
  -- the invariant `KerI` along the run
  have hinv : ∀ f, Reach R A.loc A.fib f →
      TInv R f ∧ GroupIso.W12Glue.OrigInv f ∧ GroupIso.W13Glue.KerI f := by
    intro f hr
    refine reach_inv_ker hC6 hC17 hg2s hcorr hexit HC.kern ?_ hr
    intro f hf _ hk hs h5 hnp hex hin
    have hIn : G7In R C f := ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
      GroupIso.W13Glue.kerI_argFactorAll hf hk, hin, h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩
    obtain ⟨h1, -, -, h4, h5'⟩ := g7Full_spec halg (hT R) hIn (g7Loc_of_core hspec hIn)
    refine ⟨h1, h4, h5' hk fun he hkg => ?_⟩
    obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none he
    exact ((hspec R f (g7Hyp_of_in hIn) hz hx).2 hn).2 hkg
  -- the input of Step G7 on the calls of the run reaching Step G6
  have hIn : ∀ f, Reach R A.loc A.fib f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      G7In R C f := by
    intro f hr hs h5
    obtain ⟨hf, horig, hk⟩ := hinv f hr
    have hex : GroupIso.W11Deep.G2Exit C f :=
      hexit f hf hr hs.1 hs.2.1 (GroupIso.W12Glue.origListed_of_origInv horig hs.1 hs.2.1)
        hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1
    have hnp := GroupIso.W7Deep.not_paper_of_none hC17 hf hs h5
    have hsolv := GroupIso.W11Deep.g6_solvable hf hC6 hs.1 hs.2.2.1 hs.2.2.2.2.2 hex hnp
      (HC.kern f hf hr hs h5 hnp hex)
    exact ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
      GroupIso.W13Glue.kerI_argFactorAll hf hk, GroupIso.W10Deep.g7Input_of hf hC6 hs.2.2.1 hsolv,
      h5, GroupIso.W13Glue.kerI_transFactor hf hk⟩
  have hfull := fun f hr hs h5 =>
    g7Full_spec halg (hT R) (hIn f hr hs h5) (g7Loc_of_core hspec (hIn f hr hs h5))
  -- Step G5 and the steps after it in the dispatcher
  have h5some : ∀ f, G5Stage A f → ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)) :=
    fun f _ o h5 => ⟨by simp [A, dispCore, dispG7, g5With, h5], fun j a gs => by
      simp [A, dispCore, dispG7, fib5With, h5]⟩
  have h5none : ∀ f, G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      A.g5 f = g7 (GroupIso.W9Deep.tCall C f) ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib7 (GroupIso.W9Deep.tCall C f, j, (a, gs)) :=
    fun f _ h5 => ⟨by simp [A, dispCore, dispG7, g5With, g6Of, h5, g7], fun j a gs => by
      simp [A, dispCore, dispG7, fib5With, fib6Of, h5, fib7]⟩
  have hkeep6 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      GroupIso.W6Deep.g5A C f = none →
      G5Keep R (fun f => g7 (GroupIso.W9Deep.tCall C f))
        (fun x => fib7 (GroupIso.W9Deep.tCall C x.1, x.2)) f := fun f hf hr hs h5 =>
    GroupIso.W9Deep.g5Keep_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl rfl rfl
      (GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C) rfl (fun j a gs => rfl) (hfull f hr hs h5).2.1
  have hg5 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      LocCorrect R (TInv R) A.fib5 f (A.g5 f) := by
    intro f hf hr hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      rw [(h5none f hs h5).1]
      exact GroupIso.W9Deep.locCorrect_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl
        (GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C)
        (fun j a gs => ((h5none f hs h5).2 j a gs).symm) (hfull f hr hs h5).1
    | some o =>
      rw [(h5some f hs o h5).1]
      exact locCorrect_congr (fun j a gs => ((h5some f hs o h5).2 j a gs).symm)
        ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).1
  have hloc : ∀ f, TInv R f → Reach R A.loc A.fib f →
      LocCorrect R (TInv R) A.fib f (A.loc f) := fun f hf hr =>
    loc_correct A (Reach R A.loc A.fib) W4Deep.g1_spec W5Deep.g4_spec hg2s hcorr
      (fun f hf hrf hi hz hirr hg2 hs hp => hg5 f hf hrf ⟨hi, hz, hirr, hg2, hs, hp⟩) hf hr
  -- the local charges: the lists have at most `p^{6c}` cosets
  have hcount : GroupIso.W14Run.CountRun R A C := by
    intro g hg hr hs h5 pl hpl h2
    obtain ⟨hlg, -⟩ := GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hg hs
    rw [hlg, (h5none g hs h5).1] at hpl
    have hIn' := hIn g hr hs h5
    have hfr := GroupIso.W12Glue.sameFrame_tCall C g
    have hmd : ∀ {g' : CallSt}, GroupIso.W12Glue.SameFrame g g' →
        GroupIso.W12G7.minDim g' = GroupIso.W12G7.minDim g := fun hf' => by
      unfold GroupIso.W12G7.minDim; rw [hf'.d, hf'.d, hf'.d]
    rcases e : GroupIso.W12G7.ordOf core (GroupIso.W9Deep.tCall C g) with _ | g'
    · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none e
      have hg7e : g7 (GroupIso.W9Deep.tCall C g) = (core (GroupIso.W9Deep.tCall C g)).2 := by
        simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
      rw [hg7e] at hpl
      have := ((hspec R g (g7Hyp_of_in hIn') hz hx).1.count hn) pl hpl
      rwa [hmd hfr, hfr.pOf] at this
    · have hg7e : g7 (GroupIso.W9Deep.tCall C g) = GroupIso.W11DeepT.tStep
          (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A) g' := by
        simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
      rw [hg7e] at hpl
      obtain ⟨hfr', hg', hord, -⟩ := (g7Loc_of_core hspec hIn').ord g' e
      have hfr'' : GroupIso.W12Glue.SameFrame g g' := hfr.trans hfr'
      have hTIn : GroupIso.W12Glue.TIn R C g' :=
        ⟨hg', hfr''.init hIn'.init, hord,
          fun k hk => by rw [hfr''.d]; exact GroupIso.W10DeepG2.d_pos hg hIn'.nz hk,
          fun k hk => hfr''.irr (hIn'.irr k hk), fun k hk => hfr''.prim (hIn'.prim k hk),
          fun k hk => hfr''.largeCl (hIn'.exit k hk), fun k hk => hfr''.notPaper (hIn'.np k hk),
          hfr''.argFactorAll hIn'.fac⟩
      have := GroupIso.W14Run.tStep_count
        (GroupIso.W14Run.t4With_count GroupIso.W13Glue.canA GroupIso.W13Glue.frA) hg'
        (hT0 R g' hTIn).1 (hT0 R g' hTIn).2 hpl
      rwa [hmd hfr'', hfr''.pOf] at this
  -- the local charges: the children have no larger dimensions
  have hdimr : GroupIso.W14Run.DimRun R A C := by
    intro g hg hr hs h5 pl hpl j hj c hc i hi
    obtain ⟨hlg, hfg⟩ := GroupIso.W7Deep.loc_of_stage W4Deep.g1_spec W5Deep.g4_spec hg hs
    rw [hlg, (h5none g hs h5).1] at hpl
    have hIn' := hIn g hr hs h5
    have hfr := GroupIso.W12Glue.sameFrame_tCall C g
    have hgrp : grp (GroupIso.W9Deep.tCall C g) R.m = grp g R.m := rfl
    have htr := GroupIso.W9Deep.tr_tCall hg.ok hg.P_nil C
    have hK : GroupIso.W14Run.KidsDim R g7 fib7 (GroupIso.W9Deep.tCall C g) := by
      rcases e : GroupIso.W12G7.ordOf core (GroupIso.W9Deep.tCall C g) with _ | g'
      · obtain ⟨hz, hx, hn⟩ := GroupIso.W12G7.ordOf_none e
        have hK0 := ((hspecK R g (g7Hyp_of_in hIn') hz hx).2 hn).2.2
        have hg7e : g7 (GroupIso.W9Deep.tCall C g) = (core (GroupIso.W9Deep.tCall C g)).2 := by
          simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
        intro pl' hpl'
        rw [hg7e] at hpl'
        obtain ⟨k1, k2⟩ := hK0 pl' hpl'
        refine ⟨k1, fun j hj a gs hp => ?_⟩
        have hfe : fib7 (GroupIso.W9Deep.tCall C g, j, (a, gs)) =
            fibC (GroupIso.W9Deep.tCall C g, j, (a, gs)) := by
          simp [hfib7, GroupIso.W12Glue.fib7Of, e]
        rw [hfe]; exact k2 j hj a gs hp
      · have hg7e : g7 (GroupIso.W9Deep.tCall C g) = GroupIso.W11DeepT.tStep
            (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A)
            g' := by
          simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
        obtain ⟨hfr', -, -, -⟩ := (g7Loc_of_core hspec hIn').ord g' e
        have hK1 := GroupIso.W14Run.tStep_kidsDim (R := R)
          (GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) GroupIso.W13Glue.t4A) g'
        intro pl' hpl'
        rw [hg7e] at hpl'
        obtain ⟨k1, -⟩ := hK1 pl' hpl'
        refine ⟨fun j hj i hi => ?_, fun j hj a gs _ i hi => ?_⟩
        · rcases GroupIso.W12G7.plQ_two g' (GroupIso.W9Deep.tCall C g) pl' j with e1 | ⟨e1, -⟩
          · rw [e1, ← hfr'.d i]; exact k1 j hj i hi
          · rw [e1]
        · have hfe : fib7 (GroupIso.W9Deep.tCall C g, j, (a, gs)) =
              GroupIso.W11DeepT.fibT (g', j, (a, gs)) := by
            simp [hfib7, GroupIso.W12Glue.fib7Of, e]
          have h0 : (GroupIso.W11DeepT.fibT (g', j, (a, gs))).1.d i = 0 := by
            simp only [GroupIso.W11DeepT.fibT, trivInst, QTMTInst.d]
            interval_cases i <;> rfl
          rw [hfe, h0]; exact Nat.zero_le _
    obtain ⟨k1, k2⟩ := hK pl hpl
    rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
    · rcases GroupIso.W12G7.plQ_two (GroupIso.W9Deep.tCall C g) g pl j with e1 | ⟨e1, -⟩
      · rw [e1, ← hfr.d i]; exact k1 j hj i hi
      · rw [e1]
    · rw [hfg _ rfl, (h5none g hs h5).2]
      have hp' : PostT R (plQ (GroupIso.W9Deep.tCall C g) pl j) (some (a, gs)) := by
        rcases GroupIso.W12G7.plQ_two (GroupIso.W9Deep.tCall C g) g pl j with e1 | ⟨e1, e2⟩
        · rw [← e1]; exact hpost
        · rw [e2]; rw [e1] at hpost
          exact (GroupIso.W9Deep.postT_transfer hgrp htr _).2 hpost
      rw [← hfr.d i]; exact k2 j hj a gs hp' i hi
  refine ⟨HC.kern,
    fun f hf hr _ _ _ _ => GroupIso.W13Glue.kerI_argFactorAll hf (hinv f hr).2.2,
    fun f hf hr _ _ _ _ => GroupIso.W13Glue.kerI_transFactor hf (hinv f hr).2.2,
    fun f hf hr hi => ?_, fun f hf hr hi hres => ?_⟩
  · have hib : initB f = false := by
      by_contra h; exact hi (initB_iff.1 (by simpa using h))
    have hpl : (A.loc f).1 = some ([idL f.1.m], [initChild f]) := by
      simp [Algs.loc, hib, initLoc, oneLoc, initChild]
    exact GroupIso.W14Run.segLists6_of_nu hC17 W4Deep.g1_spec W5Deep.g4_spec h5some h5none hkeep6
      hloc hcount hdimr HC.nu (Reach.quot hr hpl (j := 0) (by simp)) rfl
  · have hpl : (A.loc f).1 = some ([idL f.1.m], [resetChild f]) := by
      rw [show A.loc f = resetLoc f from hres]; rfl
    exact GroupIso.W14Run.segLists6_of_nu hC17 W4Deep.g1_spec W5Deep.g4_spec h5some h5none hkeep6
      hloc hcount hdimr HC.nu (Reach.quot hr hpl (j := 0) (by simp)) rfl

/-- **Steps G7 and T0–T4 of `tensor:algorithm` on the input of Step G7, the restriction of the
translations to the kernel, and the cost bound of the candidate lists** (`tensor:algorithm` (G7),
`tensor:tensor-reductions` (T0–T4); the restriction of `c` to the kernel in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`, with `struct:flag-translations`, and
`tensor:insertion-support`(ii)); `tensor:affine-reduction`,
`tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for the contraction lists, with the measure
`ν` of `tensor:tensor-details`, and `tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

For all catalogue constants `κ`, `β` there is `C₁` such that for every threshold constant
`C ≥ C₁`, every implementation `g2s` of the solving part of Step G2 meeting its specification
and every polynomial-time presentation step `g2p`, there are polynomial-time algorithms `g7`,
`fib7` (Steps G7 and T0–T4) and a constant `Cb` such that for every root parameter `R`, if the
presentations of `g2p` are correct on the calls of a run of the dispatcher
`A = dispG7 C g2p g2s g7 fib7` and `g2p` has the exit property of `tensor:degree-two-exit` on
them (`W11Deep.G2ExitOK`), then `A` satisfies `G7OK`: on the calls of a run on which the paper
continues at Step G6, the translations of the kernel of the action on the arguments lie in
`J(Z)`, and, under the input condition of Step G7, the outputs of `g7` at the translated
comparisons are correct, their children keep the reference dimensions and the prime, make
progress (`G5Shape`) and carry the original spaces (`W12Glue.OrigKids`); and the candidate lists
of Steps G6, G7 and T0–T4 meet the bounds of `W7Deep.SegLists6`.

Proved (wave 12) from `g7_run` (reduced in wave 13 to the sub-step `g7_core_run`; Step G7 and
Steps T0, T2–T4 with their local specifications `G7Loc`, `W12Glue.TSpec`, and the facts `RunOK`
about the calls of a run), with
`g7 = g7Full ord7 ex7 t0 alg2 t4`: Step T1 is the proved `W11DeepT.t1With alg2` for an algorithm
`alg2` of `transport:degree-two-evaluation` (`Deg2.transport_degree_two_evaluation`), whose
hypotheses `NoFixed` and `ArgFactor` come from the irreducibility of `A₁` with `dim A₁ ≥ 2`
(`W12Glue.two_le_of_largeCl`) and from `RunOK.fac` (`W12Glue.coreOf_ok`); the local step of the
tensor reductions is the proved `W11DeepT.tStep` (`W11DeepT.tStep_spec`, `W12Glue.g7Of_ord`); the
exits (a), (b) of Step G7 are `G7Loc`. -/
theorem g7_steps : ∀ κ β : ℕ, ∃ C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∀ g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) →
    ∃ (g7 : CallSt → TLoc) (fib7 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g7 encCallSt encTLoc ∧
      ComputableInPolyTime fib7 encFibIn encCallSt ∧
      ∀ R : TRoot,
        (∀ f J, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc (dispG7 C g2p g2s g7 fib7).fib f →
          Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → g2p f = some J →
          G2Pres κ β C f J) →
        GroupIso.W11Deep.G2ExitOK R C (dispG7 C g2p g2s g7 fib7) →
        G7OK R C (dispG7 C g2p g2s g7 fib7) g7 fib7 Cb := by
  intro κ β
  obtain ⟨C₀, hC₀⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, hpt, halg⟩ := hC₀ C₀ le_rfl
  obtain ⟨C₁, hrun⟩ := g7_run κ β
  refine ⟨C₁, fun C hC g2s hg2s g2p hp => ?_⟩
  obtain ⟨ord7, ex7, fibx7, t0, t4, Cb, ho, he, hfx, h0, h4, hG7, hT, hR⟩ :=
    hrun C hC g2s hg2s g2p hp C₀ alg2 hpt halg
  set core := GroupIso.W12Glue.coreOf t0 (GroupIso.W11DeepT.t1With alg2) t4 with hcore
  refine ⟨g7Full ord7 ex7 t0 alg2 t4, GroupIso.W12Glue.fib7Of ord7 fibx7, Cb,
    GroupIso.W12Glue.g7Of_polyTime ho he (GroupIso.W12Glue.coreOf_polyTime h0
      (GroupIso.W11DeepT.t1With_polyTime hpt) h4),
    GroupIso.W12Glue.fib7Of_polyTime ho hfx, fun R hcorr hexit => ?_⟩
  have HR := hR R hcorr hexit
  set A := dispG7 C g2p g2s (g7Full ord7 ex7 t0 alg2 t4) (GroupIso.W12Glue.fib7Of ord7 fibx7)
    with hA
  set g7 := g7Full ord7 ex7 t0 alg2 t4 with hg7
  set fib7 := GroupIso.W12Glue.fib7Of ord7 fibx7 with hfib7
  have key : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      GroupIso.W6Deep.g5A C f = none → (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) →
      GroupIso.W11Deep.G2Exit C f → GroupIso.W10Deep.G7Input C f →
      LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f) (g7 (GroupIso.W9Deep.tCall C f)) ∧
      G5Keep R g7 fib7 (GroupIso.W9Deep.tCall C f) ∧
      G5Shape R g7 fib7 (GroupIso.W9Deep.tCall C f) ∧
      GroupIso.W12Glue.OrigKids R g7 fib7 (GroupIso.W9Deep.tCall C f) := by
    intro f hf hr hs h5 hnp hex hin
    have hIn : G7In R C f :=
      ⟨hf, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2, hs.2.2.2.2.1, hex, hnp,
        HR.fac f hf hr hs h5 hnp hex, hin, h5, HR.trans f hf hr hs h5 hnp hex⟩
    have hL := hG7 R f hIn
    set g := GroupIso.W9Deep.tCall C f with hg
    rcases e : ord7 g with _ | g'
    · have hgo : ex7 g = g7 g := by
        simp [hg7, g7Full, GroupIso.W12Glue.g7Of, e]
      have hfb : ∀ j a gs, fibx7 (g, j, (a, gs)) = fib7 (g, j, (a, gs)) := fun j a gs => by
        simp [hfib7, GroupIso.W12Glue.fib7Of, e]
      refine ⟨?_, g5Keep_congr hgo hfb (hL.keep e), g5Shape_congr hgo hfb (hL.shape e),
        origKids_congr hgo hfb (hL.orig e)⟩
      rw [← hgo]
      exact locCorrect_congr hfb (hL.correct e)
    · obtain ⟨hfr, hg', hord, htr⟩ := hL.ord g' e
      have hfr' : GroupIso.W12Glue.SameFrame f g' :=
        (GroupIso.W12Glue.sameFrame_tCall C f).trans hfr
      have hTIn : GroupIso.W12Glue.TIn R C g' :=
        ⟨hg', hfr'.init hs.1, hord,
          fun k hk => by rw [hfr'.d]; exact GroupIso.W10DeepG2.d_pos hf hs.2.1 hk,
          fun k hk => hfr'.irr (hs.2.2.1 k hk), fun k hk => hfr'.prim (hs.2.2.2.2.2 k hk),
          fun k hk => hfr'.largeCl (hex k hk), fun k hk => hfr'.notPaper (hnp k hk),
          hfr'.argFactorAll (HR.fac f hf hr hs h5 hnp hex)⟩
      exact GroupIso.W12Glue.g7Of_ord e hfr hg' (hfr'.init hs.1) hord htr
        (GroupIso.W12Glue.coreOf_ok halg hTIn (hT R g' hTIn))
  exact ⟨HR.kern, fun f hf hr hs h5 hnp hex hin => (key f hf hr hs h5 hnp hex hin).1,
    fun f hf hr hs h5 hnp hex hin => (key f hf hr hs h5 hnp hex hin).2.1,
    fun f hf hr hs h5 hnp hex hin => (key f hf hr hs h5 hnp hex hin).2.2.1,
    fun f hf hr hs h5 hnp hex hin => (key f hf hr hs h5 hnp hex hin).2.2.2,
    HR.lists_init, HR.lists_reset⟩

/-! ### The calls of a run list their original spaces -/

/-- **The calls of a run satisfy the invariant and list their original spaces** (`tensor:state`, `tensor:the-initial-comparison`, `tensor:algorithm`), for the dispatcher of Steps G1, G4, G5, G6 and of `g7`, under
the hypotheses of `deep_steps_g8`: the presentations of `g2p` are correct, `g2p` has the exit
property (`W11Deep.G2ExitOK`), and `g7` satisfies `G7OK`, with `C ≥ max(W9Deep.lcC1, 17)`.

By induction along the run, proving the invariant `TInv` and `W12Glue.OrigInv` together: at a call
with both, the exit property applies (`W12Glue.origListed_of_origInv`), so on the calls reaching
Step G6 the arguments have large classical components, the system of Step G6 is solvable
(`W11Deep.g6_solvable` with `G7OK.kern`) and the input condition of Step G7 holds
(`W10Deep.g7Input_of`); hence the local output is correct (`loc_correct`, with `G7OK.correct`
transferred from the translated comparison), which gives `TInv` for the children, and the children
carry the original spaces (`W12Glue.child_origInv`: Steps G1, G4 and G5 by their shapes, Steps G7
and T0–T4 by `G7OK.orig`). -/
theorem reach_tinv_origInv {R : TRoot} {κ β C Cb : ℕ}
    {g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst}
    {g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut} {g7 : CallSt → TLoc}
    {fib7 : FibIn → CallSt} (hC6 : GroupIso.W9Deep.lcC1 ≤ C) (hC17 : 17 ≤ C)
    (hg2s : G2SolveSpec κ β C g2s)
    (hcorr : ∀ f J, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → Initialized f → ¬ ZeroN f →
      (∀ k < 3, IrredArg f k) → g2p f = some J → G2Pres κ β C f J)
    (hexit : GroupIso.W11Deep.G2ExitOK R C (dispG7 C g2p g2s g7 fib7))
    (H : G7OK R C (dispG7 C g2p g2s g7 fib7) g7 fib7 Cb) {f : CallSt}
    (hr : Reach R (dispG7 C g2p g2s g7 fib7).loc (dispG7 C g2p g2s g7 fib7).fib f) :
    TInv R f ∧ GroupIso.W12Glue.OrigInv f := by
  set A := dispG7 C g2p g2s g7 fib7 with hA
  have hnp : ∀ f, TInv R f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k := fun f hf hs h5 =>
    GroupIso.W7Deep.not_paper_of_none hC17 hf hs h5
  have h5some : ∀ f, ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)) :=
    fun f o h5 => ⟨by simp [A, dispG7, g5With, h5], fun j a gs => by
      simp [A, dispG7, fib5With, h5]⟩
  have h5none : ∀ f, GroupIso.W6Deep.g5A C f = none →
      A.g5 f = g7 (GroupIso.W9Deep.tCall C f) ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib7 (GroupIso.W9Deep.tCall C f, j, (a, gs)) :=
    fun f h5 => ⟨by simp [A, dispG7, g5With, g6Of, h5], fun j a gs => by
      simp [A, dispG7, fib5With, fib6Of, h5]⟩
  -- the facts of Step G6 on a call with both invariants
  have hstage : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      GroupIso.W11Deep.G2Exit C f ∧ GroupIso.W10Deep.G7Input C f := by
    intro f hf hr hinv hs h5
    have hex : GroupIso.W11Deep.G2Exit C f :=
      hexit f hf hr hs.1 hs.2.1 (GroupIso.W12Glue.origListed_of_origInv hinv hs.1 hs.2.1)
        hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1
    have hsolv := GroupIso.W11Deep.g6_solvable hf hC6 hs.1 hs.2.2.1 hs.2.2.2.2.2 hex
      (hnp f hf hs h5) (H.kern f hf hr hs h5 (hnp f hf hs h5) hex)
    exact ⟨hex, GroupIso.W10Deep.g7Input_of hf hC6 hs.2.2.1 hsolv⟩
  have hcorr7 : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      LocCorrect R (TInv R) fib7 (GroupIso.W9Deep.tCall C f)
        (g7 (GroupIso.W9Deep.tCall C f)) := fun f hf hr hinv hs h5 =>
    H.correct f hf hr hs h5 (hnp f hf hs h5) (hstage f hf hr hinv hs h5).1
      (hstage f hf hr hinv hs h5).2
  have hg5 : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      G5Stage A f → LocCorrect R (TInv R) A.fib5 f (A.g5 f) := by
    intro f hf hr hinv hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      rw [(h5none f h5).1]
      exact GroupIso.W9Deep.locCorrect_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl
        (GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C) (fun j a gs => ((h5none f h5).2 j a gs).symm)
        (hcorr7 f hf hr hinv hs h5)
    | some o =>
      rw [(h5some f o h5).1]
      exact locCorrect_congr (fun j a gs => ((h5some f o h5).2 j a gs).symm)
        ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).1
  have hloc : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      LocCorrect R (TInv R) A.fib f (A.loc f) := fun f hf hr hinv =>
    loc_correct A (fun g => Reach R A.loc A.fib g ∧ GroupIso.W12Glue.OrigInv g)
      W4Deep.g1_spec W5Deep.g4_spec hg2s (fun f J hf hP => hcorr f J hf hP.1)
      (fun f hf hP hi hz hirr hg2 hs hp => hg5 f hf hP.1 hP.2 ⟨hi, hz, hirr, hg2, hs, hp⟩)
      hf ⟨hr, hinv⟩
  -- the children of Steps G5–G7 and T0–T4 carry the original spaces
  have hkids : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      G5Stage A f → GroupIso.W12Glue.OrigKids R A.g5 A.fib5 f := by
    intro f hf hr hinv hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      obtain ⟨hgo, hfb⟩ := h5none f h5
      have hok := H.orig f hf hr hs h5 (hnp f hf hs h5) (hstage f hf hr hinv hs h5).1
        (hstage f hf hr hinv hs h5).2
      have hc := hcorr7 f hf hr hinv hs h5
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨h1, h2⟩ := hok pl hpl
      have hq : ∀ j < pl.1.length, plQ (GroupIso.W9Deep.tCall C f) pl j = plQ f pl j :=
        fun j hj => GroupIso.W9Deep.plQ_transfer (by rw [(hc.2 pl hpl).len]; exact hj)
      refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
      · rw [← hq j hj]
        exact ⟨GroupIso.W9Deep.carriesOrig_tCall (h1 j hj).1, (h1 j hj).2⟩
      · rw [hfb]
        rcases h2 j hj a gs (by rw [hq j hj]; exact hpost) with h0 | ⟨hco, hb⟩
        · exact Or.inl h0
        · exact Or.inr ⟨GroupIso.W9Deep.carriesOrig_tCall hco, hb⟩
    | some o =>
      obtain ⟨hgo, hfb⟩ := h5some f o h5
      intro pl hpl
      rw [hgo] at hpl
      obtain ⟨k, -, -, hch⟩ := ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).2 pl hpl
      refine ⟨fun j hj => ⟨(hch j hj).1.2.2, (hch j hj).1.1.book⟩,
        fun j hj a gs hpost => ?_⟩
      rw [hfb]
      obtain ⟨hfl, -, hco⟩ := (hch j hj).2 a gs hpost
      exact Or.inr ⟨hco, hfl.1.book⟩
  have hchild : ∀ f, TInv R f → Reach R A.loc A.fib f → GroupIso.W12Glue.OrigInv f →
      ∀ pl, (A.loc f).1 = some pl →
        (∀ j < pl.1.length, GroupIso.W12Glue.OrigInv (plQ f pl j)) ∧
        (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
          GroupIso.W12Glue.OrigInv (A.fib (f, j, (a, gs)))) := fun f hf hr hinv pl hpl =>
    GroupIso.W12Glue.child_origInv (Reach R A.loc A.fib) W4Deep.g1_spec W5Deep.g4_spec
      (fun f hf hr hinv hs => hkids f hf hr hinv hs) hf hr hinv hpl
  induction hr with
  | root hroot => exact ⟨tinv_root hroot, GroupIso.W12Glue.origInv_root hroot⟩
  | @quot f pl j hrf hpl hj ih =>
    exact ⟨((hloc f ih.1 hrf ih.2).2 pl hpl).quot j hj |>.1,
      (hchild f ih.1 hrf ih.2 pl hpl).1 j hj⟩
  | @fibre f pl j a gs hrf hpl hj hpost ih =>
    exact ⟨((hloc f ih.1 hrf ih.2).2 pl hpl).fib j hj a gs hpost |>.1,
      (hchild f ih.1 hrf ih.2 pl hpl).2 j hj a gs hpost⟩

/-- **Steps G2 (presentation), G7 and T0–T4 of `tensor:algorithm` on the input of Step G7, the
solvability of the system of Step G6, and the cost bound of the candidate lists** (`tensor:G2` (G2), `tensor:G6` (G6: the solvability of its linear system), `tensor:algorithm` (G7), `tensor:tensor-reductions`
(T0–T4); `tensor:degree-two-exit`, `tensor:affine-normalization` (proof of `tensor:affine-normalization`: that the system of Step G6 is solvable), `tensor:affine-reduction`,
`tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for the contraction lists, with the measure
`ν` of `tensor:tensor-details`, and `tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_steps_g7` with the input condition of Step G7 (`W10Deep.G7Input`, `tensor:G7`) available to Steps G7 and T0–T4, and with the solvability of the system of Step G6
(`W10Deep.G6Solvable`) as a separate field (`DeepOK9`). The input condition is proved from the
solvability on the calls with irreducible arguments (`W10Deep.g7Input_of`, `TTI2/Deep/G6/JInv.lean`):
the lifts of generators of `D` are joint matrices of elements of `H` (`W10Deep.lift_blocks`), so
`O_p(H)` acts trivially on the irreducible arguments (`W10Deep.opc_blocks`) and, `D` being normal,
every `B_i = (V_j ⊗ V_l)^D` is preserved by `H` (`W10Deep.bSp_inv`, `tensor:pairing-map-its-parameters`); the
insertions commute with the actions, so `J(Z)` is `H`-invariant (`W10Deep.jSpan_inv`, `tensor:pairing-map-its-parameters`); and the cocycle identity extends `c_s^b ∈ J(Z)` from the listed generators to all of
`H` (`W10Deep.tCall_cocycle_mem`, `tensor:change-origin-h`).

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g2p` (the presentation of Step G2) and `g7`, `fib7` (Steps G7 and
T0–T4), and a constant `Cb`, such that for every root parameter `R` the dispatcher of Steps G1, G4
(`W4Deep.g1A`, `W5Deep.g4A`) and `g5With C (g6Of C g7)` satisfies `DeepOK9`: the presentations of
Step G2 are correct; on the calls of a run on which the paper continues at Step G6, the system of
Step G6 is solvable (or `c = 0`), and, under the input condition of Step G7, the outputs of `g7` at
the translated comparisons are correct, their children keep the reference dimensions and the
prime, and each meets `(tensor:smaller-call)`, or keeps the dimensions with a group of at most half
the order on the original spaces, or (a fibre) has `N = 0` (`G5Shape`); and along a path in a
segment the candidate lists of Steps G6, G7 and T0–T4 have product at most `p^{Cb Σ_i a_i}`, and at
most `p^{Cb (Σ_i (a_i - dim A_i) + min_i a_i)}` up to a call whose local step is a reset at Step G3
or a subspace orbit of Step G4 or G5 (`W7Deep.SegLists6`).

Proved, with `C₁` at least `W9Deep.lcC1` and `17`, from

* (i) the presentation step with the exit property of `tensor:degree-two-exit`
  (`W11Deep.g2_exit`): it gives `κ`, `β`, `g2p` and the field `g2p`; on the calls of a run on
  which the paper continues at Step G6 (`G5Stage`: initialized, `N ≠ 0`, irreducible arguments
  without permuted decomposition, `g2p` returns `none`), which list their original spaces
  (`reach_tinv_origInv`), the three arguments have a large classical component
  (`W11Deep.G2Exit`), of multiplicity one since Step G5 does not apply;
* (iii) Steps G7 and T0–T4 for the dispatcher with this `g2p` (`g7_steps`, reduced, through
  `g7_run`, to the algorithmic sub-step `g7_core_run`, itself reduced in wave 15 to
  `g7_run_facts`, `W14G7P.g7_alt_paper`, `W14T23.t2_test` and `W14T23.t3b_step`): `g7`, `fib7`,
  `Cb`, the restriction of the translations to the kernel (`G7OK.kern`), the original spaces of the children (`G7OK.orig`) and the remaining fields
  of `DeepOK9`;
* (ii) the solvability of the system of Step G6 (`W11Deep.g6_solvable`, `tensor:affine-normalization`,
  proved from the cohomology of the cubic quotient, `W11Deep.g6_cubic`), which gives the field
  `solv`. -/
theorem deep_steps_g8 : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g7 : CallSt → TLoc) (fib7 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g7 encCallSt encTLoc ∧
      ComputableInPolyTime fib7 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK9 R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
          g5With C (g6Of C g7), fib5With C (fib6Of C fib7)⟩ g7 fib7 Cb := by
  obtain ⟨κ, β, C₁, hi⟩ := GroupIso.W11Deep.g2_exit
  choose C₃ h3 using g7_steps
  refine ⟨κ, β, max (max C₁ (C₃ κ β)) (max GroupIso.W9Deep.lcC1 17), fun C hC g2s hg2s => ?_⟩
  have hC1 : C₁ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hC3 : C₃ κ β ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC17 : 17 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  obtain ⟨g2p, hp, hok2⟩ := hi C hC1
  obtain ⟨g7, fib7, Cb, h7, hf7, hok7⟩ := h3 κ β C hC3 g2s hg2s g2p hp
  refine ⟨g2p, g7, fib7, Cb, hp, h7, hf7, fun R => ?_⟩
  obtain ⟨hcorr, hexit⟩ := hok2 R (dispG7 C g2p g2s g7 fib7) rfl
  have H := hok7 R hcorr hexit
  have hex : ∀ f, TInv R f → Reach R (dispG7 C g2p g2s g7 fib7).loc
      (dispG7 C g2p g2s g7 fib7).fib f → G5Stage (dispG7 C g2p g2s g7 fib7) f →
      GroupIso.W11Deep.G2Exit C f := fun f hf hr hs =>
    hexit f hf hr hs.1 hs.2.1 (GroupIso.W12Glue.origListed_of_origInv
      (reach_tinv_origInv hC6 hC17 hg2s hcorr hexit H hr).2 hs.1 hs.2.1)
      hs.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1
  exact ⟨hcorr,
    fun f hf hr hs h5 hnp => GroupIso.W11Deep.g6_solvable hf hC6 hs.1 hs.2.2.1 hs.2.2.2.2.2
      (hex f hf hr hs) hnp (H.kern f hf hr hs h5 hnp (hex f hf hr hs)),
    fun f hf hr hs h5 hnp hin => H.correct f hf hr hs h5 hnp (hex f hf hr hs) hin,
    fun f hf hr hs h5 hnp hin => H.keep f hf hr hs h5 hnp (hex f hf hr hs) hin,
    fun f hf hr hs h5 hnp hin => H.shape f hf hr hs h5 hnp (hex f hf hr hs) hin,
    H.lists_init, H.lists_reset⟩

/-- **Steps G2 (presentation), G7 and T0–T4 of `tensor:algorithm`, after the origin update of
Step G6, with the cost bound of their candidate lists** (`tensor:G2` (G2), `tensor:G6` (G6:
the solvability of its linear system), `tensor:algorithm` (G7), `tensor:tensor-reductions` (T0–T4);
`tensor:degree-two-exit`, `tensor:affine-normalization` (proof of `tensor:affine-normalization`: that the system of Step G6 is solvable), `tensor:affine-reduction`,
`tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for the contraction lists, with the measure
`ν` of `tensor:tensor-details`, and `tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_steps_g6` with the construction of Step G6 fixed (`TTI2/Deep/G6/`): `g6` is
`g6Of C g7`, which runs `g7` on the comparison `W9Deep.tCall C f` after the change of origin
(`(tensor:origin-update)`, `tensor:G6`). `W9Deep.tCall` is proved: it is computed in
polynomial time (`W9Deep.tCall_polyTime`), and it is a valid call satisfying the invariant
(`W9Deep.tinv_tCall`) with the group, the arguments, the bookkeeping and the transporter of the
call (`W9Deep.tr_tCall`, `tensor:change-origin-h`). Its construction (`W9Deep.bVec`): the selected
classical product `D` of `thm:large-component`(3) for the joint action of `H` on the three
arguments (`W9Deep.dG`, by `MatrixGroup.thm_large_component` with threshold constant `C`), the
invariant pairings `B_i = (V_j ⊗ V_l)^D` (`W9Deep.bSp`), the pairing submodule
`J(Z) = Σ_i κ_i(V_i ⊗ B_i)` (`W9Deep.jBasis`, `tensor:pairing-map-its-parameters`), and a solution `b` of
`(ρ_s - 1) b - c_s ∈ J(Z)` on the listed generators (`b = 0` when `c = 0` or when the system has
no solution), with translations `c_s^b = c_s + b - ρ_s(b)`, source `x + b`, target `y + b` and
`N := Z`.

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g2p` (the presentation of Step G2) and `g7`, `fib7` (Steps G7 and
T0–T4), and a constant `Cb`, such that for every root parameter `R` the dispatcher of Steps G1, G4
(`W4Deep.g1A`, `W5Deep.g4A`) and `g5With C (g6Of C g7)` satisfies `DeepOK8`: the presentations of
Step G2 are correct; on the calls of a run on which the paper continues at Step G6, the outputs of
`g7` at the translated comparisons are correct, their children keep the reference dimensions and
the prime, and each meets `(tensor:smaller-call)`, or keeps the dimensions with a group of at most
half the order on the original spaces, or (a fibre) has `N = 0` (`G5Shape`); and along a path in a
segment the candidate lists of Steps G6, G7 and T0–T4 have product at most `p^{Cb Σ_i a_i}`, and
at most `p^{Cb (Σ_i (a_i - dim A_i) + min_i a_i)}` up to a call whose local step is a reset at Step
G3 or a subspace orbit of Step G4 or G5 (`W7Deep.SegLists6`).

Proved from `deep_steps_g8` (reduced to the sub-steps `W11Deep.g6_cubic` and `g7_core_run`, and,
through Step T1, `W11Cogen.twoEnvCover_alg_same`) and the input condition of Step G7
(`W10Deep.g7Input_of`, `TTI2/Deep/G6/JInv.lean`), with `C₁` at least `W9Deep.lcC1`: on the calls
of a run on which the paper continues at Step G6, the arguments are irreducible (`G5Stage`), so
the solvability of the system of Step G6 (`DeepOK9.solv`) gives the input condition of Step G7
(`J(Z)` is `H`-invariant and `c_h^b ∈ J(Z)` for all `h ∈ H`, `tensor:pairing-map-its-parameters`, `tensor:change-origin-h`)
under which `deep_steps_g8` provides Steps G7 and T0–T4. -/
theorem deep_steps_g7 : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g7 : CallSt → TLoc) (fib7 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g7 encCallSt encTLoc ∧
      ComputableInPolyTime fib7 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK8 R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
          g5With C (g6Of C g7), fib5With C (fib6Of C fib7)⟩ g7 fib7 Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_steps_g8
  refine ⟨κ, β, max C₁ GroupIso.W9Deep.lcC1, fun C hC g2s hg2s => ?_⟩
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C := le_of_max_le_right hC
  obtain ⟨g2p, g7, fib7, Cb, hp, h7, hf7, hok⟩ := h C (le_of_max_le_left hC) g2s hg2s
  refine ⟨g2p, g7, fib7, Cb, hp, h7, hf7, fun R => ?_⟩
  have H := hok R
  have hin : ∀ f, TInv R f → Reach R _ _ f → G5Stage _ f → GroupIso.W6Deep.g5A C f = none →
      (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W10Deep.G7Input C f :=
    fun f hf hr hs h5 hnp =>
      GroupIso.W10Deep.g7Input_of hf hC6 hs.2.2.1 (H.solv f hf hr hs h5 hnp)
  exact ⟨H.g2p, fun f hf hr hs h5 hnp => H.correct f hf hr hs h5 hnp (hin f hf hr hs h5 hnp),
    fun f hf hr hs h5 hnp => H.keep f hf hr hs h5 hnp (hin f hf hr hs h5 hnp),
    fun f hf hr hs h5 hnp => H.shape f hf hr hs h5 hnp (hin f hf hr hs h5 hnp),
    H.lists_init, H.lists_reset⟩

/-- **Steps G2 (presentation), G6, G7 and T0–T4 of `tensor:algorithm`, with the cost bound of
their candidate lists** (`tensor:G2` (G2), `tensor:G6` (G6),
`tensor:algorithm` (G7), `tensor:tensor-reductions` (T0–T4); `tensor:degree-two-exit`, `tensor:affine-normalization`
(`tensor:affine-normalization`), `tensor:affine-reduction`, `tensor:group-reduction` (proof of `tensor:group-details`),
`tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) for
the contraction lists, with the measure `ν` of `tensor:tensor-details`, and
`tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_after_g5` without its two parts that are now proved: the orbit bound of Step G5
(`W7Deep.orbL5_le_pow`, `tensor:balanced-subspace`), by which the test of
`W6Deep.g5A C` is the paper's for `C ≥ 17` (`W7Deep.test5_iff_paper`), and the payment of the
subspace orbits of Steps G4 and G5 in part (ii) of `tensor:recursive-call-bounds`
(`W7Deep.segLists_of_six`, `tensor:g7-image-budget`).

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g2p` (the presentation of Step G2) and `g6`, `fib6` (Steps G6, G7
and T0–T4), and a constant `Cb`, such that for every root parameter `R` the dispatcher of Steps
G1, G4 (`W4Deep.g1A`, `W5Deep.g4A`) and `g5With C g6` satisfies `DeepOK7`: the presentations of
Step G2 are correct; on the calls of a run on which the paper continues at Step G6, the outputs
of `g6` are correct, their children keep the reference dimensions and the prime, and each meets
`(tensor:smaller-call)`, or keeps the dimensions with a group of at most half the order on the
original spaces, or (a fibre) has `N = 0` (`G5Shape`); and along a path in a segment the
candidate lists of Steps G6, G7 and T0–T4 have product at most `p^{Cb Σ_i a_i}`, and at most
`p^{Cb (Σ_i (a_i - dim A_i) + min_i a_i)}` up to a call whose local step is a reset at Step G3 or
a subspace orbit of Step G4 or G5.

Why it is true: see the docstring of `deep_steps` for the steps. The bounds of `SegLists6` are
those of `tensor:g7-image-budget`: `C Σ_i a_i` at an intermediate
computation, and, at a reset and for the contraction charges preceding the last subspace orbit
(`tensor:g7-image-budget`), the telescoping bound of `tensor:g7-image-budget`: an ordinary high-rank or
projected contraction is charged at most `256 (ν - ν')`, and between the at most five merges of
types `ν` decreases by at most twice the decrease of `Σ_i dim A_i`, so these charges telescope
into `O(Σ_i (a_i - dim A_i))`; the merges, the tuple choice of Step T2 and the final step are at
most seven exceptional charges of at most `6 c₀`, `c₀ = min_i a_i`.

Proved from the construction of Step G6 (`TTI2/Deep/G6/`) and `deep_steps_g7` (reduced, through
`deep_steps_g8`, to the sub-steps `W11Deep.g6_cubic` and `g7_core_run`, and, through Step T1,
`W11Cogen.twoEnvCover_alg_same`), with `C₁` at least `W9Deep.lcC1` (the least threshold constant of `thm:large-component`): `g6` is
`g6Of C g7`, which runs `g7` on the comparison `W9Deep.tCall C f` after the change of origin of
Step G6, and `fib6` is `fib6Of C fib7`. The translated comparison is computed in polynomial time
(`W9Deep.tCall_polyTime`) and has the group, the arguments, the bookkeeping, the original spaces
and the transporter of the call (`W9Deep.tr_tCall`, `tensor:change-origin-h`), so the correctness, the
bookkeeping and the progress of the plans of `g7` at it are those of `g6` at the call
(`W9Deep.locCorrect_transfer`, `W9Deep.g5Keep_transfer`, `g5Shape_tCall`). -/
theorem deep_steps_g6 : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g6 : CallSt → TLoc) (fib6 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g6 encCallSt encTLoc ∧
      ComputableInPolyTime fib6 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK7 R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
          g5With C g6, fib5With C fib6⟩ g6 fib6 Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_steps_g7
  refine ⟨κ, β, max C₁ GroupIso.W9Deep.lcC1, fun C hC g2s hg2s => ?_⟩
  have hC6 : GroupIso.W9Deep.lcC1 ≤ C := le_of_max_le_right hC
  obtain ⟨g2p, g7, fib7, Cb, hp, h7, hf7, hok⟩ := h C (le_of_max_le_left hC) g2s hg2s
  have ht := GroupIso.W9Deep.tCall_polyTime hC6
  refine ⟨g2p, g6Of C g7, fib6Of C fib7, Cb, hp, h7.comp ht, ?_, fun R => ?_⟩
  · exact hf7.comp (g := fun x : FibIn => (GroupIso.W9Deep.tCall C x.1, x.2))
      ((ht.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have H := hok R
  have htr : ∀ f, TInv R f → tr (GroupIso.W9Deep.tCall C f) R.m = tr f R.m := fun f hf =>
    GroupIso.W9Deep.tr_tCall hf.ok hf.P_nil C
  refine ⟨H.g2p, fun f hf hr hs h5 hnp => ?_, fun f hf hr hs h5 hnp => ?_,
    fun f hf hr hs h5 hnp => ?_, H.lists_init, H.lists_reset⟩
  · exact GroupIso.W9Deep.locCorrect_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl
      (htr f hf) (fun _ _ _ => rfl) (H.correct f hf hr hs h5 hnp)
  · exact GroupIso.W9Deep.g5Keep_transfer (f := f) (g := GroupIso.W9Deep.tCall C f) rfl rfl rfl
      (htr f hf) rfl (fun _ _ _ => rfl) (H.keep f hf hr hs h5 hnp)
  · exact g5Shape_tCall (htr f hf) (H.shape f hf hr hs h5 hnp)

/-- **Steps G2 (presentation), G6, G7 and T0–T4 of `tensor:algorithm`, with the cost bounds for
fixed reference dimensions, after the proved Steps G1, G4 and G5** (`tensor:G2` (G2),
`tensor:G6` (G6), `tensor:algorithm` (G7), `tensor:tensor-reductions` (T0–T4);
`tensor:degree-two-exit`, `tensor:affine-normalization`, `tensor:affine-reduction`
(`tensor:affine-reduction`), `tensor:group-reduction` (proof of `tensor:group-details`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`); part (ii) of `tensor:recursive-call-bounds` (proof of `tensor:recursive-call-bounds-proof`) with
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), `tensor:balanced-subspace`, the measure `ν` of
`tensor:tensor-details`, and `tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_after_g4` with Step G5 fixed to the proved algorithm `W6Deep.g5A C` and its fibre
builder `W6Deep.fib5A C` (`W6Deep.g5_spec`, `tensor:G5`: for an argument `V_k` whose local
component under `thm:large-component` is a classical group with `|S/Z(S)| > T_cl = p^{C d}` and
`V_k ≅ X^{⊕ m}` with `m ≥ 2` copies of its natural module `X`, `L` is the sum of the first `⌊m/2⌋`
copies; the orbit `H · L` is enumerated with representatives `u` and the stabilizer
`K = Stab_H(L)`; in each coset `uK` the restricted comparison `(tensor:restricted-call)` is split
along `L` as in Step G4). The dispatcher is that of Steps G1, G4 (`W4Deep.g1A`, `W5Deep.g4A`) and
Steps G5–G7 and T0–T4 `g5With C g6`: Step G5 if it applies, otherwise `g6`.

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g2p` (the presentation of Step G2) and `g6`, `fib6` (Steps G6, G7
and T0–T4), and a constant `Cb`, such that for every root parameter `R` the dispatcher satisfies
`DeepOK6`: the presentations of Step G2, and the outputs of `g6` on the calls of a run reaching
Steps G5–G7 and T0–T4 to which Step G5 does not apply, are correct; the children of the latter keep
the reference dimensions and the prime, and each meets `(tensor:smaller-call)`, or keeps the
dimensions with a group of at most half the order on the original spaces, or (a fibre) has
`N = 0` (`G5Shape`); and every segment of calls with fixed reference dimensions meets part (ii)
of `tensor:recursive-call-bounds`.

Proved from the orbit bound of Step G5 and the payment of the subspace orbits (`W7Deep`, see
`deep_steps_g6`) and the sub-step `deep_steps_g6`, with `C₁` at least `17` and the constant `Cb`
of part (ii) replaced by `129 Cb + 3`.

Why it is true: see the docstring of `deep_steps`. `W6Deep.g5A C` is Step G5 of the paper: on
the calls reaching Step G5 its test is that of `tensor:G5` for the local data of
`thm:large-component` on the single block `V_k` (a classical local component with
`|S/Z(S)| > p^{C d}` and `V_k ≅ X^{⊕ m}`, `m ≥ 2`), provided the orbit search lists at most
`budget` cosets (`W6Deep.test5_iff`), and that proviso holds whenever the paper's test does, by
`tensor:balanced-subspace` (`|H · L| ≤ p^{f m²} ≤ p^{dim A_k}`;
`W7Deep.orbL5_le_pow`, proved for `C ≥ 17`). So `g6` is called exactly on the calls on which the
paper continues at Step G6 (`W7Deep.not_paper_of_none`). The plans of Step G5 have at most
`p^{dim A_k}` cosets, and their children have dimension at most `2 dim A_k / 3` in the argument
`k`, so they meet `(tensor:smaller-call)` (`W6Deep.g5_children_smaller`) and the list is paid by
the dimension loss at the next reset (`tensor:recursive-call-bounds-proof`; `W7Deep.segLists_of_six`). -/
theorem deep_after_g5 : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g6 : CallSt → TLoc) (fib6 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g6 encCallSt encTLoc ∧
      ComputableInPolyTime fib6 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK6 R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
          g5With C g6, fib5With C fib6⟩ g6 fib6 Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_steps_g6
  refine ⟨κ, β, max C₁ 17, fun C hC g2s hg2s => ?_⟩
  have hC17 : 17 ≤ C := le_of_max_le_right hC
  obtain ⟨g2p, g6, fib6, Cb, hp, h6, hf6, hok⟩ := h C (le_of_max_le_left hC) g2s hg2s
  refine ⟨g2p, g6, fib6, 129 * Cb + 3, hp, h6, hf6, fun R => ?_⟩
  have H := hok R
  set A : Algs := ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A,
    g5With C g6, fib5With C fib6⟩ with hA
  have hnp : ∀ f, TInv R f → G5Stage A f → GroupIso.W6Deep.g5A C f = none →
      ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k := fun f hf hs h5 =>
    GroupIso.W7Deep.not_paper_of_none hC17 hf hs h5
  have h5some : ∀ f, G5Stage A f → ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)) :=
    fun f _ o h5 => ⟨by simp [A, g5With, h5], fun j a gs => by simp [A, fib5With, h5]⟩
  have h5none : ∀ f, G5Stage A f → GroupIso.W6Deep.g5A C f = none → A.g5 f = g6 f ∧
      ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib6 (f, j, (a, gs)) :=
    fun f _ h5 => ⟨by simp [A, g5With, h5], fun j a gs => by simp [A, fib5With, h5]⟩
  have hkeep6 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      GroupIso.W6Deep.g5A C f = none → G5Keep R g6 fib6 f := fun f hf hr hs h5 =>
    H.keep f hf hr hs h5 (hnp f hf hs h5)
  -- the correctness of the dispatcher on the calls of a run
  have hg5 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      LocCorrect R (TInv R) A.fib5 f (A.g5 f) := by
    intro f hf hr hs
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      rw [(h5none f hs h5).1]
      exact locCorrect_congr (fun j a gs => ((h5none f hs h5).2 j a gs).symm)
        (H.correct f hf hr hs h5 (hnp f hf hs h5))
    | some o =>
      rw [(h5some f hs o h5).1]
      exact locCorrect_congr (fun j a gs => ((h5some f hs o h5).2 j a gs).symm)
        ((GroupIso.W6Deep.g5_spec C).2.2 R f hf hs.1 o h5).1
  have hloc : ∀ f, TInv R f → Reach R A.loc A.fib f →
      LocCorrect R (TInv R) A.fib f (A.loc f) := fun f hf hr =>
    loc_correct A (Reach R A.loc A.fib) W4Deep.g1_spec W5Deep.g4_spec hg2s H.g2p
      (fun f hf hrf hi hz hirr hg2 hs hp => hg5 f hf hrf ⟨hi, hz, hirr, hg2, hs, hp⟩) hf hr
  -- the plans of `g6` are not resets
  have hnreset : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      GroupIso.W6Deep.g5A C f = none → g6 f ≠ resetLoc f := by
    intro f hf hr hs h5 he
    have hsh := H.shape f hf hr hs h5 (hnp f hf hs h5) ([idL f.1.m], [resetChild f])
      (by rw [he]; rfl)
    rcases (hsh.1 0 (by simp)) with hsm | ⟨-, -, hcard⟩
    · refine GroupIso.W7Deep.not_smallerNow_of_eq' (g := plQ f ([idL f.1.m], [resetChild f]) 0)
        (fun i hi => ?_) hsm
      interval_cases i <;> rfl
    · have hpos := origCard_pos hf.ok
      have : imgCard R f (grp (plQ f ([idL f.1.m], [resetChild f]) 0) R.m) = origCard R f := rfl
      omega
  refine ⟨H.g2p, fun f hf hr hs h5 => H.correct f hf hr hs h5 (hnp f hf hs h5),
    fun f hf hr hs h5 => hkeep6 f hf hr hs h5,
    fun f hf hr hs h5 => H.shape f hf hr hs h5 (hnp f hf hs h5), fun f hf hr hi => ?_,
    fun f hf hr hi hres => ?_⟩
  · have hib : initB f = false := by
      by_contra h; exact hi (initB_iff.1 (by simpa using h))
    have hpl : (A.loc f).1 = some ([idL f.1.m], [initChild f]) := by
      simp [Algs.loc, hib, initLoc, oneLoc, initChild]
    exact GroupIso.W7Deep.segLists_of_six hC17 W4Deep.g1_spec W5Deep.g4_spec h5some h5none hkeep6
      hloc hnreset (Reach.quot hr hpl (j := 0) (by simp)) rfl (H.lists_init f hf hr hi)
  · have hpl : (A.loc f).1 = some ([idL f.1.m], [resetChild f]) := by rw [hres]; rfl
    exact GroupIso.W7Deep.segLists_of_six hC17 W4Deep.g1_spec W5Deep.g4_spec h5some h5none hkeep6
      hloc hnreset (Reach.quot hr hpl (j := 0) (by simp)) rfl (H.lists_reset f hf hr hi hres)

/-- **Steps G2 (presentation), G5–G7 and T0–T4 of `tensor:algorithm`, with the cost bounds for
fixed reference dimensions, after the proved Steps G1 and G4** (`tensor:G2` (G2),
`tensor:G5` (G5), `tensor:G6` (G6), `tensor:algorithm` (G7), `tensor:tensor-reductions` (T0–T4);
`tensor:degree-two-exit`, `tensor:balanced-subspace`, `tensor:affine-normalization`
(`tensor:affine-normalization`), `tensor:affine-reduction`, `tensor:group-reduction` (proof of `tensor:group-details`),
`tensor:tensor-reduction` (proof of `tensor:tensor-details`); part (ii) of `tensor:recursive-call-bounds`
(`tensor:recursive-call-bounds`, proof of `tensor:recursive-call-bounds-proof`) with `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), the measure `ν` of `tensor:tensor-details`, and `tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_rest` with Step G4 fixed to the proved algorithm `W5Deep.g4A` and its fibre builder
`W5Deep.fib4A` (`W5Deep.g4_spec`, `tensor:group-reductions`: for an irreducible argument `V_k` with a
decomposition into `s ≥ 2` blocks permuted by `H` (`thm:group-1`(2)), `L` is the sum of the first
`⌊s/2⌋` blocks; the orbit `H · L` is enumerated with representatives `u` and the stabilizer
`K = Stab_H(L)`; in each coset `uK` the restricted comparison `(tensor:restricted-call)` is split
along `L` as in Step G1: the quotient call compares the top layer `V_k/L` under `K`, and after its
answer `a ⟨gs⟩` the fibre call compares the bottom layer `L` under `⟨gs⟩`; all layer comparisons are
presented in a basis of `V_k` adapted to `L` and carry the original spaces). The decomposition is
one of `V_k = A_k^*`; it dualizes to the decomposition `A_k = D_1 ⊕ ⋯ ⊕ D_s` of `tensor:G4`, and
`L` is the annihilator of the sum of the last `⌈s/2⌉` summands `D_i`, whose orbit and stabilizer
are those of that sum.

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g2p` (the presentation of Step G2) and `g5`, `fib5` (Steps G5–G7
and T0–T4), and a constant `Cb`, such that for every root parameter `R` the dispatcher of these
steps and of Steps G1 and G4 satisfies `DeepOK`: the presentations of Step G2 and the outputs of
Steps G5–G7 and T0–T4 are correct on the calls of a run; the children of the latter keep the
reference dimensions and the prime, and each meets `(tensor:smaller-call)`, or keeps the
dimensions with a group of at most half the order on the original spaces, or (a fibre) has
`N = 0` (`G5Shape`); and every segment of calls with fixed reference dimensions meets part (ii)
of `tensor:recursive-call-bounds`.

Why it is true: see the docstring of `deep_steps`. The plans of Step G4 have at most
`2^s ≤ 2^{dim A_k}` cosets, and their children have dimension at most `2 dim A_k / 3` in the
argument `k` (`tensor:balanced-subspace`), so they meet `(tensor:smaller-call)`
(`W5Deep.g4_children_smaller`) and the list is paid by the dimension loss at the next reset
(`tensor:recursive-call-bounds-proof`).

Proved from Step G5 (`W6Deep.g5_spec`, `W6Deep.g5_children_smaller`) and `deep_after_g5` (itself
proved from `deep_steps_g6`, which is reduced to the sub-steps of `deep_steps_g8`): `g5` is
`g5With C g6`, Step G5 if it applies and otherwise `g6`; on the calls to which Step G5 applies
its plans are correct, their children keep the bookkeeping and the prime
(they are layers carrying the original spaces) and meet `(tensor:smaller-call)`. -/
theorem deep_after_g4 : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (Cb : ℕ),
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g5 encCallSt encTLoc ∧
      ComputableInPolyTime fib5 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, W5Deep.g4A, W5Deep.fib4A, g5, fib5⟩
          Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_after_g5
  refine ⟨κ, β, C₁, fun C hC g2s hg2s => ?_⟩
  obtain ⟨g2p, g6, fib6, Cb, hp, h6, hf6, hok⟩ := h C hC g2s hg2s
  obtain ⟨h5P, hf5P, h5S⟩ := GroupIso.W6Deep.g5_spec C
  refine ⟨g2p, g5With C g6, fib5With C fib6, Cb, hp, ?_, ?_, fun R => ?_⟩
  · exact ComputableInPolyTime.optionElimWithInput (encB := encTLoc) (body := fun _ o => o) h5P h6
      (ComputableInPolyTime.snd _ _)
  · exact ComputableInPolyTime.optionElimWithInput (encB := encTLoc)
      (value := fun x : FibIn => GroupIso.W6Deep.g5A C x.1)
      (body := fun x _ => GroupIso.W6Deep.fib5A C x) (h5P.comp (ComputableInPolyTime.fst _ _)) hf6
      (hf5P.comp (ComputableInPolyTime.fst _ _))
  have H := hok R
  -- on a call to which Step G5 does not apply, Steps G5–G7 and T0–T4 are `g6`
  have hnone : ∀ f, GroupIso.W6Deep.g5A C f = none → g5With C g6 f = g6 f ∧
      ∀ j a gs, fib6 (f, j, (a, gs)) = fib5With C fib6 (f, j, (a, gs)) := fun f h5 =>
    ⟨by simp [g5With, h5], fun j a gs => by simp [fib5With, h5]⟩
  -- on a call to which Step G5 applies, they are Step G5
  have hsome : ∀ f o, GroupIso.W6Deep.g5A C f = some o → g5With C g6 f = o ∧
      ∀ j a gs, GroupIso.W6Deep.fib5A C (f, j, (a, gs)) = fib5With C fib6 (f, j, (a, gs)) :=
    fun f o h5 => ⟨by simp [g5With, h5], fun j a gs => by simp [fib5With, h5]⟩
  refine ⟨H.g2p, fun f hf hr hs => ?_, fun f hf hr hs => ?_, fun f hf hr hs => ?_, H.lists_init,
    H.lists_reset⟩
  · show LocCorrect R (TInv R) (fib5With C fib6) f (g5With C g6 f)
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none =>
      rw [(hnone f h5).1]
      exact locCorrect_congr (hnone f h5).2 (H.correct f hf hr hs h5)
    | some o =>
      rw [(hsome f o h5).1]
      exact locCorrect_congr (hsome f o h5).2 (h5S R f hf hs.1 o h5).1
  · show G5Keep R (g5With C g6) (fib5With C fib6) f
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none => exact g5Keep_congr (hnone f h5).1.symm (hnone f h5).2 (H.keep f hf hr hs h5)
    | some o =>
      intro pl hpl
      rw [(hsome f o h5).1] at hpl
      obtain ⟨k, -, -, hch⟩ := (h5S R f hf hs.1 o h5).2 pl hpl
      refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
      · obtain ⟨⟨hqL, -, hqC⟩, -⟩ := hch j hj
        exact ⟨hqL.book, by show (plQ f pl j).1.field.p = f.1.field.p; rw [hqC.field]⟩
      · obtain ⟨-, hfib⟩ := hch j hj
        obtain ⟨hφL, -, hφC⟩ := hfib a gs hpost
        rw [← (hsome f o h5).2 j a gs]
        exact ⟨hφL.1.book, by
          show (GroupIso.W6Deep.fib5A C (f, j, (a, gs))).1.field.p = f.1.field.p
          rw [hφC.field]⟩
  · show G5Shape R (g5With C g6) (fib5With C fib6) f
    cases h5 : GroupIso.W6Deep.g5A C f with
    | none => exact g5Shape_congr (hnone f h5).1.symm (hnone f h5).2 (H.shape f hf hr hs h5)
    | some o =>
      intro pl hpl
      rw [(hsome f o h5).1] at hpl
      have hsm := GroupIso.W6Deep.g5_children_smaller hf hs.1 h5 pl hpl
      refine ⟨fun j hj => Or.inl (hsm j hj).1, fun j hj a gs hpost => ?_⟩
      rw [← (hsome f o h5).2 j a gs]
      exact Or.inl ((hsm j hj).2 a gs hpost)

/-- **Steps G2 (presentation), G4–G7 and T0–T4 of `tensor:algorithm`, with the cost bounds for
fixed reference dimensions, after the proved Step G1** (algorithmic sub-step: `tensor:G2`
(G2), `tensor:group-reductions` (G4, G5), `tensor:algorithm` (G6, G7), `tensor:tensor-reductions` (T0–T4);
`tensor:flag-comparison`, `tensor:degree-two-exit`, `tensor:balanced-subspace`
(`tensor:balanced-subspace`), `tensor:affine-normalization`, `tensor:affine-reduction`,
`tensor:group-reduction` (proof of `tensor:group-reduction-proof`), `tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:recursive-call-bounds` (proof of `tensor:recursive-call-bounds-proof`) with
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), the measure `ν` of `tensor:tensor-details`, and
`tensor:group-local-bounds` (`tensor:group-reduction-proof`)).

This is `deep_steps` with Step G1 fixed to the proved algorithm `W4Deep.g1A` and its fibre builder
`W4Deep.fib1A W4Deep.membA` (`W4Deep.g1_spec`, `tensor:G1`: split the first reducible
argument `V_k` along an invariant subspace `L` of least dimension among the cyclic submodules,
`thm:group-1`(1); the quotient call compares the top layer `V_k/L` under `H`, and after its answer
`a ⟨gs⟩` the fibre call compares the bottom layer of `N` on `L` under `⟨gs⟩`, as in
`transport:fiber`; all layer comparisons are presented in a basis of `V_k` adapted to `L` and carry
the original spaces). Fixing Step G1 fixes the content of the layer comparisons in the Kronecker
coordinates of `Z`, which the later steps read (see the module docstring of `TTI2/Steps.lean`).

There are catalogue constants `κ`, `β` and `C₁` such that for every threshold constant `C ≥ C₁`
and every implementation `g2s` of the solving part of Step G2 meeting its specification, there
are polynomial-time algorithms `g4`, `fib4` (Step G4, meeting `G4Spec`), `g2p` (the presentation
of Step G2) and `g5`, `fib5` (Steps G5–G7 and T0–T4), and a constant `Cb`, such that for every
root parameter `R` the dispatcher of these steps and of Step G1 satisfies `DeepOK`: the
presentations of Step G2 and the outputs of Steps G5–G7 and T0–T4 are correct on the calls of a
run; the children of the latter keep the reference dimensions and the prime, and each meets
`(tensor:smaller-call)`, or keeps the dimensions with a group of at most half the order on the
original spaces, or (a fibre) has `N = 0` (`G5Shape`); and every segment of calls with fixed
reference dimensions meets part (ii) of `tensor:recursive-call-bounds`.

Why it is true: see the docstring of `deep_steps`; the paper's Step G1 compares along the refined
argument flags, and splitting one invariant subspace at a time, with the layers split again in the
recursive calls, gives the same successive comparisons (`TTI2.G1Shape`).

Proved from Step G4 (`W5Deep.g4_spec`) and the sub-step `deep_after_g4`. -/
theorem deep_rest : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g4 : CallSt → Option TLoc) (fib4 : FibIn → CallSt)
      (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (Cb : ℕ),
      G4Spec g4 fib4 ∧
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g5 encCallSt encTLoc ∧
      ComputableInPolyTime fib5 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK R κ β C
        ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g2p, g2s, g4, fib4, g5, fib5⟩ Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_after_g4
  refine ⟨κ, β, C₁, fun C hC g2s hg2s => ?_⟩
  obtain ⟨g2p, g5, fib5, Cb, hp, h5, hf5, hok⟩ := h C hC g2s hg2s
  exact ⟨W5Deep.g4A, W5Deep.fib4A, g2p, g5, fib5, Cb, W5Deep.g4_spec, hp, h5, hf5, hok⟩

/-- **Steps G1, G2 (presentation), G4–G7 and T0–T4 of `tensor:algorithm`, with the cost bounds
for fixed reference dimensions** (`tensor:G1` (G1), `tensor:G2` (G2),
`tensor:group-reductions` (G4, G5), `tensor:algorithm` (G6, G7), `tensor:tensor-reductions` (T0–T4);
`tensor:flag-comparison`, `tensor:flag-layer-inputs`, `tensor:degree-two-exit`
(`tensor:degree-two-exit`), `tensor:balanced-subspace`, `tensor:affine-normalization`,
`tensor:affine-reduction`, `tensor:group-reduction` (proof of `tensor:group-reduction-proof`),
`tensor:tensor-reduction` (proof of `tensor:tensor-details`); `tensor:recursive-call-bounds` (proof of `tensor:recursive-call-bounds-proof`) with `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) and `tensor:group-local-bounds`
(`tensor:group-reduction-proof`)).

There are catalogue constants `κ`, `β` (the dimension budget and the summand-stabilizer bound of
the controlled catalogues built in Step G2) and `C₁` such that for every threshold constant
`C ≥ C₁` (the threshold `T_cl = p^{C d}` of `tensor:the-group-reductions`, with `d` the stored original
dimension) and every implementation `g2s` of the solving part of Step G2 meeting its
specification, there are polynomial-time algorithms `g1`, `fib1` (Step G1) and `g4`, `fib4`
(Step G4) meeting their specifications (`G1Spec`, `G4Spec`), `g2p` (the presentation of Step G2)
and `g5`, `fib5` (Steps G5–G7 and T0–T4), and a constant `Cb`, such that for every root parameter
`R` the dispatcher `Algs.loc` of these steps satisfies `DeepOK`: the presentations of Step G2 and
the outputs of Steps G5–G7 and T0–T4 are correct on the calls of a run; the children of the
latter keep the reference dimensions and the prime, and each meets `(tensor:smaller-call)`, or
keeps the dimensions with a group of at most half the order on the original spaces, or (a fibre)
has `N = 0` (`G5Shape`); and every segment of calls with fixed reference dimensions meets part
(ii) of `tensor:recursive-call-bounds`: along a path in the segment from its start, with reference
dimensions `a_i`, the product of the candidate-list sizes is at most `p^{Cb Σ_i a_i}`, and at most
`p^{Cb Σ_i (a_i - a_i')}` up to a call made at Step G3 with reference dimensions `a_i'`.

The claims about the calls of a run (`Reach`) are about the calls arising from an initial call,
as in the paper: the lemmas behind Steps G6 and G7 are stated for comparisons reached from
`(tensor:initial-call)` (`tensor:group-details`, `tensor:affine-normalization`), whose translations come from the
flags of the original spaces (`struct:flag-translations`, used at `tensor:restriction-c-r`).

Why it is true. *Correctness*: see the docstring of `TTI2.tensor_deep`, which gives the
construction of each step (`thm:group-1` for Steps G1 and G4, `tensor:degree-two-exit` with the
catalogue of `thm:alternating-dominant-actions` for Step G2, `tensor:balanced-subspace` for
Steps G4 and G5, `tensor:affine-normalization` and `tensor:affine-reduction` for Steps G6 and
G7, `tensor:tensor-reduction` for T0–T4). *Shapes*: the children of Step G5 are the layers of a
split along `B ⊗ W` in the cosets of its stabilizer, of dimension at most `2 dim A_k / 3`
(`tensor:balanced-subspace`), so they meet `(tensor:smaller-call)`; the children of Steps G7(b)
and T1–T4 are restricted comparisons `(tensor:restricted-call)` on the same arguments under proper subgroups `H' < H` of the matrix
group on the original spaces (`tensor:affine-reduction`, `tensor:tensor-reduction`(ii)), or meet
`(tensor:smaller-call)`, and the fibres of candidate cosets are trivial; the children list the
original spaces with the action of their group. *Part (ii)*: `tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`) and `tensor:balanced-subspace`.

Proved from Step G1 (`W4Deep.g1_spec`) and the sub-step `deep_rest`. -/
theorem deep_steps : ∃ κ β C₁ : ℕ, ∀ C ≥ C₁,
    ∀ g2s : CallSt × GroupIso.Deg2.EvalQTMTInst → TransOut, G2SolveSpec κ β C g2s →
    ∃ (g1 : CallSt → Option TLoc) (fib1 : FibIn → CallSt) (g4 : CallSt → Option TLoc)
      (fib4 : FibIn → CallSt) (g2p : CallSt → Option GroupIso.Deg2.EvalQTMTInst)
      (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (Cb : ℕ),
      G1Spec g1 fib1 ∧ G4Spec g4 fib4 ∧
      ComputableInPolyTime g2p encCallSt (encOption GroupIso.Deg2.EvalQTMTInst.enc) ∧
      ComputableInPolyTime g5 encCallSt encTLoc ∧
      ComputableInPolyTime fib5 encFibIn encCallSt ∧
      ∀ R : TRoot, DeepOK R κ β C ⟨g1, fib1, g2p, g2s, g4, fib4, g5, fib5⟩ Cb := by
  obtain ⟨κ, β, C₁, h⟩ := deep_rest
  refine ⟨κ, β, C₁, fun C hC g2s hg2s => ?_⟩
  obtain ⟨g4, fib4, g2p, g5, fib5, Cb, h4, hp, h5, hf5, hok⟩ := h C hC g2s hg2s
  exact ⟨W4Deep.g1A, W4Deep.fib1A W4Deep.membA, g4, fib4, g2p, g5, fib5, Cb, W4Deep.g1_spec, h4,
    hp, h5, hf5, hok⟩

end GroupIso.ThreeTensor.W3Deep
