import GroupIso.ThreeTensor.TTI2.Deep.G7.Spec
import GroupIso.ThreeTensor.TTI2.Deep.G7.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.G7.MarkPoly
import GroupIso.Deg2.Ctrl.Main

/-!
# Step G7 of Algorithm `tensor:algorithm`

`tensor:group-reductions` (Step G7), with `tensor:affine-direct-exits` (label `tensor:affine-direct-exits`, statement and proof of `tensor:G7-proof`), `tensor:affine-parameter-separation` (label `tensor:affine-parameter-separation`, `tensor:G7-proof`),
`tensor:affine-reduction` (label `tensor:affine-reduction`, statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`) and the tensor
reductions entered from Step G7 (`tensor:tensor-reductions`).

The files of `TTI2/Deep/G7/` construct the local step of Step G7 on the comparison produced by
Step G6 (`W9Deep.tCall C f`) from the tensor reductions `tred` and an algorithm `core` for the
remaining alternatives of `tensor:affine-reduction` (`TTI2/Deep/G7/Defs.lean`: `g7With`,
`fib7With`), and prove:

* the ordinary test and the direct test (ii) of `tensor:affine-direct-exits` (proof of `tensor:affine-direct-exits`): the comparison passed to the tensor reductions is an equivalent
  ordinary comparison under the same group (`OrdOK`; `self_ordOK`, `exitC_ordOK`, `ExitC.lean`);
* the transfer of the output of the tensor reductions from that comparison to the call, and the
  correctness of the local step (`locSpec_transfer`, `g7With_spec`, `Spec.lean`); the output is
  either that of the tensor reductions at an equivalent ordinary comparison or an output of `core`
  with at most `p^{6c}` candidate cosets (`g7With_out`, `G7Out`); outcomes in the form of the
  tensor reductions (complete answers, or at most `p^{6c}` candidate cosets of one subgroup with
  at most half the order on the original spaces) are correct outcomes of `core`
  (`coreOK7_of_tcore`);
* polynomial time (`g7With_polyTime`, `fib7With_polyTime`, `PolyTime.lean`).

This file states the input condition of Step G7 used here (`G7Hyp`), the remaining alternatives
(`g7_core`) and the assembled statement (`g7_exists`). `g7_core` is proved with the candidate
cosets of one marked vector (`TTI2/Deep/G7/MarkSplit.lean`, `coreOK7_core1`), not with the case
analysis of `tensor:affine-reduction`: its statement asks only for a correct local outcome with at
most `p^{6c}` cosets, and this family is one (see the docstring of `g7_core`).

## Interface

For the coordinator's glue (`W3Deep.g7_steps`, `TTI2/Deep/Steps.lean`): with `C ≥ C₁` of
`g7_exists`, `core`, `fibC` from it, and the tensor reductions `tred`, `fibR` (Steps T0–T4,
`TTI2/Deep/T/`), take `g7 := g7With tred core` and `fib7 := fib7With fibR fibC core`. Then on
every call `f` satisfying `G7Hyp R C f`:

* `LocSpec R fib7 (tCall C f) (g7 (tCall C f))` holds as soon as `tred` meets `LocSpec` at every
  comparison `g'` with `OrdOK R (tCall C f) g'`; its three components are the conclusions of
  `G7OK.correct`, `G7OK.keep` and `G7OK.shape` (`KeepOut R fib7 g (g7 g)` and
  `ShapeOut R fib7 g (g7 g)` unfold to `W3Deep.G5Keep R g7 fib7 g` and
  `W3Deep.G5Shape R g7 fib7 g`). At such a `g'` the group, the argument spaces, the original
  spaces and the bookkeeping are those of `f` (`ordOK_book`, `ordOK_irred`, `ordOK_argFactor3`,
  ...; any predicate reading only these transfers by
  `obtain ⟨N, c, x, y, rfl⟩ := h.pts; exact Iff.rfl`, e.g. `W11DeepT.NoFixed` and
  `W11DeepT.ArgFactor`), so the hypotheses of the tensor reductions (`W11DeepT.tStep_spec`:
  invariant, initialized, ordinary; and those of its outcomes) transfer from `f`;
* `G7Out R tred core (tCall C f)`: the output is that of `tred` at such a `g'` (no list of Step G7
  itself), or has at most `p^{6c}` candidate cosets.

The run dispatcher uses the paper's alternatives in `W14G7P.g7_alt_paper`. The induction
`W3Deep.reach_inv_ker` gives the kernel invariant at every reached call.
`W13Glue.kerI_argFactorAll` and `W13Glue.kerI_transFactor` derive the argument and translation
factorizations from it. `W3Deep.g7_run_facts` assembles the run conditions and the path bounds of
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`). The one-mark core here supplies the local
specification `G7Out`.

-/

namespace GroupIso.W12G7

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot TLoc encTLoc FibIn encFibIn)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (origRep)
open GroupIso.W9Deep (tCall zeroC)

/-! ### The input condition -/

/-- **The actions on the three arguments are determined by the action on the original spaces**
(`tensor:state`: the group is a matrix group on the original spaces, and the arguments are
subquotients of them with the induced action); the three-argument form of `W11DeepT.ArgFactor`. -/
def ArgFactor3 (R : TRoot) (f : CallSt) : Prop :=
  ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ σ τ : grp f R.m,
    origRep R f σ = origRep R f τ → ∀ k < 3, ρ k σ = ρ k τ

/-- **The translations are determined by the action on the original spaces** (`tensor:state`:
the group is a matrix group on the original spaces, and the translations of a call are induced
from its data by the element of `H` acting there): two elements of `H` acting alike on the
original spaces have the same translation modulo `P`, for every lift `ĉ` of the listed
translations. The translation counterpart of `ArgFactor3`; it is what makes the source
stabilizer `K = Stab_{H,β}(s(x))` of `tensor:affine-parameter-separation` (an affine stabilizer, `β_h = σ_h + η_h`, `tensor:G7-proof`) a preimage of a subgroup of the image of `H` on the
original spaces, so that `K < H` has at most half the order there. -/
def TransFactor (R : TRoot) (f : CallSt) : Prop :=
  ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ →
    ∀ ch, (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch →
      ∀ σ τ : grp f R.m, origRep R f σ = origRep R f τ →
        ch σ - ch τ ∈ (instM f R.m).Psp (decFp (pOf f))

/-- **The calls on which Step G7 runs**, for the threshold constant `C` (`tensor:G7`, and
the hypotheses of `tensor:affine-reduction`: "every recursive input reaching Step
G7"): the call `f` before Step G6 satisfies the invariant, is initialized, has `N ≠ 0`, irreducible
arguments without permuted decomposition (Steps G1 and G4 do not split), fails the reset test of
Step G3, Step G5 does not apply (`W6Deep.g5A`, and no argument meets the paper's condition
`W7Deep.G5Paper`: multiplicity one), all three arguments have a large classical component (the exit
of Step G2, `W11Deep.G2Exit`, `tensor:degree-two-exit`), the input condition of Step G7 holds
(`W10Deep.G7Input`, `tensor:G7`: `J(Z)` is `H`-invariant and every translation `c_h` of
`W9Deep.tCall C f` lies in `J(Z)`), and the actions on the arguments and the translations are
determined by the action on the original spaces (`ArgFactor3`, `TransFactor`).

These are the hypotheses of `W3Deep.G7OK.correct` (`TInv`, the conjuncts of `W3Deep.G5Stage`
other than `A.g2p f = none`, `g5A C f = none`, `¬ G5Paper`, `G2Exit`, `G7Input`) without
`Reach` and without `A.g2p f = none` (both dropped, which only weakens them), plus `ArgFactor3`
and `TransFactor`. The last two are not among the hypotheses of `G7OK`: in the paper they hold
because `H ≤ Γ` is a matrix group on the original spaces (`tensor:state`). Lean derives them
on run calls from `W3Deep.reach_inv_ker`, `W13Glue.kerI_argFactorAll` and
`W13Glue.kerI_transFactor`. Both are stated at
the call `f` before Step G6; they pass to the comparison `W9Deep.tCall C f` on which `g7_core`
works (`argFactor3_tCall`, and `transFactor_tCall` for the translations `c_h + b - ρ_h(b)`). -/
structure G7Hyp (R : TRoot) (C : ℕ) (f : CallSt) : Prop where
  inv : TInv R f
  init : Initialized f
  nz : ¬ ZeroN f
  irr : ∀ k < 3, IrredArg f k
  prim : ∀ k < 3, PrimArg f k
  noReset : ¬ SmallerNow f
  g5 : GroupIso.W6Deep.g5A C f = none
  paper : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k
  exit2 : GroupIso.W11Deep.G2Exit C f
  input : GroupIso.W10Deep.G7Input C f
  args : ArgFactor3 R f
  trans : TransFactor R f

/-! ### An equivalent ordinary comparison has the structure of the call -/

section Ord

variable {R : TRoot} {g g' : CallSt}

theorem ordOK_book (h : OrdOK R g g') : g'.2 = g.2 := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; rfl

theorem ordOK_pOf (h : OrdOK R g g') : pOf g' = pOf g := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; rfl

theorem ordOK_grp (h : OrdOK R g g') (m : ℕ) : grp g' m = grp g m := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; rfl

theorem ordOK_d (h : OrdOK R g g') (i : ℕ) : g'.1.d i = g.1.d i := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; rfl

theorem ordOK_init (h : OrdOK R g g') : Initialized g' ↔ Initialized g := by
  rw [Initialized, Initialized, ordOK_book h]

theorem ordOK_irred (h : OrdOK R g g') (k : ℕ) : IrredArg g' k ↔ IrredArg g k := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; exact Iff.rfl

theorem ordOK_argFactor3 (h : OrdOK R g g') : ArgFactor3 R g' ↔ ArgFactor3 R g := by
  obtain ⟨N, c, x, y, rfl⟩ := h.pts; exact Iff.rfl

/-- The comparison after Step G6 has the structure of the call. -/
theorem argFactor3_tCall {C : ℕ} {f : CallSt} : ArgFactor3 R (tCall C f) ↔ ArgFactor3 R f :=
  Iff.rfl

theorem irred_tCall {C : ℕ} {f : CallSt} (k : ℕ) : IrredArg (tCall C f) k ↔ IrredArg f k :=
  Iff.rfl

end Ord

/-! ### The translation condition after Step G6 -/

section Trans

open GroupIso.W9Deep (tInst bVec cocycleOK_tInst tInst_valid Psp_tInst)
open GroupIso.Deg2.Alg (cocycle_unique rep_unique)
open GroupIso.ThreeTensor.TTI (IsRoot callOK_valid callOK_prime)
open GroupIso.ThreeTensor.W3Deep (origRep_apply)

/-- **The translation lifts of the translated comparison of Step G6 factor as those of the call**:
for a valid instance with `P = 0` and a change of origin `b`, the lift `ĉ^b` of the translated
comparison `W9Deep.tInst I b` (translations `c_h + b - ρ_h(b)`, `tensor:G6`) takes equal
values at `σ`, `τ` if every lift of the call does and `ρ_σ = ρ_τ` on `Z`. -/
theorem tInst_cocycle_eq {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hv : I.ValidOver (decFp p) 3)
    (hp : I.field.p = p) (hP : I.P = []) (hdeg : I.field.deg = 1) (b : FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {ch : I.H → Fin I.D → ZMod p} (hch : (tInst I b).CocycleOK (decFp p) ρ ch) (σ τ : I.H)
    (h0 : ∀ ch0, I.CocycleOK (decFp p) ρ ch0 → ch0 σ - ch0 τ ∈ I.Psp (decFp p))
    (hL : I.L ρ σ = I.L ρ τ) : ch σ = ch τ := by
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ hρ
  have hch1 := cocycleOK_tInst hv hp hρ hch0 hP b
  have hvb := tInst_valid hv hp hP hdeg b
  have hPb := Psp_tInst (p := p) hP b
  have hPI : I.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  have e1 := cocycle_unique hvb hp hρ hch hch1 σ
  have e2 := cocycle_unique hvb hp hρ hch hch1 τ
  have e0 := h0 ch0 hch0
  rw [hPb, Submodule.mem_bot] at e1 e2
  rw [hPI, Submodule.mem_bot] at e0
  have e1' : ch σ = ch0 σ + decVec (decFp p) I.D b - (I.L ρ σ).mulVec (decVec (decFp p) I.D b) :=
    sub_eq_zero.mp e1
  have e2' : ch τ = ch0 τ + decVec (decFp p) I.D b - (I.L ρ τ).mulVec (decVec (decFp p) I.D b) :=
    sub_eq_zero.mp e2
  rw [e1', e2', sub_eq_zero.mp e0, hL]

/-- **`TransFactor` passes to the comparison after Step G6**: if the actions on the arguments and
the translations of the call `f` are determined by the action on the original spaces
(`ArgFactor3`, `TransFactor`), then so are the translations of `W9Deep.tCall C f` (translations
`c_h + b - ρ_h(b)`, `(tensor:origin-update)`, `tensor:G6`; `ρ_h` on
`Z = V_0 ⊗ V_1 ⊗ V_2` is determined by `ρ_0, ρ_1, ρ_2`). -/
theorem transFactor_tCall {R : TRoot} {f : CallSt} (hf : TInv R f) (ha : ArgFactor3 R f)
    (ht : TransFactor R f) (C : ℕ) : TransFactor R (tCall C f) := by
  have hv := callOK_valid hf.ok
  have hP := hf.P_nil
  have hs := hf.shape
  have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
  have : Fact (pOf f).Prime := callOK_prime hf.ok
  have hm := hf.ok.2
  intro ρ hρ ch hch σ τ hστ
  obtain ⟨⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  dsimp only at hm
  subst hm
  set I := instM (⟨fl, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m with hI
  have hL : I.L ρ σ = I.L ρ τ := by
    show shapeMat _ _ _ shape = shapeMat _ _ _ shape
    dsimp only at hs
    subst hs
    exact GroupIso.W4Deep.shapeMat_root_congr _ _ fun i hi => ha ρ hρ σ τ hστ i hi
  have e := tInst_cocycle_eq (I := I) hv rfl hP hdeg (bVec C _) hρ hch σ τ
    (fun ch0 hch0 => ht ρ hρ ch0 hch0 σ τ hστ) hL
  rw [e, sub_self]
  exact Submodule.zero_mem _

/-! ### The input conditions at an initial call -/

/-- **`ArgFactor3` holds at an initial call** (`TTI.IsRoot`): there the three arguments are the
original spaces. -/
theorem argFactor3_of_isRoot {R : TRoot} {f : CallSt} (hf : IsRoot R f) :
    ArgFactor3 R f := by
  intro ρ hρ σ τ hστ k hk
  have h : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ := ⟨ρ, hρ⟩
  have hc : Classical.choose h = ρ := rep_unique (Classical.choose_spec h) hρ
  have e := congrFun hστ ⟨k, hk⟩
  rw [origRep_apply h, origRep_apply h, hc] at e
  have ho : origIdx f k = k := by simp [origIdx, hf.dims]
  simp only at e
  rw [ho] at e
  exact e

/-- **`TransFactor` holds at an initial call** (`TTI.IsRoot`): there the listed translations vanish
and `P = 0`, so every translation lift vanishes. -/
theorem transFactor_of_isRoot {R : TRoot} {f : CallSt} (hf : IsRoot R f) :
    TransFactor R f := by
  intro ρ hρ ch hch (σ : (instM f R.m).H) (τ : (instM f R.m).H) _
  have hv := callOK_valid (R := R) ⟨hf.valid, hf.m_eq⟩
  have : Fact (pOf f).Prime := ⟨hf.valid.1⟩
  have h0 : (instM f R.m).CocycleOK (decFp (pOf f)) ρ 0 := by
    refine ⟨fun _ => Submodule.zero_mem _, fun g h => by simp, fun j hj σ' hσ' => ?_⟩
    have hz : decVec (decFp (pOf f)) (instM f R.m).D ((instM f R.m).c.getD j []) = 0 := by
      by_cases hjc : j < (instM f R.m).c.length
      · rw [List.getD_eq_getElem _ _ hjc]
        exact hf.c_zero _ (List.getElem_mem hjc)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjc)]
        funext z; simp [decVec, decFp]
    rw [hz, sub_zero]; exact Submodule.zero_mem _
  have e1 := cocycle_unique hv rfl hρ hch h0 σ
  have e2 := cocycle_unique hv rfl hρ hch h0 τ
  simp only [Pi.zero_apply, sub_zero] at e1 e2
  exact Submodule.sub_mem _ e1 e2

end Trans

/-! ### The remaining alternatives -/

open GroupIso.W13G7 in
/-- **The candidate cosets of one marked vector are a correct outcome of the remaining
alternatives** (`tensor:affine-reduction`, with one mark): for an algorithm
`alg2` of `transport:degree-two-evaluation`, on every call `f` on which Step G7 runs, the outcome
`W13G7.core1 alg2` at `W9Deep.tCall C f` (the cosets `u_w H_v` of the stabilizer of a vector `v`
of an argument of least dimension moved by `H`, one for each image `w`, with trivial fibres) is a
correct outcome (`CoreOK7`). The mark exists because the argument is irreducible of dimension at
least `2` (a large classical component does not act on a line); `|H_v| ≤ |H|/2` on the original
spaces because the action on the arguments factors through them (`ArgFactor3`); there are at most
`p^c ≤ p^{6c}` cosets. -/
theorem coreOK7_core1 {C C₀ : ℕ} {alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut}
    (halg : ∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {R : TRoot} {f : CallSt} (hf : G7Hyp R C f) :
    CoreOK7 R GroupIso.W11DeepT.fibT (tCall C f) (GroupIso.W13G7.core1 alg2 (tCall C f)) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact (pOf (tCall C f)).Prime := ⟨hg.ok.1.1⟩
  have hk3 := kMin_lt (tCall C f).1
  set k := kMin (tCall C f).1 with hk
  have hd : 2 ≤ (tCall C f).1.d k :=
    two_le_of_largeCl hf.inv (pos_of_not_zeroN hf.inv hf.nz hk3) (hf.exit2 k hk3)
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨x, h, hx⟩ := exists_moved ((irred_tCall k).2 (hf.irr k hk3)) hd hρ
  have hs := find_movedB_isSome hg hρ hx
  have hfac : ∀ ρ, (instM (tCall C f) R.m).RepOK (decFp (pOf (tCall C f))) ρ →
      ∀ σ τ : grp (tCall C f) R.m, origRep R (tCall C f) σ = origRep R (tCall C f) τ →
        ρ k σ = ρ k τ :=
    fun ρ hρ σ τ he => (argFactor3_tCall.2 hf.args) ρ hρ σ τ he k hk3
  rw [core1_eq]
  refine coreOK7_of_tcore hg hf.init (cos1_ok C₀ halg hg hfac hs) fun _ => ?_
  refine (length_cos1 hg alg2).trans (Nat.pow_le_pow_right hg.ok.1.1.pos ?_)
  rw [← hk, d_kMin, minDim]
  omega

/-- **The remaining alternatives of Step G7** (`tensor:affine-reduction`,
proof of `tensor:affine-reduction`, after its first step `tensor:affine-reduction`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there are polynomial-time
algorithms `core`, `fibC` such that, for every root parameter `R` and every call `f` on which
Step G7 runs (`G7Hyp R C f`), on the comparison `g = W9Deep.tCall C f` produced by Step G6, if the
listed translations of `g` are not all zero (the input is not ordinary) and the linear system
`(ρ_s - I_Z) b = c_s` has no solution (the direct test (ii) fails), then `core g` is a correct
outcome (`CoreOK7`): either an ordinary comparison with the group, the argument spaces and the
transporter of `g` (exit (c)), or a local output meeting `LocSpec` for the fibre builder `fibC`:
emptiness, the complete answer (exit (a)), or a plan of comparisons `(tensor:restricted-call)` under proper subgroups of `H` with at most half the order on the
original spaces, keeping the bookkeeping and the prime, with trivial fibres (exit (b)); such a
plan has at most `p^{6c}` candidate cosets, `c` the least current argument dimension
(`CountOut`, `tensor:affine-reduction`).

**Proof.** Not by the case analysis of the paper (pairing patterns, tuples of marks, field
quotients, field-value maps and the parameter separation of
`tensor:affine-parameter-separation`, with the lemmas `tensor:G7-proof`), but by the first step of
its marked alternatives alone (`tensor:affine-reduction`): `core = W13G7.core1 alg2` takes a vector
`v` of an argument `V_k` of least dimension `c` moved by `H` and returns the cosets `u_w H_v` of
its stabilizer, one for each image `w ∈ H·v` (each mark transporter computed by an algorithm
`alg2` of `transport:degree-two-evaluation`), with the whole affine equation retained in each
coset (`(tensor:restricted-call)`) and trivial fibres (`W11DeepT.fibT`). The mark exists because
`V_k` is irreducible (`G7Hyp.irr`) of dimension at least `2` (a large classical component,
`G7Hyp.exit2`, does not act on a line); `H_v < H` has at most half the order on the original spaces
because the action on `V_k` factors through them (`G7Hyp.args`); there are at most `p^c ≤ p^{6c}`
cosets (`coreOK7_core1`). The hypotheses `zeroC … = false`, `exitC … = none`, `G7Hyp.input`,
`G7Hyp.trans` and the others are not used, and `C₁ = 0`.

**What this does not give.** The statement constrains the plans of `core` only locally
(correctness, keeping, progress, at most `p^{6c}` cosets), and the proof shows that this is weaker
than `tensor:affine-reduction`: there, the marked alternatives are used only when a source tuple
has no large field quotient, so that `tensor:g7-centralizer-progress` applies, and every
other exit produces at most one recursive coset (`tensor:affine-reduction`). The `core` above splits at
every visit of Step G7, so the paths through it do not satisfy the image budget of
`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), which also uses the decrease of the measure `ν`
along ordinary high-rank contractions (`tensor:g7-offdiagonal-progress`; `tensor:g7-image-budget`) and the finality of a tuple charge before a completion or a reset
(`tensor:g7-image-budget`). Hence neither `g7_core` nor `g7_exists` gives `W3Deep.G7OK.lists_init` or
`G7OK.lists_reset`. The dispatcher uses `W14G7P.g7_alt_paper` and the run bounds in
`W3Deep.g7_run_facts` for those fields. -/
theorem g7_core : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ (core : CallSt → Option CallSt × TLoc)
    (fibC : FibIn → CallSt),
    ComputableInPolyTime core encCallSt encCore ∧
    ComputableInPolyTime fibC encFibIn encCallSt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      CoreOK7 R fibC (tCall C f) (core (tCall C f)) := by
  obtain ⟨C₀, hC₀⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, halg2, hspec2⟩ := hC₀ C₀ le_rfl
  exact ⟨0, fun C _ => ⟨GroupIso.W13G7.core1 alg2, GroupIso.W11DeepT.fibT,
    GroupIso.W13G7.core1_polyTime halg2, GroupIso.W11DeepT.fibT_polyTime,
    fun R f hf _ _ => coreOK7_core1 hspec2 hf⟩⟩

/-! ### Step G7 -/

/-- **Step G7 of `tensor:algorithm`** (`tensor:group-reductions`; `tensor:affine-reduction`):
there is `C₁` such that for every threshold constant `C ≥ C₁` there are polynomial-time
algorithms `core`, `fibC` (the remaining alternatives) such that, for all polynomial-time tensor
reductions `tred`, `fibR` (Steps T0–T4, `tensor:tensor-reductions`), the local step
`g7With tred core` and its fibre builder `fib7With fibR fibC core` are polynomial-time, and on
every call `f` on which Step G7 runs (`G7Hyp R C f`), at the comparison `W9Deep.tCall C f`
produced by Step G6:

* the output of Step G7 is the output of `tred` at an equivalent ordinary comparison (`OrdOK`),
  or an output of the remaining alternatives whose plans have at most `p^{6c}` candidate cosets,
  `c` the least current argument dimension (`G7Out`; `tensor:affine-reduction`, `tensor:paying-repeated-choices-marked-images`);
* if the tensor reductions meet `LocSpec` at every ordinary comparison equivalent to
  `W9Deep.tCall C f`, then the output of Step G7 meets `LocSpec`: it is correct, the children of
  its plans keep the bookkeeping and the prime (`W3Deep.G5Keep`), and they make the progress of
  `W3Deep.G5Shape`.

Not covered (see the module docstring): `W3Deep.G7OK.kern`, and the path bounds
`G7OK.lists_init`, `G7OK.lists_reset` of `tensor:g7-image-budget`, which need more than the local
count of `G7Out`.

Proved from `g7With_spec`, `g7With_out` (the ordinary test, the direct test (ii) of
`tensor:affine-direct-exits` and the transfer from the ordinary comparison), the polynomial-time
certificates `g7With_polyTime`, `fib7With_polyTime`, and `g7_core` (proved by one marked vector,
which suffices for this local statement but not for the path bounds). -/
theorem g7_exists : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ (core : CallSt → Option CallSt × TLoc)
    (fibC : FibIn → CallSt),
    ComputableInPolyTime core encCallSt encCore ∧
    ComputableInPolyTime fibC encFibIn encCallSt ∧
    ∀ (tred : CallSt → TLoc) (fibR : FibIn → CallSt),
      ComputableInPolyTime tred encCallSt encTLoc →
      ComputableInPolyTime fibR encFibIn encCallSt →
      ComputableInPolyTime (g7With tred core) encCallSt encTLoc ∧
      ComputableInPolyTime (fib7With fibR fibC core) encFibIn encCallSt ∧
      ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
        G7Out R tred core (tCall C f) ∧
        ((∀ g', OrdOK R (tCall C f) g' → LocSpec R fibR g' (tred g')) →
          LocSpec R (fib7With fibR fibC core) (tCall C f) (g7With tred core (tCall C f))) := by
  obtain ⟨C₁, h⟩ := g7_core
  refine ⟨C₁, fun C hC => ?_⟩
  obtain ⟨core, fibC, hcore, hfibC, hspec⟩ := h C hC
  refine ⟨core, fibC, hcore, hfibC, fun tred fibR htred hfibR =>
    ⟨g7With_polyTime htred hcore, fib7With_polyTime hfibR hfibC hcore, fun R f hf =>
      ⟨g7With_out (fibC := fibC) (GroupIso.W9Deep.tinv_tCall hf.inv C) (hspec R f hf),
        fun hT => g7With_spec (GroupIso.W9Deep.tinv_tCall hf.inv C) hT (hspec R f hf)⟩⟩⟩

end GroupIso.W12G7
