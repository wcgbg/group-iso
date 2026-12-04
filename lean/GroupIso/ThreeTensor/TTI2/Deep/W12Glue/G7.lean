import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.G6.Trans
import GroupIso.ThreeTensor.TTI2.Deep.T.Main
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.Orig

/-!
# Step G7 and the tensor reductions: the local glue

The local part of Steps G7 and T0–T4 of Algorithm `tensor:algorithm`, with
the proved Step T1 (`W11DeepT.t1With`, `W11DeepT.t1_spec`) and the proved local step of the tensor
reductions (`W11DeepT.tStep`, `W11DeepT.tStep_spec`) plugged in.

**The shape of Step G7** (`tensor:algorithm`). Step G7 runs on the comparison `g = W9Deep.tCall C f`
produced by Step G6. It either ends in exit (a) (a complete answer) or exit (b) (recursive
comparisons), computed by `ex7 g` with fibre builder `fibx7`, or it obtains an ordinary comparison
`g'` (`tensor:G7`, exit (c)). For an ordinary input, `g' = g`. In both cases `ord7 g`
returns `some g'` with the same group and argument spaces, and the tensor reductions run on `g'`
(`W11DeepT.tStep core g'`).

* `SameFrame g g'`: `g'` is `g` with possibly other `N`, translations and points (the group, the
  listed modules, `P`, the budget and the bookkeeping are those of `g`). The structural predicates
  of the steps read only the frame (`irredArg_frame`, `largeCl_frame`, …).
* `g7Of ord7 ex7 core`, `fib7Of ord7 fibx7`: Step G7 with the tensor reductions, and its fibre
  builder; `coreOf t0 t1 t4`: the outcome of Steps T0–T4 from Step T0 with Steps T2 and T3
  (`t0`, which returns `none` when the tensor reductions continue at Step T1), Step T1 (`t1`) and
  Step T4 after Step T1 (`t4`). Polynomial time: `g7Of_polyTime`, `fib7Of_polyTime`,
  `coreOf_polyTime`.
* `ArgFactorAll R f`: the action on each argument is determined by the action on the original
  spaces (`tensor:state`); `W11DeepT.ArgFactor` is the case of the first argument.
* `TIn R C g`, `TSpec R t0 t4 g`: the input of the tensor reductions (an ordinary comparison
  satisfying the invariant whose arguments are irreducible, primitive, natural modules of large
  classical components of multiplicity one, and factor through the original spaces; `tensor:tensor-reductions`: "case (iii) of Proposition `tensor:group-reduction`"), and the specification of
  Steps T0, T2–T4 there.
* `coreOf_ok`: with Step T1 = `W11DeepT.t1With alg2` for an algorithm `alg2` of
  `transport:degree-two-evaluation`, the outcome of `coreOf` is correct (`W11DeepT.CoreOK`) on the
  input of the tensor reductions. The hypotheses `NoFixed` and `ArgFactor` of Step T1 come from the
  irreducibility of `A₁` with `dim A₁ ≥ 2` (`two_le_of_largeCl`: a large classical component does
  not act on a line) and from `ArgFactorAll`.
* `g7Of_ord`: when Step G7 obtains an ordinary comparison, the local output of `g7Of` at `g` is
  correct, its children keep the bookkeeping and the prime, make progress (`W3Deep.G5Shape`,
  unfolded) and carry the original spaces (`W12Glue.OrigKids`).
-/

namespace GroupIso.W12Glue

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL instM)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn encTLoc encFibIn plQ plR
  rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard origRep G5Keep)
open GroupIso.W11DeepT (TCore encTCore CoreOK tStep fibT Ordinary NoFixed ArgFactor contr
  t1With)
open GroupIso.MatrixGroup (GLin centralQuotCard)

/-! ### A large classical component does not act on a line -/

theorem end_one_comm {K : Type*} [CommRing K] (a b : (Fin 1 → K) →ₗ[K] (Fin 1 → K)) :
    a * b = b * a := by
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem glin_comm_of_eq_one {K : Type*} [CommRing K] {d : ℕ} (hd : d = 1)
    (a b : GLin K (Fin d → K)) : a * b = b * a := by
  subst hd
  ext1
  exact end_one_comm _ _

/-- In a commutative group every central quotient is trivial. -/
theorem centralQuotCard_le_one {G : Type*} [Group G] (hc : ∀ a b : G, a * b = b * a)
    (A N : Subgroup G) : centralQuotCard A N ≤ 1 := by
  classical
  unfold centralQuotCard
  split_ifs with h
  · have hQ : ∀ x y : A ⧸ N.subgroupOf A, x * y = y * x := by
      intro x y
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (hc a b)
    have htop : Subgroup.center (A ⧸ N.subgroupOf A) = ⊤ := by
      ext x
      simp only [Subgroup.mem_top, iff_true]
      exact Subgroup.mem_center_iff.2 fun y => hQ y x
    rw [htop]
    have : Subsingleton ((A ⧸ N.subgroupOf A) ⧸ (⊤ : Subgroup (A ⧸ N.subgroupOf A))) :=
      QuotientGroup.subsingleton_quotient_top
    rw [Nat.card_unique]
  · omega

/-- **An argument with a large classical component has dimension at least `2`**: on a line the
group `GL_1` is commutative, so `|S/Z(S)| = 1`. -/
theorem two_le_of_largeCl {R : TRoot} {C : ℕ} {f : CallSt} (hf : TInv R f) {k : ℕ}
    (hd : 0 < f.1.d k) (h : GroupIso.W11Deep.LargeCl C f k) : 2 ≤ f.1.d k := by
  by_contra hlt
  have h1 : f.1.d k = 1 := by omega
  obtain ⟨-, -, -, -, hbig⟩ := h
  have hle := lt_of_lt_of_le hbig (centralQuotCard_le_one
    (glin_comm_of_eq_one (K := ZMod (GroupIso.W5Deep.matK f.1 k).p)
      (d := (GroupIso.W5Deep.matK f.1 k).d) h1) _ _)
  have hp : 1 ≤ pOf f ^ (C * origDim f) := Nat.one_le_pow _ _ hf.ok.1.1.pos
  omega

/-! ### Comparisons with the same frame -/

/-- **The comparison `g'` has the frame of `g`**: it is `g` with possibly other `N`, translations
and points; the group, the listed modules and their matrices, the shape, `P`, the budget and the
bookkeeping are those of `g` (`tensor:G7`: "Keeping `H` and the argument spaces
unchanged"). -/
def SameFrame (g g' : CallSt) : Prop :=
  ∃ N c x y, g' = ({ g.1 with N := N, c := c, x := x, y := y }, g.2)

theorem sameFrame_tCall (C : ℕ) (f : CallSt) : SameFrame f (GroupIso.W9Deep.tCall C f) :=
  ⟨_, _, _, _, rfl⟩

theorem SameFrame.trans {g g' g'' : CallSt} (h : SameFrame g g') (h' : SameFrame g' g'') :
    SameFrame g g'' := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  obtain ⟨N', c', x', y', rfl⟩ := h'
  exact ⟨N', c', x', y', rfl⟩

section Frame

variable {g g' : CallSt} (h : SameFrame g g')
include h

theorem SameFrame.book : g'.2 = g.2 := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.pOf : pOf g' = pOf g := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.d (i : ℕ) : g'.1.d i = g.1.d i := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.field : g'.1.field = g.1.field := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.grp (m : ℕ) : grp g' m = grp g m := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.init (hi : Initialized g) : Initialized g' := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hi
theorem SameFrame.irr {k : ℕ} (hk : IrredArg g k) : IrredArg g' k := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hk
theorem SameFrame.prim {k : ℕ} (hk : PrimArg g k) : PrimArg g' k := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hk
theorem SameFrame.largeCl {C k : ℕ} (hk : GroupIso.W11Deep.LargeCl C g k) :
    GroupIso.W11Deep.LargeCl C g' k := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hk
theorem SameFrame.notPaper {C k : ℕ} (hk : ¬ GroupIso.W7Deep.G5Paper C g k) :
    ¬ GroupIso.W7Deep.G5Paper C g' k := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hk
theorem SameFrame.smaller (hs : SmallerNow g') : SmallerNow g := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hs
theorem SameFrame.imgCard (R : TRoot) (K : Subgroup (Equiv.Perm (Fin R.m))) :
    imgCard R g' K = imgCard R g K := by obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.origCard (R : TRoot) : origCard R g' = origCard R g := by
  obtain ⟨N, c, x, y, rfl⟩ := h; rfl
theorem SameFrame.carries {R : TRoot} {q : CallSt} (hq : CarriesOrig R g' q) :
    CarriesOrig R g q := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact ⟨hq.len, hq.field, hq.dim, hq.le, hq.act⟩

end Frame

/-- **The action on each argument is determined by the action on the original spaces**
(`tensor:state`: the group is a matrix group on the original spaces, and the arguments are
subquotients of them). `W11DeepT.ArgFactor` is the case `k = 0`. -/
def ArgFactorAll (R : TRoot) (f : CallSt) : Prop :=
  ∀ k < 3, ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ σ τ : grp f R.m,
    origRep R f σ = origRep R f τ → ρ k σ = ρ k τ

theorem argFactor_of_all {R : TRoot} {f : CallSt} (h : ArgFactorAll R f) : ArgFactor R f :=
  h 0 (by norm_num)

theorem SameFrame.argFactorAll {R : TRoot} {g g' : CallSt} (h : SameFrame g g')
    (hk : ArgFactorAll R g) : ArgFactorAll R g' := by
  obtain ⟨N, c, x, y, rfl⟩ := h; exact hk

/-! ### Step G7 with the tensor reductions -/

/-- **The outcome of Steps T0–T4** (`tensor:tensor-reductions`): Step T0 with Steps T2 and T3 (`t0`; `none`
when the tensor reductions continue at Step T1), then Step T1 (`t1`), then Step T4 (`t4`) when
Step T1 finds no high-rank contraction. -/
noncomputable def coreOf (t0 t1 : CallSt → Option TCore) (t4 : CallSt → TCore) (f : CallSt) :
    TCore :=
  (t0 f).elim ((t1 f).elim (t4 f) id) id

/-- **Step G7 with the tensor reductions** (`tensor:algorithm`) at the comparison `g` produced by
Step G6: the tensor reductions (`W11DeepT.tStep core`) on the ordinary comparison `g'` if Step G7
obtains one (`ord7 g = some g'`), otherwise exit (a) or (b) of Step G7 (`ex7 g`). -/
noncomputable def g7Of (ord7 : CallSt → Option CallSt) (ex7 : CallSt → TLoc)
    (core : CallSt → TCore) (g : CallSt) : TLoc :=
  (ord7 g).elim (ex7 g) (tStep core)

/-- The fibre builder of `g7Of`: the trivial fibres of the tensor reductions (with the frame of
the ordinary comparison), or that of exit (b) of Step G7. -/
noncomputable def fib7Of (ord7 : CallSt → Option CallSt) (fibx7 : FibIn → CallSt) (x : FibIn) :
    CallSt :=
  (ord7 x.1).elim (fibx7 x) fun g' => fibT (g', x.2)

theorem coreOf_polyTime {t0 t1 : CallSt → Option TCore} {t4 : CallSt → TCore}
    (h0 : ComputableInPolyTime t0 encCallSt (encOption encTCore))
    (h1 : ComputableInPolyTime t1 encCallSt (encOption encTCore))
    (h4 : ComputableInPolyTime t4 encCallSt encTCore) :
    ComputableInPolyTime (coreOf t0 t1 t4) encCallSt encTCore := by
  have h14 : ComputableInPolyTime (fun f => (t1 f).elim (t4 f) id) encCallSt encTCore :=
    optionElimWithInput (encB := encTCore) (body := fun _ o => o) h1 h4 (snd _ _)
  exact optionElimWithInput (encB := encTCore) (body := fun _ o => o) h0 h14 (snd _ _)

theorem g7Of_polyTime {ord7 : CallSt → Option CallSt} {ex7 : CallSt → TLoc}
    {core : CallSt → TCore} (ho : ComputableInPolyTime ord7 encCallSt (encOption encCallSt))
    (he : ComputableInPolyTime ex7 encCallSt encTLoc)
    (hc : ComputableInPolyTime core encCallSt encTCore) :
    ComputableInPolyTime (g7Of ord7 ex7 core) encCallSt encTLoc := by
  have ht : ComputableInPolyTime (fun p : CallSt × CallSt => tStep core p.2)
      (encPair encCallSt encCallSt) encTLoc :=
    (GroupIso.W11DeepT.tStep_polyTime hc).comp (g := fun p : CallSt × CallSt => p.2) (snd _ _)
  have h := optionElimWithInput (encB := encCallSt) (value := ord7) (fallback := ex7)
    (body := fun _ g' => tStep core g') ho he ht
  exact h

theorem fib7Of_polyTime {ord7 : CallSt → Option CallSt} {fibx7 : FibIn → CallSt}
    (ho : ComputableInPolyTime ord7 encCallSt (encOption encCallSt))
    (hf : ComputableInPolyTime fibx7 encFibIn encCallSt) :
    ComputableInPolyTime (fib7Of ord7 fibx7) encFibIn encCallSt := by
  have hv : ComputableInPolyTime (fun x : FibIn => ord7 x.1) encFibIn (encOption encCallSt) :=
    ho.comp (g := fun x : FibIn => x.1) (fst _ _)
  have hb : ComputableInPolyTime (fun p : FibIn × CallSt => fibT (p.2, p.1.2))
      (encPair encFibIn encCallSt) encCallSt :=
    GroupIso.W11DeepT.fibT_polyTime.comp (g := fun p : FibIn × CallSt => (p.2, p.1.2))
      ((snd _ _).prod ((snd _ _).comp (g := fun p : FibIn × CallSt => p.1) (fst _ _)))
  have h := optionElimWithInput (encB := encCallSt) (value := fun x : FibIn => ord7 x.1)
    (fallback := fibx7) (body := fun x g' => fibT (g', x.2)) hv hf hb
  exact h

/-! ### The tensor reductions on their input -/

/-- **The input of the tensor reductions** (`tensor:tensor-reductions`: "The current input is ordinary by
Step G7 and satisfies case (iii) of Proposition `tensor:group-reduction`"), for the threshold
constant `C`: an initialized ordinary comparison satisfying the invariant, with nonzero arguments
that are irreducible, without permuted decomposition, natural modules of large classical
components (`W11Deep.G2Exit`) of multiplicity one (`¬ W7Deep.G5Paper`), on which the group acts
through its action on the original spaces (`ArgFactorAll`). -/
structure TIn (R : TRoot) (C : ℕ) (g : CallSt) : Prop where
  tinv : TInv R g
  init : Initialized g
  ord : Ordinary g
  pos : ∀ k < 3, 0 < g.1.d k
  irr : ∀ k < 3, IrredArg g k
  prim : ∀ k < 3, PrimArg g k
  exit : GroupIso.W11Deep.G2Exit C g
  np : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C g k
  fac : ArgFactorAll R g

/-- **The specification of Steps T0, T2, T3 and T4** at the comparison `g` (`tensor:tensor-reductions`,
`tensor:tensor-reduction`, proof of `tensor:tensor-details`), for an outcome function `t0` of Step T0 with
Steps T2 and T3, and an outcome function `t4` of Step T4 after Step T1: when both tensors are
nonzero,

* an outcome `t0 g = some o` is correct (`W11DeepT.CoreOK`): the actions on `A₂` and `A₃^*` have
  the same type and Steps T2–T3 (with Step T4 after Step T3(c)) end in rejection, a complete answer
  or candidate cosets of a subgroup of at most half the order;
* if `t0 g = none` (the tensor reductions continue at Step T1) and every contraction `C_v(T)`,
  `C_v(T')`, `v ∈ A₁`, has rank below `dim A₁ / 64` (the outcome of Step T1 that continues at Step
  T4, `tensor:T1`), the outcome `t4 g` of Step T4 is correct.

Step T0 first permutes the arguments so that `dim A₁` is the minimum (`tensor:T0`,
`W13T.reord`). `W13T.t0Route` returns `none` only when position `0` already has the minimum
dimension, which lets `W13T.tSpec_route` use the rank bound for Step T4. -/
def TSpec (R : TRoot) (t0 : CallSt → Option TCore) (t4 : CallSt → TCore) (g : CallSt) : Prop :=
  decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
    (∀ o, t0 g = some o → CoreOK R g o) ∧
    (t0 g = none → (∀ a : Fin (g.1.d 0) → ZMod (pOf g),
      64 * (contr g.1.d a (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x)).rank <
        g.1.d 0 ∧
      64 * (contr g.1.d a (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.y)).rank <
        g.1.d 0) → CoreOK R g (t4 g))

/-- **The outcome of Steps T0–T4 is correct** on the input of the tensor reductions, with the proved
Step T1 (`W11DeepT.t1With alg2`, `W11DeepT.t1_spec`) for an algorithm `alg2` of
`transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`). -/
theorem coreOf_ok {R : TRoot} {C C₀ : ℕ} {alg2 : GroupIso.Deg2.EvalQTMTInst → TransOut}
    (halg : ∀ J : GroupIso.Deg2.EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {t0 : CallSt → Option TCore} {t4 : CallSt → TCore} {g : CallSt} (hT : TIn R C g)
    (hs : TSpec R t0 t4 g) :
    decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      CoreOK R g (coreOf t0 (t1With alg2) t4 g) := by
  intro hx hy
  obtain ⟨hs0, hs4⟩ := hs hx hy
  have : Fact (pOf g).Prime := ⟨hT.tinv.ok.1.1⟩
  have hnf : NoFixed g := GroupIso.W11DeepT.noFixed_of_irred (hT.irr 0 (by norm_num))
    (two_le_of_largeCl hT.tinv (hT.pos 0 (by norm_num)) (hT.exit 0 (by norm_num)))
  have h1 := GroupIso.W11DeepT.t1_spec C₀ halg hT.tinv hT.ord (hT.pos 0 (by norm_num)) hnf
    (argFactor_of_all hT.fac)
  unfold coreOf
  rcases e0 : t0 g with _ | o
  · rcases e1 : t1With alg2 g with _ | o'
    · exact hs4 e0 (h1.2 e1)
    · exact h1.1 o' e1
  · exact hs0 o e0

/-- **The children of the tensor reductions carry the original spaces**: the restricted
comparisons `W11DeepT.qT` list them (with the bookkeeping of the call), and the fibres have
`N = 0`. -/
theorem tStep_origKids {R : TRoot} {core : CallSt → TCore} {g : CallSt} (hg : TInv R g)
    (hcore : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      CoreOK R g (core g)) :
    OrigKids R (tStep core) fibT g := by
  intro pl hpl
  rcases e : GroupIso.W11DeepT.zeroT g with _ | a
  swap
  · simp [tStep, e] at hpl
  obtain ⟨hx, hy⟩ := GroupIso.W11DeepT.zeroT_none hg e
  have ho := hcore hx hy
  simp only [tStep, e, Option.elim_none, GroupIso.W11DeepT.locOf] at hpl
  rcases e1 : (core g).1 with _ | a
  swap
  · simp [e1] at hpl
  simp only [e1, Option.elim_none] at hpl
  have hc := ho.cover e1
  by_cases h0 : (core g).2.1.length = 0
  · rw [GroupIso.W11DeepT.locT_nil h0] at hpl; simp at hpl
  rw [GroupIso.W11DeepT.locT_cons h0] at hpl
  simp only [Option.some.injEq] at hpl
  subst hpl
  refine ⟨fun j hj => ?_, fun j hj a gs _ => Or.inl (GroupIso.W11DeepT.zeroN_fibT _)⟩
  have hj' : j < (core g).2.1.length := by simpa [GroupIso.W11DeepT.planT] using hj
  rw [(GroupIso.W11DeepT.planT_getD hj').1]
  exact ⟨GroupIso.W11DeepT.carries_qT hg hc (GroupIso.W11DeepT.getD_mem hj'), rfl⟩

/-- **Step G7 with the tensor reductions, when Step G7 obtains an ordinary comparison**: if
`ord7 g = some g'` with `g'` an initialized ordinary comparison satisfying the invariant, with the
frame and the transporter of `g`, and the outcome of `core` at `g'` is correct when both tensors
are nonzero, then the local output of `g7Of ord7 ex7 core` at `g` is correct, its children keep
the bookkeeping and the prime (`W3Deep.G5Keep`), make the progress of `W3Deep.G5Shape`
(unfolded) and carry the original spaces of `g` (`OrigKids`). -/
theorem g7Of_ord {R : TRoot} {ord7 : CallSt → Option CallSt} {ex7 : CallSt → TLoc}
    {fibx7 : FibIn → CallSt} {core : CallSt → TCore} {g g' : CallSt} (ho : ord7 g = some g')
    (hfr : SameFrame g g') (hg' : TInv R g') (hi : Initialized g') (hord : Ordinary g')
    (htr : tr g' R.m = tr g R.m)
    (hcore : decVec (decFp (pOf g')) g'.1.D g'.1.x ≠ 0 →
      decVec (decFp (pOf g')) g'.1.D g'.1.y ≠ 0 → CoreOK R g' (core g')) :
    LocCorrect R (TInv R) (fib7Of ord7 fibx7) g (g7Of ord7 ex7 core g) ∧
    G5Keep R (g7Of ord7 ex7 core) (fib7Of ord7 fibx7) g ∧
    (∀ pl, (g7Of ord7 ex7 core g).1 = some pl →
      (∀ j < pl.1.length, SmallerNow (plQ g pl j) ∨
        ((∀ i < 3, (plQ g pl j).1.d i ≤ g.1.d i) ∧ CarriesOrig R g (plQ g pl j) ∧
          2 * imgCard R g (grp (plQ g pl j) R.m) ≤ origCard R g)) ∧
      ∀ j < pl.1.length, ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
        SmallerNow (fib7Of ord7 fibx7 (g, j, (a, gs))) ∨
          ZeroN (fib7Of ord7 fibx7 (g, j, (a, gs)))) ∧
    OrigKids R (g7Of ord7 ex7 core) (fib7Of ord7 fibx7) g := by
  have hgo : g7Of ord7 ex7 core g = tStep core g' := by simp [g7Of, ho]
  have hfib : ∀ j a gs, fibT (g', j, (a, gs)) = fib7Of ord7 fibx7 (g, j, (a, gs)) :=
    fun j a gs => by simp [fib7Of, ho]
  have hgrp := hfr.grp R.m
  obtain ⟨hc, hk, hs⟩ := GroupIso.W11DeepT.tStep_spec (core := core) hg' hi hord hcore
  have hok := tStep_origKids (core := core) hg' hcore
  have hq : ∀ pl, (tStep core g').1 = some pl → ∀ j < pl.1.length, plQ g' pl j = plQ g pl j :=
    fun pl hpl j hj => GroupIso.W9Deep.plQ_transfer (by rw [(hc.2 pl hpl).len]; exact hj)
  rw [hgo]
  refine ⟨GroupIso.W9Deep.locCorrect_transfer hgrp htr hfib hc,
    GroupIso.W9Deep.g5Keep_transfer hfr.book hfr.pOf hgrp htr hgo hfib hk,
    fun pl hpl => ?_, fun pl hpl => ?_⟩
  · obtain ⟨h1, h2⟩ := hs pl hpl
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · rw [← hq pl hpl j hj]
      rcases h1 j hj with hsm | ⟨hd, hco, hcard⟩
      · exact Or.inl hsm
      · refine Or.inr ⟨fun i hi3 => (hd i hi3).trans (hfr.d i).le, hfr.carries hco, ?_⟩
        rw [← hfr.imgCard, ← hfr.origCard]; exact hcard
    · rw [← hfib]
      exact h2 j hj a gs (by rw [hq pl hpl j hj]; exact hpost)
  · rw [hgo] at hpl
    obtain ⟨h1, h2⟩ := hok pl hpl
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · rw [← hq pl hpl j hj]
      exact ⟨hfr.carries (h1 j hj).1, (h1 j hj).2.trans hfr.book⟩
    · rw [← hfib]
      rcases h2 j hj a gs (by rw [hq pl hpl j hj]; exact hpost) with h0 | ⟨hco, hb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hfr.carries hco, hb.trans hfr.book⟩

end GroupIso.W12Glue
