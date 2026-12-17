import GroupIso.ThreeTensor.TTI2.Deep.G7.ExitC

/-!
# Step G7: correctness of the local step

Step G7 of Algorithm `tensor:algorithm` (`tensor:group-reductions`) and the first sentences of the proof
of `tensor:affine-reduction` ("An ordinary input is passed on immediately.
The direct tests of Lemma `tensor:affine-direct-exits` give the stated answers when they apply."):

* `locSpec_transfer`: the specification `LocSpec` of an output at an equivalent comparison (the
  call with new `N`, translations and points, and the same transporter) is the specification at
  the call (the group, the argument spaces, the original spaces, the bookkeeping and the prime are
  unchanged);
* `g7With_spec`: the local step `g7With tred core` meets `LocSpec` at a call satisfying the
  invariant, if the tensor reductions `tred` meet it at every equivalent ordinary comparison
  (`OrdOK`) and `core` returns a correct outcome (`CoreOK7`) whenever the listed translations are
  not all zero and the direct test (ii) of `tensor:affine-direct-exits` fails;
* `g7With_out`: the output of Step G7 is the output of the tensor reductions at an equivalent
  ordinary comparison, or an output of `core` with at most `p^{6c}` candidate cosets (`G7Out`);
* `coreOK7_of_tcore`: an outcome of the remaining alternatives given as a complete answer or as
  at most `p^{6c}` candidate cosets of one subgroup with at most half the order on the original
  spaces (an outcome `W11DeepT.CoreOK` of the form of the tensor reductions: the restricted
  comparisons `(tensor:restricted-call)` with trivial fibres, `W11DeepT.locOf`) is a correct
  outcome.
-/

namespace GroupIso.W12G7

open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard)
open GroupIso.W9Deep (tInst zeroC)

variable {R : TRoot}

/-! ### Transfer from an equivalent comparison -/

/-- The quotient calls of a plan, read at two calls: the listed call, or the defaults. -/
theorem plQ_two (f g : CallSt) (pl : TPlan) (j : ℕ) :
    plQ g pl j = plQ f pl j ∨ (plQ g pl j = g ∧ plQ f pl j = f) := by
  by_cases hj : j < pl.2.length
  · exact Or.inl (GroupIso.W9Deep.plQ_transfer hj)
  · right
    simp only [plQ, List.getD_eq_default _ _ (Nat.le_of_not_lt hj), and_self]

/-- **The specification at an equivalent comparison is the specification at the call**: if `g'`
is the call `g` with new `N`, translations and points and has the transporter of `g`, an output
meeting `LocSpec` at `g'` meets it at `g`, for fibre builders that agree. -/
theorem locSpec_transfer {g g' : CallSt} (hpts : ∃ N c x y, g' = withPts g N c x y)
    (ht : tr g' R.m = tr g R.m) {fibA fibB : FibIn → CallSt}
    (hfib : ∀ j a gs, fibA (g', j, (a, gs)) = fibB (g, j, (a, gs))) {o : TLoc}
    (h : LocSpec R fibA g' o) : LocSpec R fibB g o := by
  obtain ⟨N, c, x, y, rfl⟩ := hpts
  set g' := withPts g N c x y with hg'
  have hgrp : grp g' R.m = grp g R.m := rfl
  obtain ⟨hc, hk, hs⟩ := h
  refine ⟨GroupIso.W9Deep.locCorrect_transfer hgrp ht hfib hc, ?_, ?_⟩
  · exact GroupIso.W9Deep.g5Keep_transfer (f := g) (g := g') (gA := fun _ => o) (gB := fun _ => o) rfl rfl hgrp ht
      rfl hfib hk
  · intro pl hpl
    obtain ⟨h1, h2⟩ := hs pl hpl
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · rcases plQ_two g g' pl j with e | ⟨e1, e2⟩
      · rw [← e]
        rcases h1 j hj with hsm | ⟨hd, hco, hcard⟩
        · exact Or.inl hsm
        · exact Or.inr ⟨hd, ⟨hco.len, hco.field, hco.dim, hco.le, hco.act⟩, hcard⟩
      · rw [e2]
        rcases h1 j hj with hsm | ⟨hd, hco, hcard⟩
        · rw [e1] at hsm; exact Or.inl hsm
        · rw [e1] at hd hco hcard
          exact Or.inr ⟨hd, ⟨hco.len, hco.field, hco.dim, hco.le, hco.act⟩, hcard⟩
    · rw [← hfib]
      refine h2 j hj a gs ?_
      rcases plQ_two g g' pl j with e | ⟨e1, e2⟩
      · rw [e]; exact hpost
      · rw [e1]; rw [e2] at hpost
        exact (GroupIso.W9Deep.postT_transfer hgrp ht _).2 hpost

/-- The specification depends on the fibre builder only through the fibres of the call. -/
theorem locSpec_congr {f : CallSt} {fibA fibB : FibIn → CallSt}
    (hfib : ∀ j a gs, fibA (f, j, (a, gs)) = fibB (f, j, (a, gs))) {o : TLoc}
    (h : LocSpec R fibA f o) : LocSpec R fibB f o :=
  locSpec_transfer ⟨f.1.N, f.1.c, f.1.x, f.1.y, rfl⟩ rfl hfib h

/-! ### The local step -/

variable {tred : CallSt → TLoc} {core : CallSt → Option CallSt × TLoc}
  {fibR fibC : FibIn → CallSt} {g : CallSt}

/-- The ordinary comparison passed to the tensor reductions is an equivalent ordinary
comparison, if `core` is correct. -/
theorem ordOf_ordOK (hg : TInv R g)
    (hcore : zeroC g.1 = false → exitC g = none → CoreOK7 R fibC g (core g)) {g' : CallSt}
    (he : ordOf core g = some g') : OrdOK R g g' := by
  unfold ordOf at he
  by_cases hz : zeroC g.1 = true
  · rw [ite_eq_left hz, Option.some.injEq] at he
    subst he
    exact self_ordOK hg hz
  · rw [ite_eq_right hz] at he
    have hz' : zeroC g.1 = false := by simpa using hz
    rcases hx : exitC g with _ | g''
    · rw [hx] at he
      exact (hcore hz' hx).ord g' he
    · rw [hx, Option.elim_some, Option.some.injEq] at he
      subst he
      exact exitC_ordOK hg hx

/-- When Step G7 passes no ordinary comparison on, the listed translations are not all zero, the
direct test (ii) fails, and `core` passes none on. -/
theorem ordOf_none (e : ordOf core g = none) :
    zeroC g.1 = false ∧ exitC g = none ∧ (core g).1 = none := by
  unfold ordOf at e
  have hz : zeroC g.1 = false := by
    by_contra h
    rw [ite_eq_left (by simpa using h)] at e
    simp at e
  rw [ite_eq_right (by simp [hz])] at e
  rcases hx : exitC g with _ | g''
  · rw [hx] at e
    exact ⟨hz, rfl, e⟩
  · rw [hx] at e; simp at e

/-- **Step G7 is correct** (`tensor:group-reductions`; `tensor:affine-reduction`): at a call
satisfying the invariant, if the tensor reductions meet `LocSpec` at every equivalent ordinary
comparison and `core` returns a correct outcome whenever the listed translations are not all zero
and the direct test (ii) of `tensor:affine-direct-exits` fails, then the output of
`g7With tred core` meets `LocSpec` for the fibre builder `fib7With fibR fibC core`: it is correct,
and the children of its plans keep the bookkeeping and the prime and make the progress of
`W3Deep.G5Shape`. -/
theorem g7With_spec (hg : TInv R g)
    (htred : ∀ g', OrdOK R g g' → LocSpec R fibR g' (tred g'))
    (hcore : zeroC g.1 = false → exitC g = none → CoreOK7 R fibC g (core g)) :
    LocSpec R (fib7With fibR fibC core) g (g7With tred core g) := by
  rcases e : ordOf core g with _ | g'
  · obtain ⟨hz, hx, hn⟩ := ordOf_none e
    have hg7 : g7With tred core g = (core g).2 := by simp [g7With, e]
    rw [hg7]
    refine locSpec_congr (fun j a gs => ?_) ((hcore hz hx).loc hn)
    simp [fib7With, e]
  · have hO := ordOf_ordOK hg hcore e
    have hg7 : g7With tred core g = tred g' := by simp [g7With, e]
    rw [hg7]
    exact locSpec_transfer hO.pts hO.tr_eq (fun j a gs => by simp [fib7With, e]) (htred g' hO)

/-- **The two kinds of output of Step G7** at the call `g` (`tensor:group-reductions`): either the output
of the tensor reductions `tred` at an equivalent ordinary comparison `g'` (an ordinary input, or
exit (c): "enter the tensor reductions with this input", which "gives no same-group,
same-dimension return to Step G1", `tensor:paying-repeated-choices-marked-images`), or an output of the remaining
alternatives whose plans have at most `p^{6c}` candidate cosets (`CountOut`, `tensor:affine-reduction`). -/
def G7Out (R : TRoot) (tred : CallSt → TLoc) (core : CallSt → Option CallSt × TLoc)
    (g : CallSt) : Prop :=
  (∃ g', ordOf core g = some g' ∧ OrdOK R g g' ∧ g7With tred core g = tred g') ∨
    (ordOf core g = none ∧ CountOut g (g7With tred core g))

/-- **The output of Step G7 is of one of the two kinds of `G7Out`**, if `core` returns a correct
outcome whenever the listed translations are not all zero and the direct test (ii) fails. -/
theorem g7With_out (hg : TInv R g)
    (hcore : zeroC g.1 = false → exitC g = none → CoreOK7 R fibC g (core g)) :
    G7Out R tred core g := by
  rcases e : ordOf core g with _ | g'
  · obtain ⟨hz, hx, hn⟩ := ordOf_none e
    have hg7 : g7With tred core g = (core g).2 := by simp [g7With, e]
    exact Or.inr ⟨e, hg7 ▸ (hcore hz hx).count hn⟩
  · exact Or.inl ⟨g', e, ordOf_ordOK hg hcore e, by simp [g7With, e]⟩

/-! ### Outcomes in the form of the tensor reductions -/

/-- **A complete answer or candidate cosets of one subgroup is a correct outcome** of the remaining
alternatives (`tensor:affine-reduction`: emptiness, a complete degree-2 answer, or a family of
comparisons `(tensor:restricted-call)` under proper subgroups): an outcome `t` meeting
`W11DeepT.CoreOK` (a complete answer that is the transporter, or cosets `u ⟨gs⟩` covering the
transporter with `|⟨gs⟩| ≤ |H|/2` on the original spaces), with at most `p^{6c}` cosets, gives
the correct outcome
`(none, W11DeepT.locOf g t)` with the trivial fibres `W11DeepT.fibT`. -/
theorem coreOK7_of_tcore (hg : TInv R g) (hi : Initialized g) {t : GroupIso.W11DeepT.TCore}
    (ht : GroupIso.W11DeepT.CoreOK R g t)
    (hc : t.1 = none → t.2.1.length ≤ pOf g ^ (6 * minDim g)) :
    CoreOK7 R GroupIso.W11DeepT.fibT g (none, GroupIso.W11DeepT.locOf g t) := by
  refine ⟨fun g' h => by simp at h, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := GroupIso.W11DeepT.locOf_spec
      (g := fun _ => GroupIso.W11DeepT.locOf g t) hg hi ht rfl
    exact ⟨h1, h2, h3⟩
  · intro pl hpl
    obtain ⟨a, us, gs⟩ := t
    cases a with
    | some a => simp [GroupIso.W11DeepT.locOf] at hpl
    | none =>
      simp only [GroupIso.W11DeepT.locOf, Option.elim_none, GroupIso.W11DeepT.locT] at hpl
      by_cases h0 : us.length = 0
      · simp [h0] at hpl
      · rw [ite_eq_right h0, Option.some.injEq] at hpl
        rw [← hpl]
        exact hc rfl

end GroupIso.W12G7
