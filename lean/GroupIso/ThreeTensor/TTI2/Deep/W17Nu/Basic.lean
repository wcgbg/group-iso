import GroupIso.ThreeTensor.TTI2.Deep.W15Glue.Local

/-!
# Elementary facts for the charges `W14Run.NuRun` along the runs

Elementary facts used in `TTI2/Deep/Steps.lean` to prove `W3Deep.g7_nu_run` (the charges
`W14Run.NuRun` of the candidate lists of Steps G6, G7 and T0–T4 along a segment; the path argument
of `tensor:g7-image-budget`):

* `segPath_leaf`: a path in a segment starting at a call without a plan stays at that call;
* `loc_none_of_zeroB`: an initialized call with `N = 0` has no plan (the answer `gH` for `N = 0`,
  `tensor:the-tensor-reductions`); with `fibT_zeroB` this applies to the trivial fibres `W11DeepT.fibT` of Steps G7
  and T0–T4, so no call with a list lies below a fibre of these steps in its segment;
* `nuSel_sameFrame`, `nu_sameFrame`, `minDim_sameFrame`: the measures `W14G7P.nuSel` and
  `W14Run.nu` and the least argument dimension depend only on the group, the arguments and the
  bookkeeping of a call, not on its tensors and translations (`W12Glue.SameFrame`: the
  translated comparison of Step G6 and the ordinary comparison of Step G7, `tensor:group-reductions`);
* `nuSel_plQ`: the children of a plan computed at a comparison with the frame of the call have the
  measure `nuSel` of the corresponding children of the call (`W12G7.plQ_two`).

Not a numbered environment.
-/

namespace GroupIso.W17Nu

open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (SegPath)

variable {R : TRoot}

/-- **A path in a segment from a call without a plan stays at that call.** -/
theorem segPath_leaf {A : Algs} {c g : CallSt} {π : ℕ} (hc : (A.loc c).1 = none)
    (hp : SegPath R A.loc A.fib c g π) : g = c := by
  induction hp with
  | start => rfl
  | quot _ hpl _ _ ih => subst ih; rw [hc] at hpl; cases hpl
  | fibre _ hpl _ _ _ ih => subst ih; rw [hc] at hpl; cases hpl

/-- **An initialized call with `N = 0` has no plan** (`tensor:the-tensor-reductions`: the answer `gH`). -/
theorem loc_none_of_zeroB (A : Algs) {c : CallSt} (hi : Initialized c) (hz : zeroB c = true) :
    (A.loc c).1 = none := by
  have hib : initB c = true := initB_iff.2 hi
  simp [Algs.loc, hib, hz, zeroLoc]

/-- The trivial fibres of the tensor reductions have `N = 0` as listed. -/
theorem fibT_zeroB (x : FibIn) : zeroB (GroupIso.W11DeepT.fibT x) = true := rfl

/-- The trivial fibres keep the bookkeeping of their parent. -/
theorem fibT_book (x : FibIn) : (GroupIso.W11DeepT.fibT x).2 = x.1.2 := rfl

/-- **`nuSel` depends only on the frame of a call.** -/
theorem nuSel_sameFrame (C : ℕ) {g g' : CallSt} (h : GroupIso.W12Glue.SameFrame g g') :
    GroupIso.W14G7P.nuSel C g' = GroupIso.W14G7P.nuSel C g := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  rfl

/-- **`ν` depends only on the frame of a call.** -/
theorem nu_sameFrame (C : ℕ) {g g' : CallSt} (h : GroupIso.W12Glue.SameFrame g g') :
    GroupIso.W14Run.nu C g' = GroupIso.W14Run.nu C g := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  rfl

/-- The least argument dimension depends only on the frame of a call. -/
theorem minDim_sameFrame {g g' : CallSt} (h : GroupIso.W12Glue.SameFrame g g') :
    GroupIso.W12G7.minDim g' = GroupIso.W12G7.minDim g := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  rfl

/-- The prime depends only on the frame of a call. -/
theorem pOf_sameFrame {g g' : CallSt} (h : GroupIso.W12Glue.SameFrame g g') :
    pOf g' = pOf g := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  rfl

/-- **The children of a plan computed at a comparison with the frame of the call** have the
measure `nuSel` of the corresponding children of the call (`plQ` falls back to the call itself
past the end of the list of children). -/
theorem nuSel_plQ (C : ℕ) {f g : CallSt} (h : GroupIso.W12Glue.SameFrame f g) (pl : TPlan)
    (j : ℕ) : GroupIso.W14G7P.nuSel C (plQ f pl j) = GroupIso.W14G7P.nuSel C (plQ g pl j) := by
  rcases GroupIso.W12G7.plQ_two g f pl j with e | ⟨e1, e2⟩
  · rw [e]
  · rw [e1, e2, nuSel_sameFrame C h]

end GroupIso.W17Nu
