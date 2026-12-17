import GroupIso.ThreeTensor.TTI2.Deep.Defs

/-!
# The calls of a run list their original spaces

`tensor:state`, `tensor:G1-proof`, `tensor:degree-two-exit`: in Algorithm `tensor:algorithm` the arguments
are the original spaces until one of them is replaced by a subquotient, and from then on the call
carries the original group representation, as the modules `3, 4, 5` (`TTI2.CarriesOrig`). The
exit property of Step G2 (`W11Deep.G2ExitOK`) needs the consequence `W11DeepG2.OrigListed`: the
stored original dimension `d₀` is at most twice the total dimension of the listed modules.

* `OrigInv f`: on an initialized call with `N ≠ 0`, `d₀ ≤ 2 Σ_i dim U_i(f)`, the dimensions of
  the modules carrying the original spaces (`origIdx`); on an uninitialized call with `N ≠ 0`, the
  call lists exactly its three arguments (an initial call, `TTI.IsRoot`).
* `origListed_of_origInv`: `OrigInv` gives `OrigListed` on the initialized calls with `N ≠ 0`.
* `origInv_root`, `origInv_initChild`, `origInv_resetChild`, `origInv_of_carries`,
  `origInv_of_zero`, `origInv_trivFib`: the invariant holds at the initial calls and is inherited
  by the comparison of the first step, by the call of Step G3, by every call carrying the original
  spaces of its parent with the bookkeeping of the parent, and trivially by the calls with
  `N = 0`.
* `child_origInv`: for a dispatcher with Steps G1 and G4 meeting `G1Spec` and `G4Spec`, the
  children of every call with the invariant have it, provided the children of Steps G5–G7 and
  T0–T4 carry the original spaces of the call and keep its bookkeeping (or are fibres with
  `N = 0`). This follows the order of the dispatcher, as `W3Deep.child_cases`.
-/

namespace GroupIso.W12Glue

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot rootBook)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (initChild resetChild G5Stage)

/-- The total dimension `Σ_i dim U_i` of the modules carrying the original spaces of the call
(`origIdx`: the arguments for a call listing three modules, the modules `3, 4, 5` otherwise). -/
def origSum (f : CallSt) : ℕ := f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2)

/-- **The invariant of the original spaces** (`tensor:state`, `tensor:G1-proof`): on an initialized
call with `N ≠ 0`, the stored original dimension is at most `2 Σ_i dim U_i`, the dimensions of the
modules carrying the original spaces; an uninitialized call with `N ≠ 0` lists three modules. -/
def OrigInv (f : CallSt) : Prop :=
  (¬ Initialized f → ¬ ZeroN f → f.1.dims.length = 3) ∧
    (Initialized f → ¬ ZeroN f → origDim f ≤ 2 * origSum f)

theorem sum_456_le (l : List ℕ) (h : l.length = 6) :
    l.getD 3 0 + l.getD 4 0 + l.getD 5 0 ≤ l.sum := by
  match l, h with
  | [a, b, c, d, e, g], _ => simp; omega

theorem origSum_le_sum (f : CallSt) : origSum f ≤ f.1.dims.sum := by
  unfold origSum origIdx QTMTInst.d
  by_cases h6 : f.1.dims.length = 6
  · simp only [h6, ↓reduceIte]
    exact sum_456_le _ h6
  · simp only [h6, ↓reduceIte]
    exact GroupIso.ThreeTensor.TTI2.sum3_le_sum _

/-- **The invariant gives `OrigListed`** (`W11DeepG2.OrigListed f`, unfolded: `d₀ ≤ 2 Σ dim`
of the listed modules) on the initialized calls with `N ≠ 0`. -/
theorem origListed_of_origInv {f : CallSt} (h : OrigInv f) (hi : Initialized f)
    (hz : ¬ ZeroN f) : origDim f ≤ 2 * f.1.dims.sum := (h.2 hi hz).trans (Nat.mul_le_mul_left 2 (origSum_le_sum f))

theorem origInv_of_zero {f : CallSt} (hz : ZeroN f) : OrigInv f :=
  ⟨fun _ h => absurd hz h, fun _ h => absurd hz h⟩

/-- An initial call lists three modules. -/
theorem origInv_root {R : TRoot} {f : CallSt} (h : IsRoot R f) : OrigInv f :=
  ⟨fun _ _ => h.dims, fun hi _ => by
    exfalso; rw [Initialized, h.book] at hi; simp [rootBook] at hi⟩

/-- The comparison of the first step of an uninitialized call with the invariant: `d₀ = 2 Σ_i
dim A_i` and the call lists its three arguments. -/
theorem origInv_initChild {f : CallSt} (h : OrigInv f) (hi : ¬ Initialized f) :
    OrigInv (initChild f) := by
  refine ⟨fun hi' _ => absurd (by simp [Initialized, initChild, bookWith, dimsL]) hi', ?_⟩
  intro _ hz
  have hz' : ¬ ZeroN f := hz
  have h3 := h.1 hi hz'
  simp only [origDim, initChild, bookWith, origSum, origIdx]
  have h6 : ¬ f.1.dims.length = 6 := by omega
  simp [h6]

/-- The call of Step G3 keeps the comparison and `d₀`. -/
theorem origInv_resetChild {f : CallSt} (h : OrigInv f) (hi : Initialized f) :
    OrigInv (resetChild f) := by
  refine ⟨fun hi' _ => absurd (by simp [Initialized, resetChild, bookWith, dimsL]) hi', ?_⟩
  intro _ hz
  exact h.2 hi hz

/-- **A call carrying the original spaces of its parent, with the bookkeeping of the parent,
inherits the invariant.** -/
theorem origInv_of_carries {R : TRoot} {f q : CallSt} (h : OrigInv f) (hi : Initialized f)
    (hz : ¬ ZeroN f) (hc : CarriesOrig R f q) (hb : q.2 = f.2) : OrigInv q := by
  have hiq : Initialized q := by unfold Initialized; rw [hb]; exact hi
  refine ⟨fun h' _ => absurd hiq h', fun _ _ => ?_⟩
  have hd : origDim q = origDim f := by simp only [origDim, hb]
  have hs : origSum q = origSum f := by
    simp only [origSum, origIdx, hc.len, ↓reduceIte]
    rw [hc.dim 0 (by norm_num), hc.dim 1 (by norm_num), hc.dim 2 (by norm_num)]
    rfl
  rw [hd, hs]
  exact h.2 hi hz

/-- A trivial fibre has stored original dimension `0`. -/
theorem origInv_trivFib (x : FibIn) : OrigInv (trivFib x) :=
  ⟨fun hi _ => absurd (by simp [Initialized, trivFib, trivBook]) hi,
    fun _ _ => by simp [origDim, trivFib, trivBook]⟩

/-- The children of Steps G5–G7 and T0–T4 at the call `f` carry its original spaces and keep its
bookkeeping; a fibre call may instead have `N = 0`. -/
def OrigKids (R : TRoot) (g5 : CallSt → TLoc) (fib5 : FibIn → CallSt) (f : CallSt) : Prop :=
  ∀ pl, (g5 f).1 = some pl →
    (∀ j < pl.1.length, CarriesOrig R f (plQ f pl j) ∧ (plQ f pl j).2 = f.2) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      ZeroN (fib5 (f, j, (a, gs))) ∨
        (CarriesOrig R f (fib5 (f, j, (a, gs))) ∧ (fib5 (f, j, (a, gs))).2 = f.2)

/-- **The children of a call with the invariant have it** (`tensor:state`, `tensor:algorithm`), for a
dispatcher whose Steps G1 and G4 meet their specifications and whose Steps G5–G7 and T0–T4 have
children carrying the original spaces (`OrigKids`) on the calls satisfying `P` (the calls of a
run). -/
theorem child_origInv {R : TRoot} {A : Algs} (P : CallSt → Prop) (h1 : G1Spec A.g1 A.fib1)
    (h4 : G4Spec A.g4 A.fib4)
    (h5 : ∀ f, TInv R f → P f → OrigInv f → G5Stage A f → OrigKids R A.g5 A.fib5 f)
    {g : CallSt} (hg : TInv R g) (hP : P g) (hinv : OrigInv g) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) :
    (∀ j < pl.1.length, OrigInv (plQ g pl j)) ∧
    (∀ j < pl.1.length, ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
      OrigInv (A.fib (g, j, (a, gs)))) := by
  by_cases hib : initB g = true
  swap
  · -- the first step of an initial call
    have hi : ¬ Initialized g := fun h => hib (initB_iff.2 h)
    have hpl' : pl = ([idL g.1.m], [initChild g]) := by
      simp [Algs.loc, hib, initLoc, oneLoc] at hpl; rw [← hpl]; rfl
    subst hpl'
    refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact origInv_initChild hinv hi
    · have : A.fib (g, j, (a, gs)) = trivFib (g, j, (a, gs)) := by simp [Algs.fib, hib]
      rw [this]; exact origInv_trivFib _
  have hi : Initialized g := initB_iff.1 hib
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  have hcar : ∀ q, CarriesOrig R g q → q.2 = g.2 → OrigInv q := fun q hc hb =>
    origInv_of_carries hinv hi hnz hc hb
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, h1s⟩ := h1f R g hg hi hnz
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hg1 : A.g1 g with _ | o
  · rw [hg1] at hpl
    simp only [Option.elim_none] at hpl
    have hirr := h1n.1 hg1
    unfold Algs.afterG1 at hpl
    rcases hg2 : A.g2p g with _ | J
    · rw [hg2] at hpl
      simp only [Option.elim_none] at hpl
      unfold Algs.afterG2 at hpl
      by_cases hs : smallerB g = true
      · -- Step G3
        simp only [hs, ↓reduceIte] at hpl
        have hpl' : pl = ([idL g.1.m], [resetChild g]) := by
          simp [resetLoc, oneLoc] at hpl; exact hpl.symm
        subst hpl'
        refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
        · have : j = 0 := by simpa using hj
          subst this
          exact origInv_resetChild hinv hi
        · rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            ↓reduceIte]
          exact origInv_trivFib _
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · -- Steps G5–G7 and T0–T4
          rw [hg4] at hpl
          simp only [Option.elim_none] at hpl
          have hst : G5Stage A g := ⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩
          obtain ⟨hq, hf⟩ := h5 g hg hP hinv hst pl hpl
          refine ⟨fun j hj => hcar _ (hq j hj).1 (hq j hj).2, fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4]
          rcases hf j hj a gs hpost with h0 | ⟨hc, hb⟩
          · exact origInv_of_zero h0
          · exact hcar _ hc hb
        · -- Step G4
          rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨k, s, -, -, -, hsh⟩ := (h4s o hg4).2 pl hpl
          refine ⟨fun j hj => hcar _ (hsh j hj).1.2.2 (hsh j hj).1.1.book,
            fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4, Option.elim_some]
          obtain ⟨hfl, -, hco⟩ := (hsh j hj).2 a gs hpost
          exact hcar _ hco hfl.1.book
    · rw [hg2] at hpl
      simp at hpl
  · -- Step G1
    rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hlen, -, -, k, ⟨hqL, hqc⟩, hfb⟩ := (h1s o hg1).2 pl hpl
    have hj0 : ∀ j < pl.1.length, j = 0 := fun j hj => by omega
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · obtain rfl := hj0 j hj
      exact hcar _ hqc hqL.book
    · obtain rfl := hj0 j hj
      rw [hfib _ rfl]
      simp only [Algs.fibZero, hg1, Option.elim_some]
      obtain ⟨hfl, hco⟩ := hfb a gs hpost
      exact hcar _ hco hfl.1.book

end GroupIso.W12Glue
