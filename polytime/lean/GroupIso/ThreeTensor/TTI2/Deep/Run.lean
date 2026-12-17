import GroupIso.ThreeTensor.TTI2.Deep.Steps
import GroupIso.ThreeTensor.TTI2.LocCorrect

/-!
# The calls of a run and their children

`tensor:algorithm`, `tensor:cost-recursion`. Given the specifications of the steps (`G1Spec`, `G4Spec`,
`G2SolveSpec` and `DeepOK`):

* every call of a run satisfies the invariant (`reach_tinv`);
* a child of an initialized call of a run keeps its bookkeeping and its prime, unless the call
  makes a call at Step G3 (the child is then `resetChild`, with smaller reference dimensions) or
  the child is a trivial fibre, whose local step answers at once (`child_cases`);
* a call with `N ≠ 0` has nonzero argument dimensions (`dims_pos`).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot rootShape)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot} {κ β C Cb : ℕ} {A : Algs}

/-- **The calls of a run satisfy the invariant** (`tensor:the-initial-comparison`, `tensor:algorithm`): initial calls
do (`tinv_root`), and the children of a correct plan do (`loc_correct`). -/
theorem reach_tinv (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
    (h2s : G2SolveSpec κ β C A.g2s) (hd : DeepOK R κ β C A Cb) {f : CallSt}
    (hr : Reach R A.loc A.fib f) : TInv R f := by
  have hc : ∀ g, TInv R g → Reach R A.loc A.fib g → LocCorrect R (TInv R) A.fib g (A.loc g) :=
    fun g hg hrg => loc_correct A (Reach R A.loc A.fib) h1 h4 h2s hd.g2p
      (fun f hf hrf hi hz hirr hg2 hs hp => hd.g5 f hf hrf ⟨hi, hz, hirr, hg2, hs, hp⟩) hg hrg
  induction hr with
  | root hroot => exact tinv_root hroot
  | @quot f pl j hrf hpl hj ih => exact ((hc f ih hrf).2 pl hpl).quot j hj |>.1
  | @fibre f pl j a gs hrf hpl hj hpost ih =>
    exact ((hc f ih hrf).2 pl hpl).fib j hj a gs hpost |>.1

/-- The trivial fibre is answered at once: its bookkeeping is initialized and `N = 0`. -/
theorem loc_trivFib (x : FibIn) : (A.loc (trivFib x)).1 = none := by
  simp [Algs.loc, initB, zeroB, trivFib, trivBook, trivInst, zeroLoc]

/-- **A call with `N ≠ 0` has nonzero argument dimensions** (`tensor:the-tensor-reductions`, `tensor:cost-recursion`: a zero
argument gives `Z = 0`). -/
theorem dims_pos {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) (i : ℕ) (hi : i < 3) :
    1 ≤ f.1.d i := by
  by_contra h0
  have h0 : f.1.d i = 0 := by omega
  have hD : f.1.D = 0 := by
    simp only [QTMTInst.D, hf.shape, rootShape, shapeDim, compDim, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    interval_cases i <;> simp [h0]
  apply hz
  unfold ZeroN
  have : Subsingleton (Fin f.1.D → ZMod (pOf f)) := by
    rw [hD]; infer_instance
  exact Submodule.eq_bot_of_subsingleton

/-- **The children of an initialized call of a run** (`tensor:algorithm`): every quotient call of
its plan keeps the bookkeeping and the prime, or the call makes a call at Step G3 (with `N ≠ 0`
and the reset test passed) and the quotient call is `resetChild`; every fibre call keeps the
bookkeeping and the prime, or is answered at once. -/
theorem child_cases (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
    (hkeep : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f → G5Keep R A.g5 A.fib5 f)
    {g : CallSt} (hg : TInv R g) (hrg : Reach R A.loc A.fib g) (hi : Initialized g)
    {pl : TPlan} (hpl : (A.loc g).1 = some pl) :
    (∀ j < pl.1.length, pOf (plQ g pl j) = pOf g ∧ ((plQ g pl j).2 = g.2 ∨
      (SmallerNow g ∧ ¬ ZeroN g ∧ A.loc g = resetLoc g ∧ plQ g pl j = resetChild g))) ∧
    (∀ j < pl.1.length, ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
      pOf (A.fib (g, j, (a, gs))) = pOf g ∧ ((A.fib (g, j, (a, gs))).2 = g.2 ∨
        (A.loc (A.fib (g, j, (a, gs)))).1 = none)) := by
  have hib : initB g = true := initB_iff.2 hi
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, h1s⟩ := h1f R g hg hi hnz
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hg1 : A.g1 g with _ | o
  · -- no split along an invariant subspace
    rw [hg1] at hpl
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
        have hj0 : ∀ j < ([idL g.1.m], [resetChild g]).1.length, j = 0 := fun j hj => by
          simpa using hj
        refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
        · obtain rfl := hj0 j hj
          refine ⟨rfl, Or.inr ⟨smallerB_iff.1 hs, hnz, ?_, rfl⟩⟩
          simp [hloc, Algs.afterZero, hg1, Algs.afterG1, hg2, Algs.afterG2, hs]
        · rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            ↓reduceIte]
          exact ⟨rfl, Or.inr (loc_trivFib _)⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · -- Steps G5–G7 and T0–T4
          rw [hg4] at hpl
          simp only [Option.elim_none] at hpl
          have hst : G5Stage A g := ⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩
          obtain ⟨hq, hf⟩ := hkeep g hg hrg hst pl hpl
          refine ⟨fun j hj => ⟨(hq j hj).2, Or.inl (hq j hj).1⟩, fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4]
          exact ⟨(hf j hj a gs hpost).2, Or.inl (hf j hj a gs hpost).1⟩
        · -- Step G4
          rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨k, s, -, -, -, hsh⟩ := (h4s o hg4).2 pl hpl
          refine ⟨fun j hj => ⟨?_, Or.inl (hsh j hj).1.1.book⟩, fun j hj a gs hpost => ?_⟩
          · simp [pOf, (hsh j hj).1.2.2.field]
          · rw [hfib _ rfl]
            simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
              Bool.false_eq_true, ↓reduceIte, hg4, Option.elim_some]
            obtain ⟨hfl, -, hco⟩ := (hsh j hj).2 a gs hpost
            exact ⟨by simp [pOf, hco.field], Or.inl hfl.1.book⟩
    · rw [hg2] at hpl
      simp at hpl
  · -- Step G1
    rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hlen, -, -, k, ⟨hql, hqc⟩, hsh⟩ := (h1s o hg1).2 pl hpl
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · have : j = 0 := by omega
      subst this
      exact ⟨by simp [pOf, hqc.field], Or.inl hql.book⟩
    · have : j = 0 := by omega
      subst this
      rw [hfib _ rfl]
      simp only [Algs.fibZero, hg1, Option.elim_some]
      obtain ⟨hfl, hco⟩ := hsh a gs hpost
      exact ⟨by simp [pOf, hco.field], Or.inl hfl.1.book⟩

end GroupIso.ThreeTensor.W3Deep
