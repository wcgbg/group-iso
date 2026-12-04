import GroupIso.ThreeTensor.TTI2.Basic

/-!
# Correctness of the dispatcher

`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis` (Algorithm `tensor:algorithm`, the order of its steps). The local step
`Algs.loc` is correct on every call satisfying the invariant and a predicate `P` (the calls of a
run), given the specifications of its steps (`loc_correct`); a correct plan of a call of a run
has its children in the run (`splitOK_reach`).

(Moved unchanged from `TTI2/Assembly.lean`, so that `TTI2/Deep/` can use it below
`tensor_deep`.)
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn encTLoc encFibIn plQ plR
  SplitOK SplitPot LocOK IsRoot)

variable {R : TRoot}

/-- A correct local output stays correct when the fibre builder is changed away from the call. -/
theorem LocCorrect.congr {Inv : CallSt → Prop} {fib fib' : FibIn → CallSt} {f : CallSt}
    {o : TLoc} (h : LocCorrect R Inv fib f o) (he : ∀ j a, fib' (f, j, a) = fib (f, j, a)) :
    LocCorrect R Inv fib' f o := by
  refine ⟨h.1, fun pl hpl => ?_⟩
  obtain ⟨pos, len, le, reps, cover, quot, fib⟩ := h.2 pl hpl
  exact ⟨pos, len, le, reps, cover, quot, fun j hj a gs hq => by rw [he]; exact fib j hj a gs hq⟩

/-- **The local step is correct** (`tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`, `tensor:group-reduction`,
`tensor:tensor-reduction`) on every call satisfying the invariant and a predicate `P` (the calls of
a run), given the specifications of its steps, those of G2 (presentation) and G5–G7, T0–T4 on the
calls satisfying `P`. -/
theorem loc_correct {κ β C : ℕ} (A : Algs) (P : CallSt → Prop) (h1 : G1Spec A.g1 A.fib1)
    (h4 : G4Spec A.g4 A.fib4) (h2s : G2SolveSpec κ β C A.g2s)
    (h2p : ∀ f J, TInv R f → P f → Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
      A.g2p f = some J → G2Pres κ β C f J)
    (h5 : ∀ f, TInv R f → P f → Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) →
      A.g2p f = none → ¬ SmallerNow f → (∀ k < 3, PrimArg f k) →
      LocCorrect R (TInv R) A.fib5 f (A.g5 f))
    {f : CallSt} (hf : TInv R f) (hP : P f) : LocCorrect R (TInv R) A.fib f (A.loc f) := by
  unfold Algs.loc
  by_cases hi : initB f = true
  · simp only [hi, ↓reduceIte]
    have hI : Initialized f := initB_iff.1 hi
    by_cases hz : zeroB f = true
    · simp only [hz, ↓reduceIte]
      exact locCorrect_zero hf ((zeroB_iff hf).1 hz) _ _
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hnz : ¬ ZeroN f := fun h => hz ((zeroB_iff hf).2 h)
    have hfz : ∀ x : FibIn, x.1 = f → A.fib x = A.fibZero x := fun x hx => by
      subst hx; simp [Algs.fib, hi, hz]
    obtain ⟨-, -, h1f⟩ := h1
    obtain ⟨h1n, h1s⟩ := h1f R f hf hI hnz
    unfold Algs.afterZero
    rcases hg1 : A.g1 f with _ | o
    · simp only [Option.elim_none]
      have hirr := h1n.1 hg1
      unfold Algs.afterG1
      rcases hg2 : A.g2p f with _ | J
      · simp only [Option.elim_none]
        unfold Algs.afterG2
        by_cases hs : smallerB f = true
        · simp only [hs, ↓reduceIte]
          refine (locCorrect_reset hf hI).congr fun j a => ?_
          rw [hfz _ rfl]
          simp [Algs.fibZero, Algs.fibG1, Algs.fibG2, hg1, hg2, hs]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        have hns : ¬ SmallerNow f := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R f hf hI hnz hirr
        rcases hg4 : A.g4 f with _ | o
        · simp only [Option.elim_none]
          refine (h5 f hf hP hI hnz hirr hg2 hns (h4n.1 hg4)).congr fun j a => ?_
          rw [hfz _ rfl]
          simp [Algs.fibZero, Algs.fibG1, Algs.fibG2, hg1, hg2, hs, hg4]
        · simp only [Option.elim_some, id]
          refine (h4s o hg4).1.congr fun j a => ?_
          rw [hfz _ rfl]
          simp [Algs.fibZero, Algs.fibG1, Algs.fibG2, hg1, hg2, hs, hg4]
      · simp only [Option.elim_some]
        exact ⟨fun _ => h2s.2 R f J hf (h2p f J hf hP hI hnz hirr hg2), fun pl h => by cases h⟩
    · simp only [Option.elim_some, id]
      refine (h1s o hg1).1.congr fun j a => ?_
      rw [hfz _ rfl]
      simp [Algs.fibZero, hg1]
  · simp only [hi, Bool.false_eq_true, ↓reduceIte]
    refine (locCorrect_init hf).congr fun j a => ?_
    simp [Algs.fib, hi]

/-- A correct plan of a call of a run has its children in the run. -/
theorem splitOK_reach {loc : CallSt → TLoc} {fib : FibIn → CallSt} {f : CallSt} {pl : TPlan}
    (h : SplitOK R (TInv R) fib f pl) (hr : Reach R loc fib f) (hpl : (loc f).1 = some pl) :
    SplitOK R (fun g => TInv R g ∧ Reach R loc fib g) fib f pl := by
  obtain ⟨pos, len, le, reps, cover, quot, fibre⟩ := h
  refine ⟨pos, len, le, reps, cover, fun j hj => ?_, fun j hj a gs hq => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := quot j hj
    exact ⟨⟨h1, Reach.quot hr hpl hj⟩, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := fibre j hj a gs hq
    exact ⟨⟨h1, Reach.fibre hr hpl hj hq⟩, h2, h3⟩

end GroupIso.ThreeTensor.TTI2
