import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerT

/-!
# The action through the original spaces: the children of the dispatcher

`child_kerI`: for a dispatcher `A` of the local steps of Algorithm `tensor:algorithm` whose Steps
G1 and G4 meet their specifications, if the children of Steps G1, G4 and of Steps G5–G7 and
T0–T4 preserve the invariant `KerI` (`tensor:state`), then so do all children of a call with
the invariant: the comparison of the first step of an initial call and the call of Step G3 have
the instance of the call, and the trivial fibres have zero arguments. This follows the order of
the dispatcher, as `W12Glue.child_origInv`.
-/

namespace GroupIso.W13Glue

open GroupIso.Deg2.Alg (CallSt grp tr pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (initChild resetChild G5Stage)

/-- **The children of a call with the invariant `KerI` have it**, for a dispatcher whose Steps G1
and G4 meet their specifications and whose Steps G1, G4 and G5–G7, T0–T4 have children with the
invariant on the calls satisfying `P`. -/
theorem child_kerI {R : TRoot} {A : Algs} (P : CallSt → Prop) (h1 : G1Spec A.g1 A.fib1)
    (h4 : G4Spec A.g4 A.fib4)
    (k1 : ∀ f, TInv R f → Initialized f → ¬ ZeroN f → KerI f → ∀ o, A.g1 f = some o →
      KerOut R A.fib1 f o)
    (k4 : ∀ f, TInv R f → Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → KerI f →
      ∀ o, A.g4 f = some o → KerOut R A.fib4 f o)
    (k5 : ∀ f, TInv R f → P f → KerI f → G5Stage A f → KerOut R A.fib5 f (A.g5 f))
    {g : CallSt} (hg : TInv R g) (hP : P g) (hk : KerI g) : KerOut R A.fib g (A.loc g) := by
  intro pl hpl
  by_cases hib : initB g = true
  swap
  · have hpl' : pl = ([idL g.1.m], [initChild g]) := by
      simp [Algs.loc, hib, initLoc, oneLoc] at hpl; rw [← hpl]; rfl
    subst hpl'
    refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact kerI_frame rfl hk
    · have : A.fib (g, j, (a, gs)) = trivFib (g, j, (a, gs)) := by simp [Algs.fib, hib]
      rw [this]; exact kerI_trivFib _
  have hi : Initialized g := initB_iff.1 hib
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, -⟩ := h1f R g hg hi hnz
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
      · simp only [hs, ↓reduceIte] at hpl
        have hpl' : pl = ([idL g.1.m], [resetChild g]) := by
          simp [resetLoc, oneLoc] at hpl; exact hpl.symm
        subst hpl'
        refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
        · have : j = 0 := by simpa using hj
          subst this
          exact kerI_frame rfl hk
        · rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            ↓reduceIte]
          exact kerI_trivFib _
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, -⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · rw [hg4] at hpl
          simp only [Option.elim_none] at hpl
          have hst : G5Stage A g := ⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩
          obtain ⟨hq, hf⟩ := k5 g hg hP hk hst pl hpl
          refine ⟨hq, fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4]
          exact hf j hj a gs hpost
        · rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨hq, hf⟩ := k4 g hg hi hnz hirr hk o hg4 pl hpl
          refine ⟨hq, fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4, Option.elim_some]
          exact hf j hj a gs hpost
    · rw [hg2] at hpl
      simp at hpl
  · rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hq, hf⟩ := k1 g hg hi hnz hk o hg1 pl hpl
    refine ⟨hq, fun j hj a gs hpost => ?_⟩
    rw [hfib _ rfl]
    simp only [Algs.fibZero, hg1, Option.elim_some]
    exact hf j hj a gs hpost

end GroupIso.W13Glue
