import GroupIso.ThreeTensor.TTI2.Deep.G1.Fibre

/-!
# Step G1: correctness

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`; `tensor:flag-comparison`, and
`tensor:flag-layer-inputs`, `tensor:G1-proof`): on every initialized call with `N ≠ 0` satisfying the
invariant, `g1A` passes exactly when all arguments are irreducible, and otherwise returns a correct
plan of the shape `TTI2.G1Shape` (`g1_correct`): one coset `r = 1`, the quotient call on the top
layer `V_k/L` of a reducible argument with group `H`, and the fibre calls on the bottom layer
`L`, all carrying the original spaces.
-/

namespace GroupIso.W4Deep

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM permRep_idL)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn plQ plR SplitOK tr_subsetT)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot}

theorem g1A_none_iff (f : CallSt) : g1A f = none ↔ findK f.1 = none := by
  unfold g1A
  cases findK f.1 <;> simp

theorem fib1A_eq {f : CallSt} {k : ℕ} (hk : findK f.1 = some k) (j : ℕ) (a : List ℕ)
    (gs : List (List ℕ)) : fib1A membA (f, j, (a, gs)) = fCall membA (f, 0, (a, gs)) k := by
  simp only [fib1A, hk, Option.elim_some]
  rfl

/-- **Step G1 is correct** (`tensor:G1`, `tensor:G1-proof`). -/
theorem g1_correct : ∀ (R : TRoot) (f : CallSt), TInv R f → Initialized f → ¬ ZeroN f →
    (g1A f = none ↔ ∀ k < 3, IrredArg f k) ∧
      ∀ o, g1A f = some o → LocCorrect R (TInv R) (fib1A membA) f o ∧
        G1Shape R (fib1A membA) f o := by
  intro R f hf hi hz
  refine ⟨(g1A_none_iff f).trans (findK_none_iff hf hz), fun o ho => ?_⟩
  cases hk : findK f.1 with
  | none => simp [g1A, hk] at ho
  | some k =>
    simp only [g1A, hk, Option.elim_some, Option.some.injEq] at ho
    subst ho
    have hs := SplitData.of_findK hf hi hz hk
    have := hs.fact
    obtain ⟨hqT, hqC, hqL, -, hqtr⟩ := hs.q_props
    have hm : f.1.m = R.m := hf.ok.2
    have hid : PermRep R.m (idL f.1.m) 1 := hm ▸ permRep_idL
    have hpl : ∀ pl, (oneLoc f (qCall f k)).1 = some pl → pl = ([idL f.1.m], [qCall f k]) := by
      intro pl h; simp only [oneLoc, Option.some.injEq] at h; exact h.symm
    refine ⟨⟨fun h => by simp [oneLoc] at h, fun pl h => ?_⟩, fun pl h => ?_⟩
    · obtain rfl := hpl pl h
      refine ⟨by simp, rfl, le_rfl, fun j hj => ?_, fun g hg => ?_, fun j hj => ?_,
        fun j hj a gs hpost => ?_⟩
      · obtain rfl : j = 0 := by simpa using hj
        exact ⟨1, hid, one_mem _⟩
      · exact ⟨0, by simp, 1, hid, by rw [inv_one, one_mul]; exact tr_subsetT hf.ok hg⟩
      · obtain rfl : j = 0 := by simpa using hj
        refine ⟨hqT, rfl, fun r hr h _ hrh => ?_⟩
        obtain rfl := hr.unique hid
        rw [one_mul] at hrh
        exact hqtr hrh
      · obtain rfl : j = 0 := by simpa using hj
        obtain ⟨hφT, -, -, hφg, hφtr⟩ := hs.fib_props hpost
        rw [fib1A_eq hk]
        refine ⟨hφT, hφg, fun r a' hr ha' => ?_⟩
        obtain rfl := hr.unique hid
        rw [hφtr a' ha']
        simp only [one_mul]
    · obtain rfl := hpl pl h
      refine ⟨rfl, hid, rfl, k, ⟨hqL, hqC⟩, fun a gs hpost => ?_⟩
      obtain ⟨-, hφC, hφL, -, -⟩ := hs.fib_props hpost
      rw [fib1A_eq hk]
      exact ⟨hφL, hφC⟩

end GroupIso.W4Deep
