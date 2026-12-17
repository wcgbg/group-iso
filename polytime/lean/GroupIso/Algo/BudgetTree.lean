import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import Mathlib.Data.Nat.Digits.Defs

/-!
# Branching recursion as a table of subproblems, bounded by a unary budget

Not a section of the paper: a combinator for step P5 of Phase 2. Some of the paper's recursions
branch: a call makes several recursive calls, and only the total number of distinct subproblems
is bounded by the analysis, by `2^{O(k)}` for instance (`group:small-subset`). The loops and linear recursions of `Algo/Budget.lean` do not cover them.

Such a recursion is run as a table, by memoization. The subproblems are numbered `0, 1, 2, …` so
that each one refers only to subproblems with smaller numbers; entry `i` of the table is computed
by `step` from the list of all earlier entries. This is cslib-frontier's course-of-values
recursion `List.courseOfValues step count`. The number of entries is a unary `count`, at most
the budget, so the table has polynomial length when the entries have polynomial size.

## Main results

* `GroupIso.memoTableWith_spec`: a table with a captured parameter is polynomial-time if its
  entries satisfy an invariant that bounds their size. The invariant is proved for each entry
  from the invariant of all earlier entries; it can also carry the postcondition on valid inputs.
* `GroupIso.memoTableWith_getD`: entries of the table, read by index.
* `GroupIso.memoTable_example_digitSum`: a worked example, the sums of the binary digits of
  `0, …, n - 1`, where entry `i` reads entry `i / 2`.

## Conventions

As in `Algo/Budget.lean` and cslib's `_spec` rules, one invariant proves both the resource bound
and the postcondition. Resource bounds must hold on every input, since `ComputableInPolyTime` is
a statement about all inputs; the postcondition is stated inside the invariant, under the
validity hypothesis of the input when there is one (`inv x i v := size bound ∧ (valid x → …)`).
Termination is not an issue: the table is filled in exactly `count x` steps.
-/

namespace GroupIso

open Turing.MultiTapeTM

section MemoTable

variable {α β π : Type} {encIn : α ↪ List Bool} {encPar : π ↪ List Bool}
  {encElem : β ↪ List Bool}

/-- The entries of a course-of-values table satisfy an invariant that is established for each
entry from the invariant of all earlier entries. -/
theorem memoTable_induction {step : List β → β} (P : ℕ → β → Prop) (count : ℕ)
    (hP : ∀ T : List β, T.length < count → (∀ (i : ℕ) (hi : i < T.length), P i T[i]) →
      P T.length (step T)) :
    ∀ i, i < count → P i (List.courseOfValuesVal step i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hlen := List.length_courseOfValues step i
    have h := hP (List.courseOfValues step i) (by rw [hlen]; exact hi) fun j hj => by
      have hj' : j < i := hlen ▸ hj
      have : (List.courseOfValues step i)[j] = List.courseOfValuesVal step j := by
        have h2 := List.getElem?_courseOfValues step i j
        simp only [hj', ↓reduceIte, List.getElem?_eq_getElem hj] at h2
        exact Option.some.inj h2
      rw [this]
      exact ih j hj' (hj'.trans hi)
    rw [hlen] at h
    exact h

/-- **A table of subproblems bounded by a unary budget**, with a captured parameter. Entry `i`
of the table is `step (par x)` applied to the list of entries `0, …, i - 1`, for
`i < count x`.

* `inv x i v` says that `v` is an admissible value of entry `i`. It holds for the value `step`
  computes from any table prefix of length below `count x` whose entries all satisfy it.
* Admissible entries are bounded by a polynomial `size x`.

Then the table is polynomial-time, and every entry satisfies the invariant. To prove a
postcondition on valid inputs, put it in the invariant under the validity hypothesis. -/
theorem memoTableWith_spec {par : α → π} {count : α → ℕ} {step : π → List β → β}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : π × List β => step p.1 p.2)
      (encPair encPar (encList encElem)) encElem)
    (inv : α → ℕ → β → Prop)
    (hinv : ∀ x (T : List β), T.length < count x → (∀ (i : ℕ) (hi : i < T.length), inv x i T[i]) →
      inv x T.length (step (par x) T))
    {size : α → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hbound : ∀ x i v, i < count x → inv x i v → (encElem v).length ≤ size x) :
    ComputableInPolyTime (fun x => List.courseOfValues (step (par x)) (count x)) encIn
        (encList encElem) ∧
      ∀ x i, i < count x → inv x i (List.courseOfValuesVal (step (par x)) i) := by
  have hall : ∀ x i, i < count x → inv x i (List.courseOfValuesVal (step (par x)) i) :=
    fun x => memoTable_induction (inv x) (count x) (hinv x)
  exact ⟨ComputableInPolyTime.courseOfValuesWith hpar hcount hstep hsize
    fun x i hi => hbound x i _ hi (hall x i hi), hall⟩

/-- Entries of a course-of-values table, read by index. -/
theorem memoTableWith_getD (step : List β → β) (d : β) {count i : ℕ} (hi : i < count) :
    (List.courseOfValues step count).getD i d = List.courseOfValuesVal step i :=
  List.getD_courseOfValues step d hi

end MemoTable

/-! ### Example: binary digit sums, entry `i` reading entry `i / 2` -/

section Example

/-- One entry of the digit-sum table: entry `i` is entry `i / 2` plus `i % 2`, where `i` is the
length of the table so far (entry `0` is `0`). -/
def digitSumStep (T : List ℕ) : ℕ := T.getD (T.length / 2) 0 + T.length % 2

/-- The digit sums of `0, …, n - 1`, as a table. -/
def digitSumTable (n : ℕ) : List ℕ := List.courseOfValues digitSumStep n

/-- The recursion of the binary digit sum. -/
private theorem digitSum_rec (i : ℕ) :
    (Nat.digits 2 i).sum = (Nat.digits 2 (i / 2)).sum + i % 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [Nat.digits_def' (by norm_num) hi, List.sum_cons]
    omega

/-- The binary digit sum is at most the number. -/
private theorem digitSum_le (i : ℕ) : (Nat.digits 2 i).sum ≤ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [digitSum_rec]
      have := ih (i / 2) (Nat.div_lt_self hi (by norm_num))
      omega

/-- **Worked example.** The table of the binary digit sums of `0, …, n - 1` is computed in
polynomial time from `n` in unary: entry `i` reads entry `i / 2`. The invariant of entry `i` is
its value, which bounds its size by `n`. -/
theorem memoTable_example_digitSum : ∃ alg : ℕ → List ℕ,
    ComputableInPolyTime alg encUnary (encList encUnary) ∧
      ∀ n i, i < n → (alg n).getD i 0 = (Nat.digits 2 i).sum := by
  have hstep : ComputableInPolyTime (fun p : Bool × List ℕ => digitSumStep p.2)
      (encPair encBool (encList encUnary)) encUnary := by
    unfold digitSumStep
    polytime
  have h := memoTableWith_spec (encIn := encUnary) (encPar := encBool) (encElem := encUnary)
    (par := fun _ => false) (count := id) (step := fun _ => digitSumStep)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id' hstep
    (fun _ i v => v = (Nat.digits 2 i).sum)
    (fun n T hT hprev => by
      show digitSumStep T = _
      rw [digitSumStep, digitSum_rec T.length]
      congr 1
      rcases Nat.eq_zero_or_pos T.length with h0 | hpos
      · simp [h0]
      · have hlt : T.length / 2 < T.length := Nat.div_lt_self hpos (by norm_num)
        rw [List.getD_eq_getElem _ _ hlt]
        exact hprev _ hlt)
    (size := fun n => (encUnary n).length) PolyBounded.self
    (fun n i v hi hv => by
      subst hv
      simp only [encUnary_apply, List.length_replicate]
      exact (digitSum_le i).trans hi.le)
  refine ⟨digitSumTable, h.1, fun n i hi => ?_⟩
  rw [digitSumTable, memoTableWith_getD _ _ hi]
  exact h.2 n i hi

end Example

end GroupIso
