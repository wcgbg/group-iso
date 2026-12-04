import GroupIso.ThreeTensor.TTI2.Defs

/-!
# The potential of a call: the work of its subtree

`tensor:cost-recursion` (`(tensor:cost-recurrences)`) and `tensor:cost-recursion` (the proof of
`tensor:algorithm-running-time`). For a local step `loc` and a fibre builder `fib`, the
computation below a call is a tree: a call whose local step answers is a leaf; a call whose local
step returns a plan has, for each coset `j`, the quotient call and, after each complete answer of
the quotient call, a fibre call. `TreeBd R loc fib f n` says that this tree is finite and that the
recurrences `(tensor:cost-recurrences)`, in the form of the engine (`TTI.SplitPot`: a plan with
`t` cosets costs `t (W_q + W_f + 4) + 2`, where `W_q`, `W_f` bound the quotient and fibre calls),
are met with the value `n` at `f`. The bounds are taken over all complete answers of the
quotient calls, since the fibre calls depend on the witnesses and generators returned.

`Reach R loc fib` is the set of calls of a run: the initial calls and, recursively, the quotient
calls of their plans and the fibre calls after every complete quotient answer. A bound on the
tree of every initial call bounds the tree of every call of a run (`treeBd_of_reach`).

The potential `tpot` of a call is the least such `n`. By construction it pays for every plan of
the local step (`splitPot_of_treeBd`), so the cost part of `TTI.LocOK` holds on every call with a
finite tree. What remains is the bound on the potential of the calls of a run, which is the
content of `tensor:recursive-call-bounds` and `tensor:algorithm-running-time`: the paper bounds the
number of local operations of the tree by `B M`, the largest product of candidate-list sizes along
a path times the largest number of local operations of a pruning (`tensor:algorithm-running-time`).
-/

namespace GroupIso.ThreeTensor.TTI2

open GroupIso.Deg2.Alg (CallSt)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ SplitPot IsRoot)

variable (R : TRoot) (loc : CallSt → TLoc) (fib : FibIn → CallSt)

/-- **The tree below a call is finite, with potential at most `n`** (`tensor:cost-recursion`). -/
inductive TreeBd : CallSt → ℕ → Prop
  | leaf {f : CallSt} {n : ℕ} : (loc f).1 = none → TreeBd f n
  | node {f : CallSt} {n : ℕ} (pl : TPlan) (Wq Wf : ℕ) : (loc f).1 = some pl →
      (∀ j < pl.1.length, TreeBd (plQ f pl j) Wq) →
      (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        TreeBd (fib (f, j, (a, gs))) Wf) →
      pl.1.length * (Wq + Wf + 4) + 2 ≤ n → TreeBd f n

/-- **The calls of a run** from the initial calls (`tensor:the-initial-comparison`, `tensor:algorithm`). -/
inductive Reach : CallSt → Prop
  | root {f : CallSt} : IsRoot R f → Reach f
  | quot {f : CallSt} {pl : TPlan} {j : ℕ} : Reach f → (loc f).1 = some pl → j < pl.1.length →
      Reach (plQ f pl j)
  | fibre {f : CallSt} {pl : TPlan} {j : ℕ} {a : List ℕ} {gs : List (List ℕ)} : Reach f →
      (loc f).1 = some pl → j < pl.1.length → PostT R (plQ f pl j) (some (a, gs)) →
      Reach (fib (f, j, (a, gs)))

open Classical in
/-- **The potential of a call**: the least potential of its tree (`0` if the tree is not
finite). -/
noncomputable def tpot (f : CallSt) : ℕ :=
  if h : ∃ n, TreeBd R loc fib f n then Nat.find h else 0

variable {R loc fib}

theorem treeBd_mono {f : CallSt} {n n' : ℕ} (h : TreeBd R loc fib f n) (hn : n ≤ n') :
    TreeBd R loc fib f n' := by
  cases h with
  | leaf hl => exact .leaf hl
  | node pl Wq Wf hpl hq hf hle => exact .node pl Wq Wf hpl hq hf (hle.trans hn)

theorem tpot_spec {f : CallSt} {n : ℕ} (h : TreeBd R loc fib f n) :
    TreeBd R loc fib f (tpot R loc fib f) ∧ tpot R loc fib f ≤ n := by
  have hex : ∃ n, TreeBd R loc fib f n := ⟨n, h⟩
  classical
  simp only [tpot, hex, ↓reduceDIte]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex h⟩

/-- **The potential pays for every plan** of a call with a finite tree (`TTI.SplitPot`,
`(tensor:cost-recurrences)`, `tensor:cost-recursion`). -/
theorem splitPot_of_treeBd {f : CallSt} {n : ℕ} (h : TreeBd R loc fib f n) {pl : TPlan}
    (hpl : (loc f).1 = some pl) : SplitPot R (tpot R loc fib) fib f pl := by
  obtain ⟨h0, -⟩ := tpot_spec h
  generalize hm : tpot R loc fib f = m at h0
  cases h0 with
  | leaf hl => rw [hpl] at hl; cases hl
  | node pl' Wq Wf hpl' hq hf hle =>
    rw [hpl] at hpl'
    cases hpl'
    exact ⟨Wq, Wf, fun j hj => (tpot_spec (hq j hj)).2,
      fun j hj a gs hpost => (tpot_spec (hf j hj a gs hpost)).2, hm ▸ hle⟩

/-- **The calls of a run are bounded** by the bound on the initial calls. -/
theorem treeBd_of_reach {B : ℕ} (hroot : ∀ f, IsRoot R f → TreeBd R loc fib f B) {f : CallSt}
    (h : Reach R loc fib f) : TreeBd R loc fib f B := by
  induction h with
  | root hr => exact hroot _ hr
  | @quot f pl j _ hpl hj ih =>
    generalize hB : B = n at ih
    cases ih with
    | leaf hl => rw [hpl] at hl; cases hl
    | node pl' Wq Wf hpl' hq hf hle =>
      rw [hpl] at hpl'
      cases hpl'
      have hpos : 1 ≤ pl.1.length := by omega
      exact treeBd_mono (hq j hj) (by nlinarith)
  | @fibre f pl j a gs _ hpl hj hpost ih =>
    generalize hB : B = n at ih
    cases ih with
    | leaf hl => rw [hpl] at hl; cases hl
    | node pl' Wq Wf hpl' hq hf hle =>
      rw [hpl] at hpl'
      cases hpl'
      have hpos : 1 ≤ pl.1.length := by omega
      exact treeBd_mono (hf j hj a gs hpost) (by nlinarith)

end GroupIso.ThreeTensor.TTI2
