import GroupIso.ThreeTensor.TTI2.Deep.Defs

/-!
# The number of local operations of a tree: paths times prunings

`tensor:algorithm-running-time` (the proof of `tensor:algorithm-running-time`): at a node `v` let `M(v)` be the
largest number of calls of a pruning of its subtree and `B(v)` the largest product of the
candidate-list sizes on a path from `v`; then the full subtree has at most `B(v) M(v)` local
operations. In the form of the potential `TreeBd` of `TTI2/Tree.lean`, whose recurrence charges a
plan with `t` cosets `t (W_q + W_f + 4) + 2`: a pruning bound `M` and a path bound `B` give the
potential `6 B M` (`treeBd_of_prune`).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot} {loc : CallSt → TLoc} {fib : FibIn → CallSt}

theorem pruneBd_mono {f : CallSt} {M M' : ℕ} (h : PruneBd R loc fib f M) (hM : M ≤ M') :
    PruneBd R loc fib f M' := by
  cases h with
  | leaf hl h1 => exact .leaf hl (h1.trans hM)
  | node pl Mq Mf hpl hq hf hle => exact .node pl Mq Mf hpl hq hf (hle.trans hM)

theorem pruneBd_pos {f : CallSt} {M : ℕ} (h : PruneBd R loc fib f M) : 1 ≤ M := by
  cases h with
  | leaf _ h1 => exact h1
  | node _ _ _ _ _ _ hle => omega

theorem tlen_none {f : CallSt} (h : (loc f).1 = none) : tlen loc f = 1 := by
  simp [tlen, h]

theorem tlen_some {f : CallSt} {pl : TPlan} (h : (loc f).1 = some pl) :
    tlen loc f = max 1 pl.1.length := by
  simp [tlen, h]

theorem one_le_tlen (f : CallSt) : 1 ≤ tlen loc f := by
  unfold tlen
  rcases (loc f).1 with _ | pl
  · simp
  · simp

/-- A path from a call whose local step answers is trivial. -/
theorem path_of_leaf {f h : CallSt} {π : ℕ} (hl : (loc f).1 = none) (hp : Path R loc fib f h π) :
    h = f ∧ π = 1 := by
  cases hp with
  | refl => exact ⟨rfl, rfl⟩
  | quot hpl _ _ => rw [hl] at hpl; cases hpl
  | fibre hpl _ _ _ => rw [hl] at hpl; cases hpl

/-- **Paths times prunings** (`tensor:algorithm-running-time`): if a pruning of the tree below `f` has at most
`M` calls and every path from `f` has product of list sizes at most `B` (counting the list at its
end), the tree below `f` is finite with potential at most `6 B M`. -/
theorem treeBd_of_prune {f : CallSt} {M B : ℕ} (hM : PruneBd R loc fib f M)
    (hB : ∀ h π, Path R loc fib f h π → π * tlen loc h ≤ B) :
    TreeBd R loc fib f (6 * B * M) := by
  induction hM generalizing B with
  | leaf hl _ => exact .leaf hl
  | @node f M pl Mq Mf hpl hq hf hle ihq ihf =>
    set t := pl.1.length with ht
    have hB1 : tlen loc f ≤ B := by simpa using hB f 1 (.refl f)
    rw [tlen_some hpl] at hB1
    have htB : t ≤ B := le_trans (le_max_right _ _) hB1
    have h1B : 1 ≤ B := le_trans (le_max_left _ _) hB1
    refine .node pl (6 * (B / t) * Mq) (6 * (B / t) * Mf) hpl (fun j hj => ?_)
      (fun j hj a gs hpost => ?_) ?_
    · refine ihq j hj fun h π hp => ?_
      have := hB h _ (.quot hpl hj hp)
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc π * tlen loc h * t = t * π * tlen loc h := by ring
        _ ≤ B := this
    · refine ihf j hj a gs hpost fun h π hp => ?_
      have := hB h _ (.fibre hpl hj hpost hp)
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc π * tlen loc h * t = t * π * tlen loc h := by ring
        _ ≤ B := this
    · have htd : t * (B / t) ≤ B := Nat.mul_div_le B t
      have hM1 : Mq + Mf + 1 ≤ M := hle
      calc t * (6 * (B / t) * Mq + 6 * (B / t) * Mf + 4) + 2
          = 6 * (t * (B / t)) * (Mq + Mf) + 4 * t + 2 := by ring
        _ ≤ 6 * B * (Mq + Mf) + 6 * B := by
          have := Nat.mul_le_mul_right (Mq + Mf) htd
          nlinarith
        _ = 6 * B * (Mq + Mf + 1) := by ring
        _ ≤ 6 * B * M := Nat.mul_le_mul_left _ hM1

end GroupIso.ThreeTensor.W3Deep
