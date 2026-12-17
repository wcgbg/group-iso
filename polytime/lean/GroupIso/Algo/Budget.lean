import CslibFrontier.Tactic.PolyTime

/-!
# Loops and linear recursion bounded by a unary budget

Not a section of the paper: combinators for step P4 of Phase 2. The paper's algorithms run loops
and recursions whose number of rounds is bounded only by the analysis: a chain of at most `log N`
layers (`group:main`), or recursive calls on smaller subproblems, at most `p^d` of them. An
instance with such a bound carries a unary `budget` field with `p^d ≤ budget` in `Valid`
(`QTMTInst`, `GroupIso/Prelim/QTMT.lean`). The combinators below run with the budget as fuel, so
they are polynomial-time on every input, and they reach their intended result on valid inputs,
where a termination measure is bounded by the budget.

## Main definitions

* `GroupIso.loopFuel done step fuel s`: iterate `step` from `s` at most `fuel` times, stopping at
  the first state where `done` holds.
* `GroupIso.linRecFuel d base leaf pre post fuel b`: the linear recursion
  `f b = if base b then leaf b else post b (f (pre b))`, unrolled. A `loopFuel` loop pushes the
  frames `b, pre b, pre (pre b), …` until the first base frame, then a fold applies `post` back
  up the stack. If the fuel runs out before a base frame, the result is the default `d`.
* `GroupIso.linRecOpt`: the same recursion by structural recursion on the fuel, with `none` when
  the fuel runs out. It is the reference semantics of `linRecFuel` (`linRecFuel_eq_getD`).

## Main results

* `GroupIso.loopFuelWith_spec`, `GroupIso.loopFuel_spec`: a fuelled loop with a unary budget is
  polynomial-time if its states satisfy an invariant that bounds their size; the invariant holds
  at the end, and on valid inputs, where a measure bounded by the budget decreases along the
  loop, the final state is done.
* `GroupIso.linRecFuelWith_spec`, `GroupIso.linRecFuel_spec`: the same for linear recursion, with
  an invariant on frames, an invariant on partial results and a measure on frames.
* `GroupIso.linRecFuel_eq_of_measure`: `linRecFuel` computes any function satisfying the
  recursion equation, when a measure that decreases along `pre` is bounded by the fuel. In the
  polynomial-time rules, the invariant `resInv x b r := r = f b` gives the same conclusion.
* `GroupIso.linRecFuel_example_sum`, `GroupIso.loopFuel_example_dropZeros`: worked examples, on
  toy instances `(budget, l)` that are valid when `l.length ≤ budget`.

## Conventions

As in cslib's `_spec` rules (`ComputableInPolyTime.iterateWith_spec`,
`ComputableInPolyTime.foldlWith_spec`), one invariant proves both the resource bound and the
postcondition. The size bound may depend on the input and need not be computable. The `With`
forms capture a computed parameter `par : α → π`, so the steps may read the input; the joint step
certificates must be uniform in the parameter.

Resource bounds must hold on every input, since `ComputableInPolyTime` is a statement about all
inputs. Termination only needs to hold on inputs satisfying the predicate `valid` (the paper's
promises, `Valid` in `conventions.md`); pass `fun _ => True` if there are none.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-! ### Fuelled loops -/

section LoopFuel

variable {β : Type*}

/-- Iterate `step` at most `fuel` times from `s`, stopping at the first state where `done`
holds. -/
def loopFuel (done : β → Bool) (step : β → β) : ℕ → β → β
  | 0, s => s
  | n + 1, s => if done s then s else loopFuel done step n (step s)

@[simp]
theorem loopFuel_zero (done : β → Bool) (step : β → β) (s : β) : loopFuel done step 0 s = s :=
  rfl

theorem loopFuel_succ (done : β → Bool) (step : β → β) (n : ℕ) (s : β) :
    loopFuel done step (n + 1) s = if done s then s else loopFuel done step n (step s) :=
  rfl

/-- `loopFuel` iterates the step guarded by `done` exactly `fuel` times. -/
theorem loopFuel_eq_iterate (done : β → Bool) (step : β → β) (n : ℕ) (s : β) :
    loopFuel done step n s = (fun s => if done s then s else step s)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [loopFuel_succ, Function.iterate_succ_apply]
    cases h : done s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _
    · simp only [↓reduceIte]
      exact (Function.iterate_fixed (by simp [h]) n).symm

/-- **Termination of a fuelled loop.** If `P` holds at `s` and is preserved by steps from states
that are not done, and a measure bounded by `n` at `s` strictly decreases along such steps, then
`n` rounds reach a done state satisfying `P`. -/
theorem loopFuel_done_of_measure {done : β → Bool} {step : β → β} (P : β → Prop)
    (measure : β → ℕ) (hpreserve : ∀ s, P s → done s = false → P (step s))
    (hdecrease : ∀ s, P s → done s = false → measure (step s) < measure s) :
    ∀ n s, P s → measure s ≤ n →
      P (loopFuel done step n s) ∧ done (loopFuel done step n s) = true := by
  intro n
  induction n with
  | zero =>
    intro s hs hm
    simp only [loopFuel_zero]
    refine ⟨hs, ?_⟩
    cases h : done s
    · have := hdecrease s hs h
      omega
    · rfl
  | succ n ih =>
    intro s hs hm
    rw [loopFuel_succ]
    cases h : done s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ (hpreserve s hs h) (by have := hdecrease s hs h; omega)
    · simp only [↓reduceIte]
      exact ⟨hs, h⟩

end LoopFuel

section LoopFuelSpec

variable {α β π : Type} {encIn : α ↪ List Bool} {encState : β ↪ List Bool}
  {encPar : π ↪ List Bool}

/-- **A loop bounded by a unary budget**, with a captured parameter. The loop runs at most
`budget x` rounds from `init x` and stops at the first state where `done (par x)` holds.

* Resources: `invariant x i s` describes the state `s` after `i` steps. It holds at `init x` with
  `i = 0` and passes along each step from a state that is not done, for `i < budget x`. States
  satisfying it, for `i ≤ budget x`, are bounded by a polynomial `size x`.
* Termination: on valid inputs, a measure bounded by `budget x` at `init x` strictly decreases
  along each step from a state that satisfies the invariant and is not done.

Then the loop is polynomial-time, its final state satisfies the invariant for the number of steps
taken, and on valid inputs the final state is done. -/
theorem loopFuelWith_spec {par : α → π} {budget : α → ℕ} {init : α → β}
    {done : π → β → Bool} {step : π → β → β}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hbudget : ComputableInPolyTime budget encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hdone : ComputableInPolyTime (fun p : π × β => done p.1 p.2) (encPair encPar encState)
      encBool)
    (hstep : ComputableInPolyTime (fun p : π × β => step p.1 p.2) (encPair encPar encState)
      encState)
    (valid : α → Prop) (invariant : α → ℕ → β → Prop) (measure : α → β → ℕ)
    (hbase : ∀ x, invariant x 0 (init x))
    (hpreserve : ∀ x i s, i < budget x → invariant x i s → done (par x) s = false →
      invariant x (i + 1) (step (par x) s))
    (hmeasure : ∀ x, valid x → measure x (init x) ≤ budget x)
    (hdecrease : ∀ x i s, valid x → invariant x i s → done (par x) s = false →
      measure x (step (par x) s) < measure x s)
    {size : α → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hbound : ∀ x i s, i ≤ budget x → invariant x i s → (encState s).length ≤ size x) :
    ComputableInPolyTime (fun x => loopFuel (done (par x)) (step (par x)) (budget x) (init x))
        encIn encState ∧
      ∀ x, (∃ i ≤ budget x,
          invariant x i (loopFuel (done (par x)) (step (par x)) (budget x) (init x))) ∧
        (valid x →
          done (par x) (loopFuel (done (par x)) (step (par x)) (budget x) (init x)) = true) := by
  have hguard : ComputableInPolyTime
      (fun p : π × β => if done p.1 p.2 then p.2 else step p.1 p.2)
      (encPair encPar encState) encState :=
    ComputableInPolyTime.ite hdone (ComputableInPolyTime.snd encPar encState) hstep
  have hit := ComputableInPolyTime.iterateWith_spec
    (step := fun p s => if done p s then s else step p s) hpar hbudget hinit hguard
    (fun x i s => ∃ j ≤ i, invariant x j s) (fun x => ⟨0, le_rfl, hbase x⟩)
    (fun x i s hi ⟨j, hj, hs⟩ => by
      cases h : done (par x) s
      · exact ⟨j + 1, by omega, by simpa [h] using hpreserve x j s (by omega) hs h⟩
      · exact ⟨j, by omega, by simpa [h] using hs⟩)
    hsize (fun x i s hi ⟨j, hj, hs⟩ => hbound x j s (hj.trans hi) hs)
  have heq (x : α) : loopFuel (done (par x)) (step (par x)) (budget x) (init x) =
      (fun s => if done (par x) s then s else step (par x) s)^[budget x] (init x) :=
    loopFuel_eq_iterate _ _ _ _
  refine ⟨?_, fun x => ⟨?_, fun hv => ?_⟩⟩
  · rw [show (fun x => loopFuel (done (par x)) (step (par x)) (budget x) (init x)) =
      fun x => (fun s => if done (par x) s then s else step (par x) s)^[budget x] (init x)
      from funext heq]
    exact hit.1
  · rw [heq]
    exact hit.2 x
  · refine (loopFuel_done_of_measure
      (fun s => ∃ i, i + measure x s ≤ budget x ∧ invariant x i s) (measure x)
      (fun s ⟨i, hi, hs⟩ hd => ?_) (fun s ⟨i, _, hs⟩ hd => hdecrease x i s hv hs hd)
      (budget x) (init x) ⟨0, by simpa using hmeasure x hv, hbase x⟩ (hmeasure x hv)).2
    have := hdecrease x i s hv hs hd
    exact ⟨i + 1, by omega, hpreserve x i s (by omega) hs hd⟩

/-- **A loop bounded by a unary budget**, without a captured parameter. See
`loopFuelWith_spec`. -/
theorem loopFuel_spec {budget : α → ℕ} {init : α → β} {done : β → Bool} {step : β → β}
    (hbudget : ComputableInPolyTime budget encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hdone : ComputableInPolyTime done encState encBool)
    (hstep : ComputableInPolyTime step encState encState)
    (valid : α → Prop) (invariant : α → ℕ → β → Prop) (measure : α → β → ℕ)
    (hbase : ∀ x, invariant x 0 (init x))
    (hpreserve : ∀ x i s, i < budget x → invariant x i s → done s = false →
      invariant x (i + 1) (step s))
    (hmeasure : ∀ x, valid x → measure x (init x) ≤ budget x)
    (hdecrease : ∀ x i s, valid x → invariant x i s → done s = false →
      measure x (step s) < measure x s)
    {size : α → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hbound : ∀ x i s, i ≤ budget x → invariant x i s → (encState s).length ≤ size x) :
    ComputableInPolyTime (fun x => loopFuel done step (budget x) (init x)) encIn encState ∧
      ∀ x, (∃ i ≤ budget x, invariant x i (loopFuel done step (budget x) (init x))) ∧
        (valid x → done (loopFuel done step (budget x) (init x)) = true) :=
  loopFuelWith_spec (encPar := encBool) (par := fun _ => false) (done := fun _ => done)
    (step := fun _ => step) (ComputableInPolyTime.const false) hbudget hinit
    (hdone.comp (ComputableInPolyTime.snd encBool encState))
    (hstep.comp (ComputableInPolyTime.snd encBool encState))
    valid invariant measure hbase hpreserve hmeasure hdecrease hsize hbound

end LoopFuelSpec

/-! ### Linear recursion with fuel -/

section LinRec

variable {β γ : Type*}

/-- The linear recursion `f b = if base b then leaf b else post b (f (pre b))` by structural
recursion on the fuel: `none` if `fuel` calls do not reach a base frame. -/
def linRecOpt (base : β → Bool) (leaf : β → γ) (pre : β → β) (post : β → γ → γ) :
    ℕ → β → Option γ
  | 0, b => if base b then some (leaf b) else none
  | n + 1, b =>
    if base b then some (leaf b) else (linRecOpt base leaf pre post n (pre b)).map (post b)

/-- The descent of `linRecFuel`: from the frame `b` and the empty stack, push the current frame
and move to its predecessor, until a base frame or for `fuel` rounds. The result is the last
frame reached and the stack of the frames above it, innermost first. -/
def linRecDescend (base : β → Bool) (pre : β → β) (fuel : ℕ) (b : β) : β × List β :=
  loopFuel (fun s => base s.1) (fun s => (pre s.1, s.1 :: s.2)) fuel (b, [])

/-- The linear recursion `f b = if base b then leaf b else post b (f (pre b))`, unrolled with
fuel: `linRecDescend` computes the frames `b, pre b, pre (pre b), …` down to the first base
frame `c`, then a fold computes `post` of each frame of the stack, innermost first, starting
from `leaf c`. The result is the default `d` if `fuel` rounds do not reach a base frame. -/
def linRecFuel (d : γ) (base : β → Bool) (leaf : β → γ) (pre : β → β) (post : β → γ → γ)
    (fuel : ℕ) (b : β) : γ :=
  let s := linRecDescend base pre fuel b
  if base s.1 then s.2.foldl (fun r b => post b r) (leaf s.1) else d

/-- The descent from an arbitrary stack, against the reference semantics. -/
private theorem descend_foldl (base : β → Bool) (leaf : β → γ) (pre : β → β)
    (post : β → γ → γ) (n : ℕ) (b : β) (s : List β) (t : β × List β)
    (ht : t = loopFuel (fun s => base s.1) (fun s => (pre s.1, s.1 :: s.2)) n (b, s)) :
    (if base t.1 then some (t.2.foldl (fun r b => post b r) (leaf t.1)) else none) =
      (linRecOpt base leaf pre post n b).map (fun r => s.foldl (fun r b => post b r) r) := by
  induction n generalizing b s t with
  | zero =>
    subst ht
    cases h : base b <;> simp [linRecOpt, h]
  | succ n ih =>
    rw [loopFuel_succ] at ht
    cases h : base b
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht
      rw [ih (pre b) (b :: s) t ht]
      simp [linRecOpt, h, Option.map_map, Function.comp_def]
    · simp only [h, ↓reduceIte] at ht
      subst ht
      simp [linRecOpt, h]

/-- `linRecFuel` is the reference semantics `linRecOpt`, with the default when the fuel runs
out. -/
theorem linRecFuel_eq_getD (d : γ) (base : β → Bool) (leaf : β → γ) (pre : β → β)
    (post : β → γ → γ) (n : ℕ) (b : β) :
    linRecFuel d base leaf pre post n b = (linRecOpt base leaf pre post n b).getD d := by
  have h := descend_foldl base leaf pre post n b [] _ rfl
  simp only [List.foldl_nil, Option.map_id'] at h
  rw [← h, linRecFuel, linRecDescend]
  split <;> rfl

/-- The reference semantics computes any function satisfying the recursion equation, when a
measure that decreases along `pre` is bounded by the fuel. The equation and the measure are only
needed on a domain closed under `pre` at frames that are not base frames. -/
theorem linRecOpt_eq_some_of_measure {base : β → Bool} {leaf : β → γ} {pre : β → β}
    {post : β → γ → γ} {f : β → γ} (dom : β → Prop) (measure : β → ℕ)
    (hdom : ∀ b, dom b → base b = false → dom (pre b))
    (hdecrease : ∀ b, dom b → base b = false → measure (pre b) < measure b)
    (hf : ∀ b, dom b → f b = if base b then leaf b else post b (f (pre b))) :
    ∀ n b, dom b → measure b ≤ n → linRecOpt base leaf pre post n b = some (f b) := by
  intro n
  induction n with
  | zero =>
    intro b hb hm
    cases h : base b
    · have := hdecrease b hb h
      omega
    · simp [linRecOpt, h, hf b hb]
  | succ n ih =>
    intro b hb hm
    cases h : base b
    · have := hdecrease b hb h
      simp [linRecOpt, h, hf b hb, ih (pre b) (hdom b hb h) (by omega)]
    · simp [linRecOpt, h, hf b hb]

/-- **Correctness of `linRecFuel`.** It computes any function satisfying the recursion
equation, when a measure that decreases along `pre` is bounded by the fuel. -/
theorem linRecFuel_eq_of_measure (d : γ) {base : β → Bool} {leaf : β → γ} {pre : β → β}
    {post : β → γ → γ} {f : β → γ} (dom : β → Prop) (measure : β → ℕ)
    (hdom : ∀ b, dom b → base b = false → dom (pre b))
    (hdecrease : ∀ b, dom b → base b = false → measure (pre b) < measure b)
    (hf : ∀ b, dom b → f b = if base b then leaf b else post b (f (pre b)))
    {n : ℕ} {b : β} (hb : dom b) (hn : measure b ≤ n) :
    linRecFuel d base leaf pre post n b = f b := by
  rw [linRecFuel_eq_getD, linRecOpt_eq_some_of_measure dom measure hdom hdecrease hf n b hb hn,
    Option.getD_some]

/-- `linRecFuel` as a fold over a guarded stack: the fold is empty if the descent did not reach
a base frame. This is the form computed by `linRecFuelWith_spec`. -/
private theorem linRecFuel_eq_foldl (d : γ) (base : β → Bool) (leaf : β → γ) (pre : β → β)
    (post : β → γ → γ) (n : ℕ) (b : β) :
    linRecFuel d base leaf pre post n b =
      (if base (linRecDescend base pre n b).1 then (linRecDescend base pre n b).2 else []).foldl
        (fun r b => post b r)
        (if base (linRecDescend base pre n b).1 then leaf (linRecDescend base pre n b).1
          else d) := by
  simp only [linRecFuel]
  split <;> rfl

/-- `IsDescent base pre top c s`: the stack `s = [b₁, …, bₖ]` (innermost first) was pushed by
descending from `top` to `c`: `pre b₁ = c`, `pre bᵢ₊₁ = bᵢ`, no `bᵢ` is a base frame, and
`bₖ = top` (`c = top` if `s` is empty). -/
private def IsDescent (base : β → Bool) (pre : β → β) (top : β) : β → List β → Prop
  | c, [] => c = top
  | c, b :: s => pre b = c ∧ base b = false ∧ IsDescent base pre top b s

end LinRec

section LinRecSpec

variable {α β γ π : Type} {encIn : α ↪ List Bool} {encFrame : β ↪ List Bool}
  {encRes : γ ↪ List Bool} {encPar : π ↪ List Bool}

/-- The drop of a list at a prefix followed by `value`. -/
private theorem drop_of_prefix_append {l consumed : List β} {value : β}
    (h : consumed ++ [value] <+: l) :
    l.drop consumed.length = value :: l.drop (consumed ++ [value]).length := by
  obtain ⟨t, rfl⟩ := h
  simp

/-- **Linear recursion bounded by a unary budget**, with a captured parameter. The recursion
`f b = if base b then leaf b else post b (f (pre b))` runs from the frame `init x` with fuel
`fuel x` (`linRecFuel`, default `d`).

* Frames: `frameInv x b` holds at `init x` and passes from a frame `b` that is not a base frame
  to `pre b`. Frames satisfying it are bounded by a polynomial `size x`.
* Partial results: `resInv x b r` says that `r` is a result for the frame `b`. It holds for the
  leaves of base frames and passes through `post`. Results satisfying it are bounded by `size x`.
* Termination: on valid inputs, a measure on frames bounded by `fuel x` at `init x` strictly
  decreases from a frame `b` that is not a base frame to `pre b`.

Then the recursion is polynomial-time, and on valid inputs its value is a result for `init x`.
To compute a given function `f`, take `resInv x b r := r = f b`. The step certificates must be
uniform in the parameter. -/
theorem linRecFuelWith_spec {par : α → π} {fuel : α → ℕ} {init : α → β} (d : γ)
    {base : π → β → Bool} {leaf : π → β → γ} {pre : π → β → β} {post : π → β → γ → γ}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encFrame)
    (hbase : ComputableInPolyTime (fun p : π × β => base p.1 p.2) (encPair encPar encFrame)
      encBool)
    (hleaf : ComputableInPolyTime (fun p : π × β => leaf p.1 p.2) (encPair encPar encFrame)
      encRes)
    (hpre : ComputableInPolyTime (fun p : π × β => pre p.1 p.2) (encPair encPar encFrame)
      encFrame)
    (hpost : ComputableInPolyTime (fun p : (π × β) × γ => post p.1.1 p.1.2 p.2)
      (encPair (encPair encPar encFrame) encRes) encRes)
    (valid : α → Prop) (frameInv : α → β → Prop) (measure : α → β → ℕ)
    (resInv : α → β → γ → Prop)
    (hinitInv : ∀ x, frameInv x (init x))
    (hpreInv : ∀ x b, frameInv x b → base (par x) b = false → frameInv x (pre (par x) b))
    (hmeasure : ∀ x, valid x → measure x (init x) ≤ fuel x)
    (hdecrease : ∀ x b, valid x → frameInv x b → base (par x) b = false →
      measure x (pre (par x) b) < measure x b)
    (hleafInv : ∀ x b, frameInv x b → base (par x) b = true → resInv x b (leaf (par x) b))
    (hpostInv : ∀ x b r, frameInv x b → base (par x) b = false → resInv x (pre (par x) b) r →
      resInv x b (post (par x) b r))
    {size : α → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hframeBound : ∀ x b, frameInv x b → (encFrame b).length ≤ size x)
    (hresBound : ∀ x b r, frameInv x b → resInv x b r → (encRes r).length ≤ size x) :
    ComputableInPolyTime (fun x => linRecFuel d (base (par x)) (leaf (par x)) (pre (par x))
        (post (par x)) (fuel x) (init x)) encIn encRes ∧
      ∀ x, valid x → resInv x (init x) (linRecFuel d (base (par x)) (leaf (par x))
        (pre (par x)) (post (par x)) (fuel x) (init x)) := by
  -- the descent, as a loop on `(frame, stack)`
  have hdoneC : ComputableInPolyTime (fun q : π × (β × List β) => base q.1 q.2.1)
      (encPair encPar (encPair encFrame (encList encFrame))) encBool :=
    hbase.comp' ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst')
  have hstepC : ComputableInPolyTime
      (fun q : π × (β × List β) => (pre q.1 q.2.1, q.2.1 :: q.2.2))
      (encPair encPar (encPair encFrame (encList encFrame)))
      (encPair encFrame (encList encFrame)) :=
    (hpre.comp' ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).fst')).prod
      ((ComputableInPolyTime.cons encFrame).comp'
        ((ComputableInPolyTime.snd _ _).fst'.prod (ComputableInPolyTime.snd _ _).snd'))
  have hinitC : ComputableInPolyTime (fun x => (init x, ([] : List β))) encIn
      (encPair encFrame (encList encFrame)) :=
    hinit.prod (ComputableInPolyTime.const _)
  obtain ⟨hD, hDspec₀⟩ := loopFuelWith_spec (done := fun p s => base p s.1)
    (step := fun p s => (pre p s.1, s.1 :: s.2)) hpar hfuel hinitC hdoneC hstepC valid
    (fun x i s => frameInv x s.1 ∧ (∀ b ∈ s.2, frameInv x b) ∧
      IsDescent (base (par x)) (pre (par x)) (init x) s.1 s.2 ∧ s.2.length = i)
    (fun x s => measure x s.1)
    (fun x => ⟨hinitInv x, by simp, by simp [IsDescent], rfl⟩)
    (fun x i s _ ⟨h1, h2, h3, h4⟩ hb => by
      refine ⟨hpreInv x _ h1 hb, ?_, ⟨rfl, hb, h3⟩, by simp [h4]⟩
      intro b hb'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact h1
      · exact h2 b hb')
    hmeasure (fun x i s hv ⟨h1, _⟩ hb => hdecrease x _ hv h1 hb)
    (size := fun x => 2 * size x + 1 + fuel x * (2 * size x + 1))
    ((((PolyBounded.const 2).mul hsize).add (PolyBounded.const 1)).add
      (hfuel.polyBounded.mul (((PolyBounded.const 2).mul hsize).add (PolyBounded.const 1))))
    (fun x i s hi ⟨h1, h2, _, h4⟩ => by
      have hl := length_encList_le encFrame s.2 (fun b hb => hframeBound x b (h2 b hb))
      have hm : s.2.length * (2 * size x + 1) ≤ fuel x * (2 * size x + 1) :=
        Nat.mul_le_mul_right _ (h4 ▸ hi)
      have := hframeBound x _ h1
      rw [length_encPair]
      omega)
  have hDspec : ∀ x, (∃ i ≤ fuel x,
      let s := linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)
      frameInv x s.1 ∧ (∀ b ∈ s.2, frameInv x b) ∧
        IsDescent (base (par x)) (pre (par x)) (init x) s.1 s.2 ∧ s.2.length = i) ∧
      (valid x →
        base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1 = true) :=
    hDspec₀
  -- the ascent, as a fold over the stack when the descent reached a base frame
  have hbaseD : ComputableInPolyTime
      (fun x => base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1)
      encIn encBool :=
    hbase.comp' (hpar.prod hD.fst')
  have hL : ComputableInPolyTime
      (fun x => if base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1
        then (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).2 else [])
      encIn (encList encFrame) :=
    ComputableInPolyTime.ite hbaseD hD.snd' (ComputableInPolyTime.const _)
  have hI : ComputableInPolyTime
      (fun x => if base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1
        then leaf (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1
        else d)
      encIn encRes :=
    ComputableInPolyTime.ite hbaseD (hleaf.comp' (hpar.prod hD.fst'))
      (ComputableInPolyTime.const _)
  have hF : ComputableInPolyTime (fun q : (π × γ) × β => post q.1.1 q.2 q.1.2)
      (encPair (encPair encPar encRes) encFrame) encRes :=
    hpost.comp' (((ComputableInPolyTime.fst _ _).fst'.prod
      (ComputableInPolyTime.snd _ _)).prod (ComputableInPolyTime.fst _ _).snd')
  have hfold := ComputableInPolyTime.foldlWith_spec (encA := encFrame)
    (encL := encList encFrame) (step := fun p r b => post p b r) hpar hL hI hF
    (fun x consumed r =>
      (base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1 = true ∧
        ∃ b, frameInv x b ∧ resInv x b r ∧ IsDescent (base (par x)) (pre (par x)) (init x) b
          ((linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).2.drop
            consumed.length)) ∨
      (base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1 = false ∧
        r = d))
    (fun x => by
      obtain ⟨⟨i, _, h1, _, h3, _⟩, _⟩ := hDspec x
      cases h : base (par x) (linRecDescend (base (par x)) (pre (par x)) (fuel x) (init x)).1
      · exact Or.inr ⟨rfl, by simp⟩
      · refine Or.inl ⟨rfl, _, h1, ?_, by simpa using h3⟩
        simpa [h] using hleafInv x _ h1 h)
    (fun x consumed r value hprefix hr => by
      obtain ⟨⟨i, _, _, h2, _, _⟩, _⟩ := hDspec x
      rcases hr with ⟨hc, b, hb, hrb, hdesc⟩ | ⟨hc, rfl⟩
      · simp only [hc, ↓reduceIte] at hprefix
        rw [drop_of_prefix_append hprefix] at hdesc
        obtain ⟨hpv, hbv, hdesc⟩ := hdesc
        have hfv := h2 value (hprefix.subset (by simp))
        refine Or.inl ⟨hc, value, hfv, ?_, hdesc⟩
        exact hpostInv x value r hfv hbv (hpv ▸ hrb)
      · simp [hc] at hprefix)
    (size := fun x => size x + (encRes d).length) (hsize.add (PolyBounded.const _))
    (fun x consumed r _ hr => by
      rcases hr with ⟨_, b, hb, hrb, _⟩ | ⟨_, rfl⟩
      · exact (hresBound x b r hb hrb).trans (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _)
  have heq (x : α) := linRecFuel_eq_foldl d (base (par x)) (leaf (par x)) (pre (par x))
    (post (par x)) (fuel x) (init x)
  refine ⟨?_, fun x hv => ?_⟩
  · rw [funext heq]
    exact hfold.1
  · rw [heq]
    have hc := (hDspec x).2 hv
    rcases hfold.2 x with ⟨_, b, _, hrb, hdesc⟩ | ⟨hc', _⟩
    · simp only [hc, ↓reduceIte, List.drop_length] at hdesc hrb ⊢
      simp only [IsDescent] at hdesc
      exact hdesc ▸ hrb
    · exact absurd (hc'.symm.trans hc) (by simp)

/-- **Linear recursion bounded by a unary budget**, without a captured parameter. See
`linRecFuelWith_spec`. -/
theorem linRecFuel_spec {fuel : α → ℕ} {init : α → β} (d : γ)
    {base : β → Bool} {leaf : β → γ} {pre : β → β} {post : β → γ → γ}
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encFrame)
    (hbase : ComputableInPolyTime base encFrame encBool)
    (hleaf : ComputableInPolyTime leaf encFrame encRes)
    (hpre : ComputableInPolyTime pre encFrame encFrame)
    (hpost : ComputableInPolyTime (fun p : β × γ => post p.1 p.2) (encPair encFrame encRes)
      encRes)
    (valid : α → Prop) (frameInv : α → β → Prop) (measure : α → β → ℕ)
    (resInv : α → β → γ → Prop)
    (hinitInv : ∀ x, frameInv x (init x))
    (hpreInv : ∀ x b, frameInv x b → base b = false → frameInv x (pre b))
    (hmeasure : ∀ x, valid x → measure x (init x) ≤ fuel x)
    (hdecrease : ∀ x b, valid x → frameInv x b → base b = false →
      measure x (pre b) < measure x b)
    (hleafInv : ∀ x b, frameInv x b → base b = true → resInv x b (leaf b))
    (hpostInv : ∀ x b r, frameInv x b → base b = false → resInv x (pre b) r →
      resInv x b (post b r))
    {size : α → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hframeBound : ∀ x b, frameInv x b → (encFrame b).length ≤ size x)
    (hresBound : ∀ x b r, frameInv x b → resInv x b r → (encRes r).length ≤ size x) :
    ComputableInPolyTime (fun x => linRecFuel d base leaf pre post (fuel x) (init x))
        encIn encRes ∧
      ∀ x, valid x → resInv x (init x) (linRecFuel d base leaf pre post (fuel x) (init x)) :=
  linRecFuelWith_spec (encPar := encBool) (par := fun _ => false) (base := fun _ => base)
    (leaf := fun _ => leaf) (pre := fun _ => pre) (post := fun _ => post) d
    (ComputableInPolyTime.const false) hfuel hinit
    (hbase.comp (ComputableInPolyTime.snd encBool encFrame))
    (hleaf.comp (ComputableInPolyTime.snd encBool encFrame))
    (hpre.comp (ComputableInPolyTime.snd encBool encFrame))
    (hpost.comp' ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))
    valid frameInv measure resInv hinitInv hpreInv hmeasure hdecrease hleafInv hpostInv hsize
    hframeBound hresBound

end LinRecSpec

/-! ### Example: the sum of a list, by recursion with a unary budget as fuel -/

section Example

/-- The sum of a list is at most the length of its unary encoding. -/
private theorem sum_le_length_encList (l : List ℕ) : l.sum ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.sum_cons, encList_cons, List.length_append, length_frame,
      encUnary_apply, List.length_replicate]; omega

/-- **Worked example.** A toy instance `(budget, l)`, valid when `l.length ≤ budget`, computes
`l.sum` by the recursion `f l = if l = [] then 0 else l.head + f l.tail`, with the budget as
fuel. Frames are suffixes of `l`, partial results are their sums, and the measure is the length
of the frame. -/
theorem linRecFuel_example_sum : ∃ alg : ℕ × List ℕ → ℕ,
    ComputableInPolyTime alg (encPair encUnary (encList encUnary)) encUnary ∧
      ∀ x, x.2.length ≤ x.1 → alg x = x.2.sum := by
  have hpost : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.headD 0 + p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
    polytime
  have h := linRecFuel_spec (encIn := encPair encUnary (encList encUnary))
    (encFrame := encList encUnary) (encRes := encUnary)
    (fuel := fun x : ℕ × List ℕ => x.1) (init := fun x => x.2) 0
    (base := List.isEmpty) (leaf := fun _ => 0) (pre := List.tail)
    (post := fun b r => b.headD 0 + r)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.listIsEmpty' _) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.listTail _) hpost
    (fun x => x.2.length ≤ x.1) (fun x b => b <:+ x.2) (fun _ b => b.length)
    (fun _ b r => r = b.sum)
    (fun x => List.suffix_refl _)
    (fun x b hb _ => (List.tail_suffix b).trans hb)
    (fun x hx => hx)
    (fun x b _ _ hb => by cases b <;> simp_all)
    (fun x b _ hb => by cases b <;> simp_all)
    (fun x b r _ hb hr => by cases b <;> simp_all)
    (size := fun x => (encPair encUnary (encList encUnary) x).length) PolyBounded.self
    (fun x b hb => (length_encList_sublist _ hb.sublist).trans
      (length_le_encPair_right encUnary _ x))
    (fun x b r hb hr => by
      subst hr
      simpa using (sum_le_length_encList b).trans ((length_encList_sublist _ hb.sublist).trans
        (length_le_encPair_right encUnary _ x)))
  exact ⟨_, h.1, h.2⟩

/-- **Worked example of a loop.** A toy instance `(budget, l)`, valid when `l.length ≤ budget`,
computes `l.dropWhile (· == 0)` by dropping the head until the list is empty or starts with a
nonzero entry, for at most `budget` rounds. States are suffixes of `l` with the same answer, and
the measure is their length. -/
theorem loopFuel_example_dropZeros : ∃ alg : ℕ × List ℕ → List ℕ,
    ComputableInPolyTime alg (encPair encUnary (encList encUnary)) (encList encUnary) ∧
      ∀ x, x.2.length ≤ x.1 → alg x = x.2.dropWhile (· == 0) := by
  have hdone : ComputableInPolyTime (fun s : List ℕ => s.isEmpty || s.headD 0 != 0)
      (encList encUnary) encBool := by
    polytime
  have h := loopFuel_spec (encIn := encPair encUnary (encList encUnary))
    (encState := encList encUnary) (budget := fun x : ℕ × List ℕ => x.1) (init := fun x => x.2)
    (done := fun s => s.isEmpty || s.headD 0 != 0) (step := List.tail)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) hdone
    (ComputableInPolyTime.listTail _)
    (fun x => x.2.length ≤ x.1)
    (fun x _ s => s <:+ x.2 ∧ s.dropWhile (· == 0) = x.2.dropWhile (· == 0))
    (fun _ s => s.length)
    (fun x => ⟨List.suffix_refl _, rfl⟩)
    (fun x i s _ ⟨hs, he⟩ hd => ⟨(List.tail_suffix s).trans hs, by
      cases s with
      | nil => simp at hd
      | cons a t => simp_all⟩)
    (fun x hx => hx)
    (fun x i s _ _ hd => by cases s <;> simp_all)
    (size := fun x => (encPair encUnary (encList encUnary) x).length) PolyBounded.self
    (fun x i s _ ⟨hs, _⟩ => (length_encList_sublist _ hs.sublist).trans
      (length_le_encPair_right encUnary _ x))
  refine ⟨_, h.1, fun x hx => ?_⟩
  obtain ⟨⟨i, _, _, he⟩, hd⟩ := h.2 x
  have hd := hd hx
  rw [← he]
  revert hd
  generalize loopFuel _ _ _ _ = s
  cases s <;> simp_all

end Example

end GroupIso
