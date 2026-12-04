import GroupIso.Algo.Budget

/-!
# A fuelled machine for recursion with continuations

Not a section of the paper: the execution model of `rewrite:common-algorithm`. A call of that algorithm does local work and then makes recursive calls one after the
other, each depending on the answers of the earlier ones: the fibre call of R1 needs the answer of
the quotient call, and in R3 each coset case is a quotient call followed by a fibre call
(`rewrite:step-flag`, `rewrite:common-algorithm`). Such a recursion is run here as a machine with an explicit stack
of continuations, with a unary budget as fuel (`GroupIso.loopFuel`).

A local step is given by two functions on *frames* `F`:

* `start par f` for a new call `f`;
* `resume par k a` for a continuation `k` receiving the answer `a` of the call it waited for.

Each returns a `Res F A`: `(none, a)` returns the answer `a`; `(some (c, k), _)` calls `c` and
pushes the continuation `k`. A watchdog `okF`/`okA` tests every frame and answer that enters the
machine; a failed test, like exhausted fuel, ends the run with a default answer. The watchdog makes
the machine polynomial-time on every input (`run_polyTime`); on valid runs it never fires.

## Main results

* `GroupIso.Deg2.Alg.run_correct`: Hoare-style correctness. A precondition `Pre` on new calls, a
  precondition `RPre` on continuations with the answer they receive, a postcondition `Q`, and a
  potential `pot` that pays for the children of each step (`Rules`) give the postcondition of the
  root, when the fuel exceeds the potential of the root. This is the counting argument of
  `transport:tree` in the form of a machine invariant.
* `GroupIso.Deg2.Alg.run_polyTime`: if the local steps and the watchdog are polynomial-time and
  the watchdog bounds the frames and answers it accepts by a polynomial in the input, the run is
  polynomial-time.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- The result of a local step: `(none, a)` returns `a`; `(some (c, k), _)` calls `c`, to be
resumed through the continuation `k`. -/
abbrev Res (F A : Type) := Option (F × F) × A

/-- The states of the machine: the stack of continuations, the frame to start (`none` when the
last component is an answer being returned), and the answer. -/
abbrev MState (F A : Type) := List F × Option F × A

section Defs

variable {π F A : Type} (start : π → F → Res F A) (resume : π → F → A → Res F A)
  (okF : π → F → Bool) (okA : π → A → Bool) (dflt : A)

/-- The state after a failed watchdog test: done, with the default answer. -/
def failS : MState F A := ([], none, dflt)

/-- Enter the result `r` of a local step, on the stack `stk`. -/
def post (par : π) (stk : List F) (r : Res F A) : MState F A :=
  r.1.elim (if okA par r.2 then (stk, none, r.2) else failS dflt)
    (fun ck => if okF par ck.1 && okF par ck.2 then (ck.2 :: stk, some ck.1, dflt)
      else failS dflt)

/-- Return the answer of the state `s` to its top continuation (no change if the stack is
empty). -/
def mreturn (par : π) (s : MState F A) : MState F A :=
  s.1.head?.elim s fun k => post okF okA dflt par s.1.tail (resume par k s.2.2)

/-- One step of the machine: start the current frame, or return the answer to the top
continuation. -/
def mstep (par : π) (s : MState F A) : MState F A :=
  s.2.1.elim (mreturn resume okF okA dflt par s) fun f => post okF okA dflt par s.1 (start par f)

/-- The machine is done when the stack is empty and an answer is being returned. -/
def mdone (s : MState F A) : Bool := s.1.isEmpty && !s.2.1.isSome

/-- The initial state for the root frame `f`. -/
def minit (par : π) (f : F) : MState F A := if okF par f then ([], some f, dflt) else failS dflt

/-- **The run**: at most `fuel` steps of the machine from the root frame `f`, and its answer. -/
def run (par : π) (fuel : ℕ) (f : F) : A :=
  (loopFuel mdone (mstep start resume okF okA dflt par) fuel (minit okF dflt par f)).2.2

end Defs

/-! ### Correctness -/

section Correct

variable {π F A : Type} {start : π → F → Res F A} {resume : π → F → A → Res F A}
  {okF : π → F → Bool} {okA : π → A → Bool} {dflt : A} {par : π}

variable (start resume okF okA par) in
/-- The rules of the Hoare-style correctness argument. `Pre f`: `f` is a valid call. `RPre k a`:
`k` is a valid continuation receiving `a`. `Q f a`: `a` is a correct answer for the call that `f`
represents (for a continuation, the call it belongs to). `pot`: a potential; the children of a
step and the continuation have smaller total potential. Every frame and answer passed to the
machine passes the watchdog. -/
structure Rules (Pre : F → Prop) (RPre : F → A → Prop) (Q : F → A → Prop) (pot : F → ℕ) :
    Prop where
  start_ret : ∀ f, Pre f → (start par f).1 = none →
    okA par (start par f).2 = true ∧ Q f (start par f).2
  start_call : ∀ f c k, Pre f → (start par f).1 = some (c, k) →
    okF par c = true ∧ okF par k = true ∧ Pre c ∧ (∀ a, Q c a → RPre k a) ∧
      (∀ a, Q k a → Q f a) ∧ pot c + pot k + 2 ≤ pot f
  resume_ret : ∀ k a, RPre k a → (resume par k a).1 = none →
    okA par (resume par k a).2 = true ∧ Q k (resume par k a).2
  resume_call : ∀ k a c k', RPre k a → (resume par k a).1 = some (c, k') →
    okF par c = true ∧ okF par k' = true ∧ Pre c ∧ (∀ a', Q c a' → RPre k' a') ∧
      (∀ a', Q k' a' → Q k a') ∧ pot c + pot k' + 2 ≤ pot k

variable {Pre : F → Prop} {RPre : F → A → Prop} {Q : F → A → Prop} {pot : F → ℕ}

variable (RPre Q) in
/-- The stack `stk` passes an answer satisfying `P` up to an answer satisfying `Qr`. -/
def Chain (Qr : A → Prop) : (A → Prop) → List F → Prop
  | P, [] => ∀ a, P a → Qr a
  | P, k :: rest => (∀ a, P a → RPre k a) ∧ Chain Qr (Q k) rest

theorem Chain.mono {Qr : A → Prop} {P P' : A → Prop} (hP : ∀ a, P' a → P a) :
    ∀ {stk : List F}, Chain RPre Q Qr P stk → Chain RPre Q Qr P' stk
  | [], h => fun a ha => h a (hP a ha)
  | _ :: _, h => ⟨fun a ha => h.1 a (hP a ha), h.2⟩

variable (Pre RPre Q) in
/-- The machine invariant for the root postcondition `Qr`. -/
def Inv (Qr : A → Prop) : MState F A → Prop
  | (stk, some f, _) => Pre f ∧ Chain RPre Q Qr (Q f) stk
  | ([], none, a) => Qr a
  | (k :: rest, none, a) => RPre k a ∧ Chain RPre Q Qr (Q k) rest

variable (pot) in
/-- The potential of a state: the potentials of its frames, plus one per frame. -/
def measure (s : MState F A) : ℕ :=
  s.2.1.elim 0 (fun f => pot f + 1) + (s.1.map fun k => pot k + 1).sum

/-- Entering the result of a step from a valid frame `f` (or continuation `f` with its answer)
preserves the invariant and decreases the potential. -/
theorem post_inv {Qr : A → Prop} {f : F} {stk : List F} {r : Res F A}
    (hchain : Chain RPre Q Qr (Q f) stk)
    (hret : r.1 = none → okA par r.2 = true ∧ Q f r.2)
    (hcall : ∀ c k, r.1 = some (c, k) →
      okF par c = true ∧ okF par k = true ∧ Pre c ∧ (∀ a, Q c a → RPre k a) ∧
        (∀ a, Q k a → Q f a) ∧ pot c + pot k + 2 ≤ pot f) :
    Inv Pre RPre Q Qr (post okF okA dflt par stk r) ∧
      measure pot (post okF okA dflt par stk r) < pot f + 1 + (stk.map fun k => pot k + 1).sum := by
  rcases r with ⟨_ | ⟨c, k⟩, a⟩
  · obtain ⟨hok, hQ⟩ := hret rfl
    simp only [post, Option.elim_none, hok, ite_true]
    refine ⟨?_, by simp [measure]⟩
    rcases stk with _ | ⟨k, rest⟩
    · exact hchain a hQ
    · exact ⟨hchain.1 a hQ, hchain.2⟩
  · obtain ⟨hc, hk, hPre, hck, hkf, hpot⟩ := hcall c k rfl
    simp only [post, Option.elim_some, hc, hk, Bool.and_self, ite_true]
    refine ⟨⟨hPre, hck, Chain.mono hkf hchain⟩, ?_⟩
    simp only [measure, Option.elim_some, List.map_cons, List.sum_cons]
    omega

/-- One step from a valid state that is not done preserves the invariant and decreases the
potential. -/
theorem mstep_inv (h : Rules start resume okF okA par Pre RPre Q pot) {Qr : A → Prop}
    (s : MState F A) (hs : Inv Pre RPre Q Qr s) (hd : mdone s = false) :
    Inv Pre RPre Q Qr (mstep start resume okF okA dflt par s) ∧
      measure pot (mstep start resume okF okA dflt par s) < measure pot s := by
  rcases s with ⟨stk, _ | f, a⟩
  · rcases stk with _ | ⟨k, rest⟩
    · simp [mdone] at hd
    · obtain ⟨hk, hchain⟩ := hs
      have := post_inv (okF := okF) (okA := okA) (dflt := dflt) (par := par) (f := k)
        (r := resume par k a) hchain (h.resume_ret k a hk)
        (fun c k' hck => h.resume_call k a c k' hk hck)
      simpa [mstep, mreturn, measure] using this
  · obtain ⟨hf, hchain⟩ := hs
    have := post_inv (okF := okF) (okA := okA) (dflt := dflt) (par := par) (f := f)
      (r := start par f) hchain (h.start_ret f hf) (fun c k hck => h.start_call f c k hf hck)
    simpa [mstep, measure] using this

/-- **Correctness of the run.** Under the rules, if the root `r` is a valid call accepted by the
watchdog and the fuel exceeds its potential, the run returns a correct answer for `r`. -/
theorem run_correct (h : Rules start resume okF okA par Pre RPre Q pot) {r : F} (hr : Pre r)
    (hok : okF par r = true) {fuel : ℕ} (hfuel : pot r + 1 ≤ fuel) :
    Q r (run start resume okF okA dflt par fuel r) := by
  have hinit : minit okF dflt par r = ([], some r, dflt) := by simp [minit, hok]
  have hI : Inv Pre RPre Q (Q r) (minit okF dflt par r) := by
    rw [hinit]; exact ⟨hr, fun a ha => ha⟩
  obtain ⟨hInv, hdone⟩ := loopFuel_done_of_measure (Inv Pre RPre Q (Q r)) (measure pot)
    (fun s hs hd => (mstep_inv h s hs hd).1) (fun s hs hd => (mstep_inv h s hs hd).2)
    fuel (minit okF dflt par r) hI (by rw [hinit]; simpa [measure] using hfuel)
  unfold run
  generalize loopFuel _ _ _ _ = s at hInv hdone
  rcases s with ⟨_ | ⟨k, rest⟩, _ | f, a⟩ <;> simp_all [mdone, Inv]

end Correct

/-! ### Polynomial time -/

section PolyTime

variable {π F A : Type} {encP : π ↪ List Bool} {encF : F ↪ List Bool} {encA : A ↪ List Bool}

/-- The encoding of results. -/
abbrev encRes (encF : F ↪ List Bool) (encA : A ↪ List Bool) : Res F A ↪ List Bool :=
  encPair (encOption (encPair encF encF)) encA

/-- The encoding of machine states. -/
abbrev encMState (encF : F ↪ List Bool) (encA : A ↪ List Bool) : MState F A ↪ List Bool :=
  encPair (encList encF) (encPair (encOption encF) encA)

variable {start : π → F → Res F A} {resume : π → F → A → Res F A}
  {okF : π → F → Bool} {okA : π → A → Bool} {dflt : A}

theorem post_polyTime
    (hokF : ComputableInPolyTime (fun p : π × F => okF p.1 p.2) (encPair encP encF) encBool)
    (hokA : ComputableInPolyTime (fun p : π × A => okA p.1 p.2) (encPair encP encA) encBool) :
    ComputableInPolyTime (fun p : π × List F × Res F A => post okF okA dflt p.1 p.2.1 p.2.2)
      (encPair encP (encPair (encList encF) (encRes encF encA))) (encMState encF encA) := by
  unfold post failS
  polytime

theorem mstep_polyTime
    (hstart : ComputableInPolyTime (fun p : π × F => start p.1 p.2) (encPair encP encF)
      (encRes encF encA))
    (hresume : ComputableInPolyTime (fun p : π × F × A => resume p.1 p.2.1 p.2.2)
      (encPair encP (encPair encF encA)) (encRes encF encA))
    (hokF : ComputableInPolyTime (fun p : π × F => okF p.1 p.2) (encPair encP encF) encBool)
    (hokA : ComputableInPolyTime (fun p : π × A => okA p.1 p.2) (encPair encP encA) encBool) :
    ComputableInPolyTime (fun p : π × MState F A => mstep start resume okF okA dflt p.1 p.2)
      (encPair encP (encMState encF encA)) (encMState encF encA) := by
  have hpost := post_polyTime (dflt := dflt) hokF hokA
  have hret : ComputableInPolyTime (fun p : π × MState F A => mreturn resume okF okA dflt p.1 p.2)
      (encPair encP (encMState encF encA)) (encMState encF encA) := by
    unfold mreturn
    refine ComputableInPolyTime.optionElimWithInput (encB := encF) (by polytime) (by polytime) ?_
    have : ComputableInPolyTime
        (fun q : (π × MState F A) × F => (q.1.1, q.1.2.1.tail, resume q.1.1 q.2 q.1.2.2.2))
        (encPair (encPair encP (encMState encF encA)) encF)
        (encPair encP (encPair (encList encF) (encRes encF encA))) := by
      polytime
    exact hpost.comp this
  have hst : ComputableInPolyTime
      (fun p : (π × MState F A) × F => post okF okA dflt p.1.1 p.1.2.1 (start p.1.1 p.2))
      (encPair (encPair encP (encMState encF encA)) encF) (encMState encF encA) := by
    have : ComputableInPolyTime
        (fun q : (π × MState F A) × F => (q.1.1, q.1.2.1, start q.1.1 q.2))
        (encPair (encPair encP (encMState encF encA)) encF)
        (encPair encP (encPair (encList encF) (encRes encF encA))) := by
      polytime
    exact hpost.comp this
  unfold mstep
  exact ComputableInPolyTime.optionElimWithInput (encB := encF) (by polytime) hret hst

theorem minit_polyTime
    (hokF : ComputableInPolyTime (fun p : π × F => okF p.1 p.2) (encPair encP encF) encBool) :
    ComputableInPolyTime (fun p : π × F => minit okF dflt p.1 p.2) (encPair encP encF)
      (encMState encF encA) := by
  unfold minit failS
  polytime

theorem mdone_polyTime : ComputableInPolyTime (fun p : π × MState F A => mdone p.2)
    (encPair encP (encMState encF encA)) encBool := by
  unfold mdone
  have h1 : ComputableInPolyTime (fun p : π × MState F A => p.2.1.isEmpty)
      (encPair encP (encMState encF encA)) encBool := by polytime
  have h2 : ComputableInPolyTime (fun p : π × MState F A => p.2.2.1.isSome)
      (encPair encP (encMState encF encA)) encBool :=
    ComputableInPolyTime.optionIsSome (encB := encF) (by polytime)
  exact ComputableInPolyTime.bool_and' h1 (ComputableInPolyTime.bool_not.comp h2)

theorem length_encList_le_mul {l : List F} {c : ℕ} (h : ∀ k ∈ l, (encF k).length ≤ c) :
    (encList encF l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- The size invariant of the machine after `i` steps: at most `i` continuations, and every frame
and answer accepted by the watchdog. -/
def SizeInv (okBound : ℕ) (dlen : ℕ) (i : ℕ) (s : MState F A) : Prop :=
  s.1.length ≤ i ∧ (∀ k ∈ s.1, (encF k).length ≤ okBound) ∧
    (∀ f ∈ s.2.1, (encF f).length ≤ okBound) ∧ (encA s.2.2).length ≤ okBound + dlen

theorem length_encMState_le {okBound dlen i : ℕ} {s : MState F A}
    (h : SizeInv (encF := encF) (encA := encA) okBound dlen i s) :
    (encMState encF encA s).length ≤ 2 * ((i + 1) * (2 * okBound + 1)) + 3 * okBound + dlen + 4 := by
  rcases s with ⟨stk, cur, a⟩
  obtain ⟨hlen, hstk, hcur, hans⟩ := h
  dsimp only at hlen hstk hcur hans
  have h1 := length_encList_le_mul hstk
  have h2 : stk.length * (2 * okBound + 1) ≤ (i + 1) * (2 * okBound + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rcases cur with _ | f
  · enc_len
  · have hf := hcur f rfl
    enc_len

variable (start resume okF okA dflt) in
/-- **The run is polynomial-time** when the local steps and the watchdog are, and the watchdog
bounds the frames and answers it accepts by a polynomial in the input. -/
theorem run_polyTime {α : Type} {encIn : α ↪ List Bool} {par : α → π} {fuel : α → ℕ}
    {init : α → F}
    (hpar : ComputableInPolyTime par encIn encP) (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encF)
    (hstart : ComputableInPolyTime (fun p : π × F => start p.1 p.2) (encPair encP encF)
      (encRes encF encA))
    (hresume : ComputableInPolyTime (fun p : π × F × A => resume p.1 p.2.1 p.2.2)
      (encPair encP (encPair encF encA)) (encRes encF encA))
    (hokF : ComputableInPolyTime (fun p : π × F => okF p.1 p.2) (encPair encP encF) encBool)
    (hokA : ComputableInPolyTime (fun p : π × A => okA p.1 p.2) (encPair encP encA) encBool)
    {cap : α → ℕ} (hcap : PolyBounded (fun x => (encIn x).length) cap)
    (hokF_le : ∀ x f, okF (par x) f = true → (encF f).length ≤ cap x)
    (hokA_le : ∀ x a, okA (par x) a = true → (encA a).length ≤ cap x) :
    ComputableInPolyTime (fun x => run start resume okF okA dflt (par x) (fuel x) (init x)) encIn
      encA := by
  have hstep := mstep_polyTime (dflt := dflt) hstart hresume hokF hokA
  have hmi : ComputableInPolyTime (fun x => minit okF dflt (par x) (init x)) encIn
      (encMState encF encA) :=
    (minit_polyTime (encA := encA) (dflt := dflt) hokF).comp (g := fun x => (par x, init x))
      (hpar.prod hinit)
  have hdone := mdone_polyTime (encP := encP) (encF := encF) (encA := encA)
  have hsize : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * ((fuel x + 1) * (2 * cap x + 1)) + 3 * cap x + (encA dflt).length + 4) := by
    have hf : PolyBounded (fun x => (encIn x).length) fuel :=
      hfuel.polyBounded_length.mono fun x => by simp
    exact (((PolyBounded.const 2).mul ((hf.add (.const 1)).mul
      ((((PolyBounded.const 2).mul hcap)).add (.const 1)))).add
      ((PolyBounded.const 3).mul hcap)).add (.const (encA dflt).length) |>.add (.const 4)
  have h := loopFuelWith_spec (encState := encMState encF encA) (par := par) (budget := fuel)
    (init := fun x => minit okF dflt (par x) (init x)) (done := fun _ s => mdone s)
    (step := mstep start resume okF okA dflt) hpar hfuel hmi hdone hstep (fun _ => False)
    (fun x i s => SizeInv (encF := encF) (encA := encA) (cap x) (encA dflt).length i s) (fun _ _ => 0)
    (fun x => by
      unfold minit failS
      split
      · next hok => exact ⟨by simp, by simp, by simpa using hokF_le x _ hok, by simp⟩
      · exact ⟨by simp, by simp, by simp, by simp⟩)
    (fun x i s _ hs hd => by
      obtain ⟨hlen, hstk, hcur, hans⟩ := hs
      have hpost : ∀ (stk : List F) (r : Res F A), stk.length ≤ i →
          (∀ k ∈ stk, (encF k).length ≤ cap x) →
          SizeInv (encF := encF) (encA := encA) (cap x) (encA dflt).length (i + 1)
            (post okF okA dflt (par x) stk r) := by
        intro stk r hl hk
        rcases r with ⟨_ | ⟨c, k⟩, a⟩
        · simp only [post, Option.elim_none, failS]
          split
          · next hok =>
            have := hokA_le x a hok
            exact ⟨by simp; omega, hk, by simp, by dsimp only; omega⟩
          · exact ⟨by simp, by simp, by simp, by simp⟩
        · simp only [post, Option.elim_some, failS]
          split
          · next hok =>
            simp only [Bool.and_eq_true] at hok
            refine ⟨by simp; omega, ?_, by simpa using hokF_le x c hok.1, by simp⟩
            intro k' hk'
            rcases List.mem_cons.1 hk' with rfl | hk'
            · exact hokF_le x _ hok.2
            · exact hk k' hk'
          · exact ⟨by simp, by simp, by simp, by simp⟩
      rcases s with ⟨stk, _ | f, a⟩
      · rcases stk with _ | ⟨k, rest⟩
        · simp [mdone] at hd
        · exact hpost rest _ (by simp at hlen; omega) fun k' hk' =>
            hstk k' (List.mem_cons_of_mem _ hk')
      · exact hpost stk _ hlen hstk)
    (fun _ h => h.elim) (fun _ _ _ h => h.elim) hsize
    (fun x i s hi hs => (length_encMState_le hs).trans (by
      have := Nat.mul_le_mul_right (2 * cap x + 1) (Nat.add_le_add_right hi 1)
      omega))
  exact (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h.1)

end PolyTime

end GroupIso.Deg2.Alg
