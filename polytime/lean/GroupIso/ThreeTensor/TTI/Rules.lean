import GroupIso.ThreeTensor.TTI.Correct

/-!
# The rules of the machine for the recursive tensor comparison

`tensor:algorithm`, `tensor:cost-recursion` (`tensor:algorithm-correctness`,
`tensor:algorithm-running-time`). Given the specification of the local step (`StepsOK`) and the
size bounds of the watchdog (`SizeHyp`), the machine steps `startF`, `resumeF` satisfy the rules
of the machine (`GroupIso.Deg2.Alg.Rules`) for

* new calls: calls satisfying the invariant `Inv`, with postcondition `PostT`;
* continuations: the context of a plan (`Ctx`, `AccInv`);
* the potential `potF`.

Hence (`solve_correct`) the machine returns the complete transporter of every call satisfying
`Inv` whose potential is below the fuel.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Res Rules run_correct SgOK grp tr cmOf)

variable (R : TRoot) (S : Steps) (Inv : CallSt → Prop) (pot : CallSt → ℕ)

/-- **The specification of the local work** for the root parameters `R`, the invariant `Inv` and
the potential `pot`: calls satisfying `Inv` are well formed, the local step is correct on them,
and the generating sets are succinct. -/
structure StepsOK : Prop where
  ok : ∀ f, Inv f → CallOK R f
  loc : ∀ f, Inv f → LocOK R Inv pot S.fib f (S.loc f)
  sg : SgOK S.sg
  m_le : R.m ≤ R.L

/-- **The size bounds of the watchdog**: frames of valid calls and continuations, and answers,
are accepted. -/
structure SizeHyp (cap : ℕ) : Prop where
  call : ∀ f, Inv f → frameLen (f, none) ≤ cap
  ans : ∀ out, SmallAnsT R out → ansLen out ≤ cap
  cont : ∀ f j ph acc, Inv f → j ≤ pot f → (∀ a, ph = some a → ∃ σ, PermRep R.m a σ) →
    SmallAnsT R acc → frameLen (f, some (j, ph, acc)) ≤ cap

/-- New calls: calls satisfying the invariant. -/
def PreF (fr : TFrame) : Prop := fr.2 = none ∧ Inv fr.1

/-- The answer of a frame: a complete answer for its call. -/
def QF (fr : TFrame) (out : TransOut) : Prop := PostT R fr.1 out

/-- Continuations receiving an answer `a`: the coset `j` waits for a complete answer of its
quotient call (phase `none`) or of its fibre call after the quotient answer `(a_j, gs)` (phase
`some a_j`). -/
def RPreF (fr : TFrame) (a : TransOut) : Prop :=
  match fr.2 with
  | none => False
  | some k => Ctx R S Inv pot fr.1 ∧ k.1 < (planOf S fr.1).1.length ∧ AccInv R S fr.1 k.1 k.2.2 ∧
      (k.2.1 = none → PostT R (plQ fr.1 (planOf S fr.1) k.1) a) ∧
      ∀ aj, k.2.1 = some aj → ∃ gs, PostT R (plQ fr.1 (planOf S fr.1) k.1) (some (aj, gs)) ∧
        PostT R (S.fib (fr.1, k.1, (aj, gs))) a

variable (cap : ℕ)

/-- A result of a machine step satisfies the rules, for the postcondition `Qp` and the potential
`P0` of the frame it comes from. -/
def StepOK (Qp : TransOut → Prop) (P0 : ℕ) (r : Res TFrame TransOut) : Prop :=
  (r.1 = none → okAns cap r.2 = true ∧ Qp r.2) ∧
  ∀ c k, r.1 = some (c, k) → okFr cap c = true ∧ okFr cap k = true ∧ PreF Inv c ∧
    (∀ a, QF R c a → RPreF R S Inv pot k a) ∧ (∀ a, QF R k a → Qp a) ∧
      potF R S pot c + potF R S pot k + 2 ≤ P0

variable {R S Inv pot cap}

theorem okFr_of_le {fr : TFrame} (h : frameLen fr ≤ cap) : okFr cap fr = true := by
  simp [okFr, h]

theorem okAns_of_le {out : TransOut} (h : ansLen out ≤ cap) : okAns cap out = true := by
  simp [okAns, h]

theorem stepOK_ret (hsz : SizeHyp R Inv pot cap) {Qp : TransOut → Prop} {P0 : ℕ} {out : TransOut}
    (hQ : Qp out) (hs : SmallAnsT R out) :
    StepOK R S Inv pot cap Qp P0 (none, out) :=
  ⟨fun _ => ⟨okAns_of_le (hsz.ans out hs), hQ⟩, fun c k h => by cases h⟩

variable {f : CallSt} {j : ℕ}

theorem len_le_pot (hc : Ctx R S Inv pot f) : (planOf S f).1.length ≤ pot f := by
  have := (WP_spec R hc.pot).2.2
  nlinarith

theorem potF_cont (ph : Option (List ℕ)) (acc : TransOut) :
    potF R S pot (f, some (j, ph, acc)) =
      (if ph.isSome then 0 else (WP R pot S.fib f (planOf S f)).2 + 2) +
        ((planOf S f).1.length - j - 1) *
          ((WP R pot S.fib f (planOf S f)).1 + (WP R pot S.fib f (planOf S f)).2 + 4) := by
  simp [potF]

/-- Calling the quotient call of the coset `j`. -/
theorem stepOK_callQ (hsz : SizeHyp R Inv pot cap) (hc : Ctx R S Inv pot f)
    (hj : j < (planOf S f).1.length) {acc : TransOut} (hacc : AccInv R S f j acc)
    {P0 : ℕ} (hP : ((planOf S f).1.length - j) *
      ((WP R pot S.fib f (planOf S f)).1 + (WP R pot S.fib f (planOf S f)).2 + 4) ≤ P0) :
    StepOK R S Inv pot cap (PostT R f) P0 (callQ S f j acc) := by
  refine ⟨fun h => by simp [callQ] at h, fun c k h => ?_⟩
  simp only [callQ, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hq := hc.split.quot j hj
  refine ⟨okFr_of_le (hsz.call _ hq.1), okFr_of_le (hsz.cont f j none acc hc.inv
      ((hj.trans_le (len_le_pot hc)).le) (fun _ h => by simp at h)
      (smallAns_of_accInv hacc)), ⟨rfl, hq.1⟩, fun a ha => ?_, fun a ha => ha, ?_⟩
  · exact ⟨hc, hj, hacc, fun _ => ha, fun _ h => by simp at h⟩
  · have h1 := (WP_spec R hc.pot).1 j hj
    rw [potF_cont]
    simp only [potF, Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have e : (planOf S f).1.length - j = ((planOf S f).1.length - j - 1) + 1 := by omega
    rw [e, Nat.add_mul, one_mul] at hP
    omega

/-- After the coset `j`: the next coset, or the combined answer. -/
theorem stepOK_nextC (hsz : SizeHyp R Inv pot cap) (hc : Ctx R S Inv pot f)
    (hj : j < (planOf S f).1.length) {acc : TransOut} (hacc : AccInv R S f (j + 1) acc)
    {P0 : ℕ} (hP : ((planOf S f).1.length - j - 1) *
      ((WP R pot S.fib f (planOf S f)).1 + (WP R pot S.fib f (planOf S f)).2 + 4) ≤ P0) :
    StepOK R S Inv pot cap (PostT R f) P0 (nextC S f j acc) := by
  unfold nextC
  split_ifs with hj1
  · exact stepOK_callQ hsz hc hj1 hacc (by rwa [Nat.sub_sub] at hP)
  · have hk : j + 1 = (planOf S f).1.length := by omega
    rw [hk] at hacc
    exact stepOK_ret hsz (post_final hc hacc) (smallAns_of_accInv hacc)

/-- Calling the fibre call of the coset `j` after its quotient answer. -/
theorem stepOK_fibStep (hsz : SizeHyp R Inv pot cap) (hc : Ctx R S Inv pot f)
    (hj : j < (planOf S f).1.length) {acc : TransOut} (hacc : AccInv R S f j acc)
    {ans : List ℕ × List (List ℕ)} (hq : PostT R (plQ f (planOf S f) j) (some ans)) {P0 : ℕ}
    (hP : (WP R pot S.fib f (planOf S f)).2 + ((planOf S f).1.length - j - 1) *
      ((WP R pot S.fib f (planOf S f)).1 + (WP R pot S.fib f (planOf S f)).2 + 4) + 2 ≤ P0) :
    StepOK R S Inv pot cap (PostT R f) P0 (fibStep S f j acc ans) := by
  obtain ⟨aj, gs⟩ := ans
  refine ⟨fun h => by simp [fibStep] at h, fun c k h => ?_⟩
  simp only [fibStep, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hfib := hc.split.fib j hj aj gs hq
  have hsa := smallAns_of_postT hq aj gs rfl
  refine ⟨okFr_of_le (hsz.call _ hfib.1), okFr_of_le (hsz.cont f j (some aj) acc hc.inv
      ((hj.trans_le (len_le_pot hc)).le)
      (fun a h => by cases h; exact hsa.1 _ (List.mem_cons_self ..))
      (smallAns_of_accInv hacc)), ⟨rfl, hfib.1⟩, fun a ha => ?_, fun a ha => ha, ?_⟩
  · exact ⟨hc, hj, hacc, fun h => by simp at h, fun aj' h => by
      obtain rfl := Option.some.inj h; exact ⟨gs, hq, ha⟩⟩
  · have h1 := (WP_spec R hc.pot).2.1 j hj aj gs hq
    rw [potF_cont]
    simp only [potF, Option.elim_none, Option.isSome_some, ↓reduceIte]
    omega

/-- **A new call** satisfies the rules (`tensor:algorithm`). -/
theorem stepOK_start (hok : StepsOK R S Inv pot) (hsz : SizeHyp R Inv pot cap) (hf : Inv f) :
    StepOK R S Inv pot cap (PostT R f) (pot f) (startCall S f) := by
  obtain ⟨hdone, hsplit⟩ := hok.loc f hf
  unfold startCall
  rcases hloc : (S.loc f).1 with _ | pl
  · simp only [Option.elim_none]
    have hpost := hdone hloc
    exact stepOK_ret hsz hpost (smallAns_of_postT hpost)
  · simp only [Option.elim_some]
    obtain ⟨hs, hp⟩ := hsplit pl hloc
    have hpl : planOf S f = pl := by simp [planOf, hloc]
    have hc : Ctx R S Inv pot f := ⟨hf, hok.ok f hf, by rw [hpl, hloc], hpl ▸ hs, hpl ▸ hp⟩
    simp only [hs.pos, ↓reduceIte]
    have hpos : 0 < (planOf S f).1.length := hpl ▸ hs.pos
    refine stepOK_callQ hsz hc hpos accInv_zero ?_
    have := (WP_spec R hc.pot).2.2
    simp only [Nat.sub_zero]
    omega

/-- **A continuation** satisfies the rules (`tensor:algorithm`). -/
theorem stepOK_resume (hok : StepsOK R S Inv pot) (hsz : SizeHyp R Inv pot cap)
    {k : TK} {ans : TransOut} (hR : RPreF R S Inv pot (f, some k) ans) :
    StepOK R S Inv pot cap (QF R (f, some k)) (potF R S pot (f, some k)) (resumeK S f k ans) := by
  obtain ⟨j, ph, acc⟩ := k
  unfold resumeK
  obtain ⟨hc, hj, hacc, hph0, hph1⟩ := hR
  dsimp only at hc hj hacc hph0 hph1
  rw [potF_cont]
  change StepOK R S Inv pot cap (PostT R f) _ _
  rcases ph with _ | aj
  · simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    unfold quotRet
    rcases ans with _ | ans
    · exact stepOK_nextC hsz hc hj (accInv_skip hc hj hacc (hph0 rfl)) (by omega)
    · exact stepOK_fibStep hsz hc hj hacc (hph0 rfl) (by omega)
  · simp only [Option.elim_some, Option.isSome_some, ↓reduceIte, zero_add]
    unfold fibRet
    obtain ⟨gs, hq, hb⟩ := hph1 aj rfl
    exact stepOK_nextC hsz hc hj (accInv_fib hc hj hacc hok.sg hok.m_le hq hb) le_rfl

/-- **Correctness of the run** (`tensor:cost-recursion`, `tensor:algorithm-correctness`, and
`tensor:cost-recursion` for the fuel): on a call satisfying the invariant whose potential is below the fuel,
the machine returns the complete transporter. -/
theorem solve_correct (hok : StepsOK R S Inv pot) (hsz : SizeHyp R Inv pot cap) (hf : Inv f)
    {fuel : ℕ} (hfuel : pot f + 1 ≤ fuel) : PostT R f (solve S cap fuel f) := by
  have hrules : Rules (fun _ => startF S) (fun _ => resumeF S) okFr okAns cap (PreF Inv)
      (RPreF R S Inv pot) (QF R) (potF R S pot) :=
    { start_ret := fun fr hfr hret => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨hkd, hf0⟩ := hfr
        dsimp only at hkd
        subst hkd
        exact (stepOK_start hok hsz hf0).1 hret
      start_call := fun fr c k hfr hcall => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨hkd, hf0⟩ := hfr
        dsimp only at hkd
        subst hkd
        exact (stepOK_start hok hsz hf0).2 c k hcall
      resume_ret := fun fr a' hfr hret => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.elim
        · exact (stepOK_resume hok hsz hfr).1 hret
      resume_call := fun fr a' c k' hfr hcall => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.elim
        · exact (stepOK_resume hok hsz hfr).2 c k' hcall }
  exact run_correct hrules (r := (f, none)) ⟨rfl, hf⟩ (okFr_of_le (hsz.call f hf)) hfuel

end GroupIso.ThreeTensor.TTI
