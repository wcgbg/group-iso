import GroupIso.Deg2.Alg.Potential
import GroupIso.Deg2.Alg.Engine

/-!
# The rules of the recursion: correctness of `rewrite:common-algorithm`, with the proof of `transport:tree` (`sec:deg2`). Given the
specifications of the steps (`AlgsOK`) and the size bounds of the watchdog (`SizeHyp`), the local
steps `startF`, `resumeF` satisfy the rules of the machine for

* new calls: valid calls (`Pre`), with postcondition `Post`;
* continuations: the context of a split (`SplitCtx`, `AccInv`) or of a local fibre (`LocCtx`);
* the potential `potF` of `Deg2/Alg/Potential.lean`.

Hence (`solve_correct`) the algorithm returns the complete transporter of every valid call whose
weight is below the fuel.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

variable (R : RootPar) (A : Algs) (cst : ℕ)

/-- New calls: valid call states. -/
def PreF (fr : Frame) : Prop := fr.2 = none ∧ Pre fr.1 R

/-- The answer of a frame: a complete answer for its call. -/
def QF (fr : Frame) (out : TransOut) : Prop := Post fr.1 R out

/-- The context of a local step with a fibre: a prepared call with `b ≤ b_0` and `Q ≠ 0`. -/
structure LocCtx (f : CallSt) : Prop where
  pre : Pre f R
  prepared : Prepared f R cst
  b_le : bnum f ≤ A.b0
  m_pos : 1 ≤ mOf f

/-- Continuations receiving an answer `a`: the fibre continuation of a local step (tag `2`) waits
for a complete answer of the fibre; a split continuation waits for a complete answer of the
quotient call of its coset (phase `none`) or of the fibre call after the quotient answer
`(a_j, gs)` (phase `some a_j`). -/
def RPreF (fr : Frame) (a : TransOut) : Prop :=
  match fr.2 with
  | none => False
  | some k =>
    if k.1 = 2 then LocCtx R A cst fr.1 ∧ ∃ w φ, (A.loc fr.1).1 = some (w, φ) ∧ Post φ R a
    else SplitCtx A R fr.1 k.1 ∧ k.2.1 < (planOf A k.1 fr.1).1.length ∧
      AccInv A R fr.1 k.1 k.2.1 k.2.2.2 ∧
      (k.2.2.1 = none → Post (qOf A k.1 fr.1 k.2.1) R a) ∧
      ∀ aj, k.2.2.1 = some aj → ∃ gs, Post (qOf A k.1 fr.1 k.2.1) R (some (aj, gs)) ∧
        Post (fOf A k.1 fr.1 k.2.1 (aj, gs)) R a

/-- **The specifications of the steps** (`Deg2/Alg/Steps.lean`) for the root parameters `R`,
the conversion constant `a` and the constants of `Prepared`, and the succinct generating sets of
`sims71_succinctGens`. -/
structure AlgsOK (a : ℕ) : Prop where
  flag : ∀ f, Pre f R → 1 ≤ mOf f →
    (∀ pl, (A.flag f).1 = some pl → SplitOK R f pl A.q1 A.f1 ∧ SplitW R f pl A.q1 A.f1 1 1 ∧
      pl.1.length = 1 ∧ 1 ≤ mOf (A.q1 (f, pl, 0)) ∧ mOf (A.q1 (f, pl, 0)) < mOf f) ∧
    ((A.flag f).1 = none → FlagSingle R f (A.flag f).2)
  prep : ∀ f, Pre f R → IrredActive f R → 1 ≤ mOf f → PrepOK R a cst f (A.prep f)
  split : ∀ f, Pre f R → 3 * R.r ≤ bnum f → 1 ≤ mOf f →
    SplitOK R f (A.split f) A.q3 A.f3 ∧ SplitW R f (A.split f) A.q3 A.f3 (3 * R.r - 1) (3 * R.r) ∧
      (A.split f).1.length ≤ 2 ^ bnum f
  loc : ∀ f, Pre f R → Prepared f R cst → bnum f ≤ A.b0 → 1 ≤ mOf f → LocSpec R f (A.loc f)
  sg : SgOK A.sg
  b0 : 3 * R.r ≤ A.b0 + 1
  r_pos : 1 ≤ R.r
  m_le : R.m ≤ R.L

/-- **The size bounds of the watchdog** (`frame_size`): valid calls, answers and continuations
are accepted. -/
structure SizeHyp (cap : ℕ) : Prop where
  call : ∀ f, Pre f R → frameLen (f, none) ≤ cap
  ans : ∀ out, SmallAns R out → ansLen out ≤ cap
  cont : ∀ f tag j ph acc, Pre f R → tag ≤ 2 → j ≤ 2 ^ bnum f →
    (∀ a, ph = some a → ∃ σ, PermRep R.m a σ) → SmallAns R acc →
      frameLen (f, some (tag, j, ph, acc)) ≤ cap

variable (lam cap : ℕ)

/-- A result of a local step satisfies the rules, for the postcondition `Qp` and the potential
`P0` of the frame it comes from. -/
def StepOK (Qp : TransOut → Prop) (P0 : ℕ) (r : Res Frame TransOut) : Prop :=
  (r.1 = none → okAns cap r.2 = true ∧ Qp r.2) ∧
  ∀ c k, r.1 = some (c, k) → okFr cap c = true ∧ okFr cap k = true ∧ PreF R c ∧
    (∀ a, QF R c a → RPreF R A cst k a) ∧ (∀ a, QF R k a → Qp a) ∧
      potF R A lam c + potF R A lam k + 2 ≤ P0

variable {R A cst lam cap}

theorem StepOK.mono {Qp Qp' : TransOut → Prop} {P0 P0' : ℕ} {r : Res Frame TransOut}
    (h : StepOK R A cst lam cap Qp P0 r) (hQ : ∀ a, Qp a → Qp' a) (hP : P0 ≤ P0') :
    StepOK R A cst lam cap Qp' P0' r :=
  ⟨fun hr => ⟨(h.1 hr).1, hQ _ (h.1 hr).2⟩, fun c k hr => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.2 c k hr
    exact ⟨h1, h2, h3, h4, fun a ha => hQ a (h5 a ha), h6.trans hP⟩⟩

theorem okFr_of_le {fr : Frame} (h : frameLen fr ≤ cap) : okFr cap fr = true := by
  simp [okFr, h]

theorem okAns_of_le {out : TransOut} (h : ansLen out ≤ cap) : okAns cap out = true := by
  simp [okAns, h]

theorem stepOK_ret (hsz : SizeHyp R cap) {Qp : TransOut → Prop} {P0 : ℕ} {out : TransOut}
    (hQ : Qp out) (hs : SmallAns R out) :
    StepOK R A cst lam cap Qp P0 (none, out) :=
  ⟨fun _ => ⟨okAns_of_le (hsz.ans out hs), hQ⟩, fun c k h => by cases h⟩

variable {f : CallSt} {tag j : ℕ}

theorem j_le_of_split (hc : SplitCtx A R f tag) (hj : j < (planOf A tag f).1.length) :
    j ≤ 2 ^ bnum f := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc.tag_le with rfl | rfl
  · have := (hc.w0 rfl).2.1
    have : 1 ≤ 2 ^ bnum f := Nat.one_le_two_pow
    omega
  · exact (hj.trans_le (hc.w1 rfl).2.1).le

/-- Calling the quotient call of the coset `j`. -/
theorem stepOK_callQ (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag j acc)
    {P0 : ℕ} (hP : ((planOf A tag f).1.length - j) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0) :
    StepOK R A cst lam cap (Post f R) P0 (callQ A tag f j acc) := by
  refine ⟨fun h => by simp [callQ] at h, fun c k h => ?_⟩
  simp only [callQ, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hq := hc.ok.quot j hj
  have htag2 : tag ≠ 2 := by have := hc.tag_le; omega
  refine ⟨okFr_of_le (hsz.call _ hq.1), okFr_of_le (hsz.cont f tag j none acc hc.pre (by
      have := hc.tag_le; omega) (j_le_of_split hc hj) (fun _ h => by simp at h)
      (smallAns_of_accInv hacc)), ⟨rfl, hq.1⟩, fun a ha => ?_, fun a ha => ha, ?_⟩
  · simp only [RPreF, htag2, ↓reduceIte]
    exact ⟨hc, hj, hacc, fun _ => ha, fun _ h => by simp at h⟩
  · have h1 := quot_le_Wq (lam := lam) hc hr hj
    simp only [potF, Option.elim_none, Option.elim_some, htag2, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true] at h1 ⊢
    have e : (planOf A tag f).1.length - j =
        ((planOf A tag f).1.length - j - 1) + 1 := by omega
    rw [e, Nat.add_mul, one_mul] at hP
    change wt R (eOf lam (qOf A tag f j)) (mOf (qOf A tag f j)) + _ + 2 ≤ P0
    omega

/-- After the coset `j`: the next coset, or the combined answer. -/
theorem stepOK_nextC (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag (j + 1) acc)
    {P0 : ℕ} (hP : ((planOf A tag f).1.length - j - 1) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0) :
    StepOK R A cst lam cap (Post f R) P0 (nextC A tag f j acc) := by
  unfold nextC
  split_ifs with hj1
  · exact stepOK_callQ hsz hr hc hj1 hacc (by rwa [Nat.sub_sub] at hP)
  · have hk : j + 1 = (planOf A tag f).1.length := by omega
    rw [hk] at hacc
    exact stepOK_ret hsz (post_final hc hacc) (smallAns_of_accInv hacc)

/-- Beginning a split. -/
theorem stepOK_beginSplit (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    {P0 : ℕ} (hP : (planOf A tag f).1.length * (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0) :
    StepOK R A cst lam cap (Post f R) P0 (beginSplit A tag f) := by
  have hne := hc.ok.ne
  have hpos : 0 < (planOf A tag f).1.length := List.length_pos_of_ne_nil hne
  unfold beginSplit
  rw [show (planOf A tag f).1.isEmpty = false from List.isEmpty_eq_false_iff.2 hne]
  exact stepOK_callQ hsz hr hc hpos accInv_zero (by simpa using hP)

/-- Calling the fibre call of the coset `j` after its quotient answer. -/
theorem stepOK_fibStep (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag j acc)
    {ans : List ℕ × List (List ℕ)} (hq : Post (qOf A tag f j) R (some ans)) {P0 : ℕ}
    (hP : Wf R A lam tag f + ((planOf A tag f).1.length - j - 1) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) + 2 ≤ P0) :
    StepOK R A cst lam cap (Post f R) P0 (fibStep A tag f j acc ans) := by
  obtain ⟨aj, gs⟩ := ans
  refine ⟨fun h => by simp [fibStep] at h, fun c k h => ?_⟩
  simp only [fibStep, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hfib := hc.ok.fib j hj aj gs hq
  have htag2 : tag ≠ 2 := by have := hc.tag_le; omega
  have hsa := smallAns_of_post hq aj gs rfl
  refine ⟨okFr_of_le (hsz.call _ hfib.1), okFr_of_le (hsz.cont f tag j (some aj) acc hc.pre (by
      have := hc.tag_le; omega) (j_le_of_split hc hj)
      (fun a h => by cases h; exact hsa.1 _ (List.mem_cons_self ..))
      (smallAns_of_accInv hacc)), ⟨rfl, hfib.1⟩, fun a ha => ?_, fun a ha => ha, ?_⟩
  · simp only [RPreF, htag2, ↓reduceIte]
    exact ⟨hc, hj, hacc, fun h => by simp at h, fun aj' h => by
      obtain rfl := Option.some.inj h; exact ⟨gs, hq, ha⟩⟩
  · have h1 := fib_le_Wf (lam := lam) hc hr hj hq
    simp only [potF, Option.elim_none, Option.elim_some, htag2, ↓reduceIte, Option.isSome_some]
      at h1 ⊢
    change wt R (eOf lam (fOf A tag f j (aj, gs))) (mOf (fOf A tag f j (aj, gs))) + _ + 2 ≤ P0
    omega

/-- The local step R4 on a prepared call. -/
theorem stepOK_local (hsz : SizeHyp R cap) {f' : CallSt} (hl : LocCtx R A cst f')
    (hspec : LocSpec R f' (A.loc f')) {P0 : ℕ}
    (hP : ∀ w φ, (A.loc f').1 = some (w, φ) → potF R A lam (φ, none) + 2 ≤ P0) :
    StepOK R A cst lam cap (Post f' R) P0 (localStep A f') := by
  unfold localStep
  rcases hloc : (A.loc f').1 with _ | ⟨w, φ⟩
  · simp only [Option.elim_none]
    have hpost := hspec.done hloc
    exact stepOK_ret hsz hpost (smallAns_of_post hpost)
  · simp only [Option.elim_some]
    obtain ⟨hφ, -⟩ := hspec.fibre w φ hloc
    refine ⟨fun h => by simp at h, fun c k h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨okFr_of_le (hsz.call _ hφ), okFr_of_le (hsz.cont f' 2 0 none none hl.pre le_rfl
      (Nat.zero_le _) (fun _ h => by simp at h) (fun _ _ h => by simp at h)), ⟨rfl, hφ⟩,
      fun a ha => ?_, fun a ha => ha, ?_⟩
    · simp only [RPreF, ↓reduceIte]
      exact ⟨hl, w, φ, hloc, ha⟩
    · have := hP w φ hloc
      have e : potF R A lam (f', some (2, 0, none, none)) = 0 := by simp [potF]
      omega

/-- R1 with `ℓ = 1` and R2 do not increase the exponent `b + λ v` when `λ ≥ a`
(`transport:tree`). -/
theorem eOf_prep {a : ℕ} (hlam : a ≤ lam) {f1 f' : CallSt} (h1 : FlagSingle R f f1)
    (h2 : PrepOK R a cst f1 f') : eOf lam f' ≤ eOf lam f := by
  have hb2 := h2.b_le
  have hv2 := h2.v_le
  have hb1 := h1.b_le
  have hv1 := h1.v_le
  unfold eOf
  have e1 : a * (vOf f1 - vOf f') ≤ lam * (vOf f1 - vOf f') := Nat.mul_le_mul_right _ hlam
  have e2 : lam * vOf f' + lam * (vOf f1 - vOf f') = lam * vOf f1 := by
    rw [← Nat.mul_add]; congr 1; omega
  have e3 : lam * vOf f1 ≤ lam * vOf f := Nat.mul_le_mul_left _ hv1
  omega

theorem splitCtx_flag (hf : Pre f R) (hm : 1 ≤ mOf f) {pl : Plan} (hfl : (A.flag f).1 = some pl)
    (h : SplitOK R f pl A.q1 A.f1 ∧ SplitW R f pl A.q1 A.f1 1 1 ∧ pl.1.length = 1 ∧
      1 ≤ mOf (A.q1 (f, pl, 0)) ∧ mOf (A.q1 (f, pl, 0)) < mOf f) : SplitCtx A R f 0 := by
  have hpl : planOf A 0 f = pl := by simp [planOf, hfl]
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := h
  refine ⟨hf, hm, Nat.zero_le _, ?_, fun _ => ?_, fun h => absurd h zero_ne_one⟩
  · rw [hpl]; exact hs1
  · unfold qOf; rw [hpl]; exact ⟨hs2, hs3, hs4, hs5⟩

/-- **A new call** satisfies the rules (`rewrite:common-algorithm`). -/
theorem stepOK_start {a : ℕ} (hok : AlgsOK R A cst a) (hsz : SizeHyp R cap)
    (hlam : a ≤ lam) (hf : Pre f R) :
    StepOK R A cst lam cap (Post f R) (wt R (eOf lam f) (mOf f)) (startCall A f) := by
  have hr := hok.r_pos
  have hp : 1 ≤ R.p := hf.prime.one_lt.le
  unfold startCall
  by_cases hz : zeroQ f = true
  · simp only [hz, ↓reduceIte]
    have hpost := post_zero hf hz
    exact stepOK_ret hsz hpost (smallAns_of_post hpost)
  · have hz' : zeroQ f = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    have hm : 1 ≤ mOf f := by
      by_contra h
      exact hz ((zeroQ_iff_le hf).2 ((mOf_eq_zero_iff hf).1 (by omega)))
    obtain ⟨hfl1, hfl2⟩ := hok.flag f hf hm
    rcases hfl : (A.flag f).1 with _ | pl
    · -- `ℓ = 1`: R2, then R4 or R3
      simp only [Option.elim_none]
      have h1 := hfl2 hfl
      have hm1 : 1 ≤ mOf (A.flag f).2 := h1.m_eq ▸ hm
      have h2 := hok.prep _ h1.pre h1.irred hm1
      have hpc : ∀ out, Post (A.prep (A.flag f).2) R out → Post f R out := fun out h =>
        (post_congr (h2.grp_eq.trans h1.grp_eq) (h2.tr_eq.trans h1.tr_eq) out).1 h
      have he := eOf_prep hlam h1 h2
      have hm' : mOf (A.prep (A.flag f).2) = mOf f := h2.m_eq.trans h1.m_eq
      unfold afterFlag
      split_ifs with hb
      · have hl : LocCtx R A cst (A.prep (A.flag f).2) :=
          ⟨h2.pre, h2.prepared, hb, hm' ▸ hm⟩
        have hspec := hok.loc _ h2.pre h2.prepared hb (hm' ▸ hm)
        refine (stepOK_local hsz hl hspec fun w φ hφ => ?_).mono hpc le_rfl
        obtain ⟨-, hmφ, hbφ, hvφ, -⟩ := hspec.fibre w φ hφ
        simp only [potF, Option.elim_none]
        refine loc_fibre hp (le_trans ?_ he) (hm' ▸ hmφ)
        unfold eOf
        have := Nat.mul_le_mul_left lam hvφ
        omega
      · have hb3 : 3 * R.r ≤ bnum (A.prep (A.flag f).2) := by have := hok.b0; omega
        obtain ⟨hs1, hs2, hs3⟩ := hok.split _ h2.pre hb3 (hm' ▸ hm)
        have hc : SplitCtx A R (A.prep (A.flag f).2) 1 :=
          ⟨h2.pre, hm' ▸ hm, le_rfl, hs1, fun h => absurd h one_ne_zero, fun _ => ⟨hs2, hs3, hb3⟩⟩
        refine (stepOK_beginSplit hsz hr hc ((split_R3 hc hr).trans ?_)).mono hpc le_rfl
        rw [hm']; exact wt_mono hp he le_rfl
    · -- `ℓ ≥ 2`: R1
      simp only [Option.elim_some]
      have hc := splitCtx_flag hf hm hfl (hfl1 pl hfl)
      refine stepOK_beginSplit hsz hr hc ?_
      have := split_R1 (lam := lam) hc
      rw [(hc.w0 rfl).2.1, one_mul]
      exact this

/-- **A continuation** satisfies the rules (`rewrite:common-algorithm`, `rewrite:step-flag`). -/
theorem stepOK_resume {a : ℕ} (hok : AlgsOK R A cst a) (hsz : SizeHyp R cap)
    {k : ℕ × ℕ × Option (List ℕ) × TransOut} {ans : TransOut}
    (hR : RPreF R A cst (f, some k) ans) :
    StepOK R A cst lam cap (QF R (f, some k)) (potF R A lam (f, some k))
      (resumeK A f k ans) := by
  have hr := hok.r_pos
  obtain ⟨tag, j, ph, acc⟩ := k
  unfold resumeK
  by_cases htag : tag = 2
  · simp only [htag, ↓reduceIte]
    simp only [RPreF, htag, ↓reduceIte] at hR
    obtain ⟨hl, w, φ, hloc, hφ⟩ := hR
    have hspec := hok.loc f hl.pre hl.prepared hl.b_le hl.m_pos
    obtain ⟨-, -, -, -, -, hmul⟩ := hspec.fibre w φ hloc
    have hw : locW A f = w := by simp [locW, hloc]
    rw [hw, show cmOf f = R.m from hl.pre.m_eq]
    have hpost := hmul ans hφ
    exact stepOK_ret hsz hpost (smallAns_of_post hpost)
  · simp only [htag, ↓reduceIte]
    simp only [RPreF, htag, ↓reduceIte] at hR
    obtain ⟨hc, hj, hacc, hph0, hph1⟩ := hR
    have hpot : potF R A lam (f, some (tag, j, ph, acc)) =
        (if ph.isSome then 0 else Wf R A lam tag f + 2) +
          ((planOf A tag f).1.length - j - 1) * (Wq R A lam tag f + Wf R A lam tag f + 4) := by
      simp [potF, htag]
    rw [hpot]
    change StepOK R A cst lam cap (Post f R) _ _
    rcases ph with _ | aj
    · simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold quotRet
      rcases ans with _ | ans
      · exact stepOK_nextC hsz hr hc hj (accInv_skip hc hj hacc (hph0 rfl)) (by omega)
      · exact stepOK_fibStep hsz hr hc hj hacc (hph0 rfl) (by omega)
    · simp only [Option.elim_some, Option.isSome_some, ↓reduceIte, zero_add]
      unfold fibRet
      obtain ⟨gs, hq, hb⟩ := hph1 aj rfl
      exact stepOK_nextC hsz hr hc hj (accInv_fib hc hj hacc hok.sg hok.m_le hq hb) le_rfl

/-- **Correctness of `rewrite:common-algorithm`** (`transport:tree`): on a
valid call whose weight is below the fuel, the algorithm returns the complete transporter. -/
theorem solve_correct {a : ℕ} (hok : AlgsOK R A cst a) (hsz : SizeHyp R cap)
    (hlam : a ≤ lam) (hf : Pre f R) {fuel : ℕ} (hfuel : wt R (eOf lam f) (mOf f) + 1 ≤ fuel) :
    Post f R (solve A cap fuel f) := by
  have hrules : Rules (fun _ => startF A) (fun _ => resumeF A) okFr okAns cap (PreF R)
      (RPreF R A cst) (QF R) (potF R A lam) :=
    { start_ret := fun fr hfr hret => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨hkd, hf0⟩ := hfr
        dsimp only at hkd
        subst hkd
        exact (stepOK_start hok hsz hlam hf0).1 hret
      start_call := fun fr c k hfr hcall => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨hkd, hf0⟩ := hfr
        dsimp only at hkd
        subst hkd
        exact (stepOK_start hok hsz hlam hf0).2 c k hcall
      resume_ret := fun fr a' hfr hret => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.elim
        · exact (stepOK_resume (lam := lam) hok hsz hfr).1 hret
      resume_call := fun fr a' c k' hfr hcall => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.elim
        · exact (stepOK_resume (lam := lam) hok hsz hfr).2 c k' hcall }
  exact run_correct hrules (r := (f, none)) ⟨rfl, hf⟩ (okFr_of_le (hsz.call f hf)) hfuel

end GroupIso.Deg2.Alg
