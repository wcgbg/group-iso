import GroupIso.Deg2.Alg.Rules

/-!
# The recursion with an invariant of the calls

`rewrite:common-algorithm`, `sec:deg2` (`transport:tree`) and `transport:tree-general`
(`transport:tree-general`), with the use made of it in the proof of
`transport:degree-two-evaluation`: the local step is only required on the calls
that satisfy an invariant (there: at most two active factors per summand), which the root call
satisfies and which steps R1–R3 and the fibre of the local step preserve.

`Alg.solve_correct` asks for a local step that is correct on every prepared call (`AlgsOK`). Here
`AlgsOKI` asks for the specifications of the steps and of the local step only on the calls
satisfying an invariant `Inv`, and for the preservation of `Inv` by the calls that the steps
create; `solve_correct_inv` is the correctness of the same algorithm `Alg.solve` under these
hypotheses. The proof is that of `Alg.solve_correct` (`Deg2/Alg/Rules.lean`), with `Inv` added to
the frames of the machine (`InvF`); the potential and the combination of coset answers are those
of `Deg2/Alg/Potential.lean` and `Deg2/Alg/Combine.lean`.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg Turing.MultiTapeTM

variable (R : RootPar) (A : Algs) (cst : ℕ) (Inv : CallSt → Prop)

/-- The calls created by the split of `f` with tag `tag` satisfy `Inv`: every quotient call, and
every fibre call after a complete nonempty answer of its quotient call. -/
def SplitInv (tag : ℕ) (f : CallSt) : Prop :=
  ∀ j < (planOf A tag f).1.length, Inv (qOf A tag f j) ∧
    ∀ aj gs, Post (qOf A tag f j) R (some (aj, gs)) → Inv (fOf A tag f j (aj, gs))

/-- The invariant on frames: the call satisfies `Inv`, and a split continuation knows that the
calls of its split satisfy `Inv`. -/
def InvF (fr : Frame) : Prop :=
  Inv fr.1 ∧ ∀ k : ℕ × ℕ × Option (List ℕ) × TransOut, fr.2 = some k → k.1 ≠ 2 →
    SplitInv R A Inv k.1 fr.1

/-- **The specifications of the steps relative to an invariant `Inv`**: those of `AlgsOK`, on
the calls satisfying `Inv`, together with the preservation of `Inv` by every call that R1, R2,
R3 and the local step create. -/
structure AlgsOKI (a : ℕ) : Prop where
  flag : ∀ f, Pre f R → Inv f → 1 ≤ mOf f →
    (∀ pl, (A.flag f).1 = some pl → SplitOK R f pl A.q1 A.f1 ∧ SplitW R f pl A.q1 A.f1 1 1 ∧
      pl.1.length = 1 ∧ 1 ≤ mOf (A.q1 (f, pl, 0)) ∧ mOf (A.q1 (f, pl, 0)) < mOf f) ∧
    ((A.flag f).1 = none → FlagSingle R f (A.flag f).2)
  flag_inv : ∀ f, Pre f R → Inv f → 1 ≤ mOf f →
    (∀ pl, (A.flag f).1 = some pl → ∀ j < pl.1.length, Inv (A.q1 (f, pl, j)) ∧
      ∀ aj gs, Post (A.q1 (f, pl, j)) R (some (aj, gs)) → Inv (A.f1 (f, pl, j, (aj, gs)))) ∧
    ((A.flag f).1 = none → Inv (A.flag f).2)
  prep : ∀ f, Pre f R → Inv f → IrredActive f R → 1 ≤ mOf f →
    PrepOK R a cst f (A.prep f) ∧ Inv (A.prep f)
  split : ∀ f, Pre f R → Inv f → 3 * R.r ≤ bnum f → 1 ≤ mOf f →
    SplitOK R f (A.split f) A.q3 A.f3 ∧ SplitW R f (A.split f) A.q3 A.f3 (3 * R.r - 1) (3 * R.r) ∧
      (A.split f).1.length ≤ 2 ^ bnum f
  split_inv : ∀ f, Pre f R → Inv f → 3 * R.r ≤ bnum f → 1 ≤ mOf f →
    ∀ j < (A.split f).1.length, Inv (A.q3 (f, A.split f, j)) ∧
      ∀ aj gs, Post (A.q3 (f, A.split f, j)) R (some (aj, gs)) →
        Inv (A.f3 (f, A.split f, j, (aj, gs)))
  loc : ∀ f, Pre f R → Inv f → Prepared f R cst → bnum f ≤ A.b0 → 1 ≤ mOf f →
    LocSpec R f (A.loc f) ∧ ∀ w φ, (A.loc f).1 = some (w, φ) → Inv φ
  sg : SgOK A.sg
  b0 : 3 * R.r ≤ A.b0 + 1
  r_pos : 1 ≤ R.r
  m_le : R.m ≤ R.L

variable (lam cap : ℕ)

/-- A result of a local step satisfies the rules (`Alg.StepOK`), and the frames it creates
satisfy the invariant. -/
def StepOKI (Qp : TransOut → Prop) (P0 : ℕ) (r : Res Frame TransOut) : Prop :=
  StepOK R A cst lam cap Qp P0 r ∧ ∀ c k, r.1 = some (c, k) → InvF R A Inv c ∧ InvF R A Inv k

variable {R A cst Inv lam cap}

theorem StepOKI.mono {Qp Qp' : TransOut → Prop} {P0 P0' : ℕ} {r : Res Frame TransOut}
    (h : StepOKI R A cst Inv lam cap Qp P0 r) (hQ : ∀ a, Qp a → Qp' a) (hP : P0 ≤ P0') :
    StepOKI R A cst Inv lam cap Qp' P0' r :=
  ⟨h.1.mono hQ hP, h.2⟩

theorem stepOKI_ret (hsz : SizeHyp R cap) {Qp : TransOut → Prop} {P0 : ℕ} {out : TransOut}
    (hQ : Qp out) (hs : SmallAns R out) :
    StepOKI R A cst Inv lam cap Qp P0 (none, out) :=
  ⟨stepOK_ret hsz hQ hs, fun c k h => by cases h⟩

variable {f : CallSt} {tag j : ℕ}

theorem stepOKI_callQ (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag j acc)
    {P0 : ℕ} (hP : ((planOf A tag f).1.length - j) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0)
    (hi : Inv f) (hsi : SplitInv R A Inv tag f) :
    StepOKI R A cst Inv lam cap (Post f R) P0 (callQ A tag f j acc) := by
  refine ⟨stepOK_callQ hsz hr hc hj hacc hP, fun c k h => ?_⟩
  simp only [callQ, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨(hsi j hj).1, fun k hk => by cases hk⟩,
    ⟨hi, fun k hk _ => by cases hk; exact hsi⟩⟩

theorem stepOKI_nextC (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag (j + 1) acc)
    {P0 : ℕ} (hP : ((planOf A tag f).1.length - j - 1) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0)
    (hi : Inv f) (hsi : SplitInv R A Inv tag f) :
    StepOKI R A cst Inv lam cap (Post f R) P0 (nextC A tag f j acc) := by
  unfold nextC
  split_ifs with hj1
  · exact stepOKI_callQ hsz hr hc hj1 hacc (by rwa [Nat.sub_sub] at hP) hi hsi
  · have hk : j + 1 = (planOf A tag f).1.length := by omega
    rw [hk] at hacc
    exact stepOKI_ret hsz (post_final hc hacc) (smallAns_of_accInv hacc)

theorem stepOKI_beginSplit (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    {P0 : ℕ} (hP : (planOf A tag f).1.length * (Wq R A lam tag f + Wf R A lam tag f + 4) ≤ P0)
    (hi : Inv f) (hsi : SplitInv R A Inv tag f) :
    StepOKI R A cst Inv lam cap (Post f R) P0 (beginSplit A tag f) := by
  have hne := hc.ok.ne
  have hpos : 0 < (planOf A tag f).1.length := List.length_pos_of_ne_nil hne
  unfold beginSplit
  rw [show (planOf A tag f).1.isEmpty = false from List.isEmpty_eq_false_iff.2 hne]
  exact stepOKI_callQ hsz hr hc hpos accInv_zero (by simpa using hP) hi hsi

theorem stepOKI_fibStep (hsz : SizeHyp R cap) (hr : 1 ≤ R.r) (hc : SplitCtx A R f tag)
    (hj : j < (planOf A tag f).1.length) {acc : TransOut} (hacc : AccInv A R f tag j acc)
    {ans : List ℕ × List (List ℕ)} (hq : Post (qOf A tag f j) R (some ans)) {P0 : ℕ}
    (hP : Wf R A lam tag f + ((planOf A tag f).1.length - j - 1) *
      (Wq R A lam tag f + Wf R A lam tag f + 4) + 2 ≤ P0)
    (hi : Inv f) (hsi : SplitInv R A Inv tag f) :
    StepOKI R A cst Inv lam cap (Post f R) P0 (fibStep A tag f j acc ans) := by
  refine ⟨stepOK_fibStep hsz hr hc hj hacc hq hP, fun c k h => ?_⟩
  obtain ⟨aj, gs⟩ := ans
  simp only [fibStep, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨(hsi j hj).2 aj gs hq, fun k hk => by cases hk⟩,
    ⟨hi, fun k hk _ => by cases hk; exact hsi⟩⟩

theorem stepOKI_local (hsz : SizeHyp R cap) {f' : CallSt} (hl : LocCtx R A cst f')
    (hspec : LocSpec R f' (A.loc f')) {P0 : ℕ}
    (hP : ∀ w φ, (A.loc f').1 = some (w, φ) → potF R A lam (φ, none) + 2 ≤ P0)
    (hi : Inv f') (hφ : ∀ w φ, (A.loc f').1 = some (w, φ) → Inv φ) :
    StepOKI R A cst Inv lam cap (Post f' R) P0 (localStep A f') := by
  refine ⟨stepOK_local hsz hl hspec hP, fun c k h => ?_⟩
  unfold localStep at h
  rcases hloc : (A.loc f').1 with _ | ⟨w, φ⟩
  · rw [hloc] at h; simp at h
  · rw [hloc] at h
    simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨hφ w φ hloc, fun k hk => by cases hk⟩,
      ⟨hi, fun k hk h2 => by cases hk; exact absurd rfl h2⟩⟩

/-- **A new call** satisfying the invariant satisfies the rules (`rewrite:common-algorithm`). -/
theorem stepOKI_start {a : ℕ} (hok : AlgsOKI R A cst Inv a) (hsz : SizeHyp R cap)
    (hlam : a ≤ lam) (hf : Pre f R) (hi : Inv f) :
    StepOKI R A cst Inv lam cap (Post f R) (wt R (eOf lam f) (mOf f)) (startCall A f) := by
  have hr := hok.r_pos
  have hp : 1 ≤ R.p := hf.prime.one_lt.le
  unfold startCall
  by_cases hz : zeroQ f = true
  · simp only [hz, ↓reduceIte]
    have hpost := post_zero hf hz
    exact stepOKI_ret hsz hpost (smallAns_of_post hpost)
  · have hz' : zeroQ f = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    have hm : 1 ≤ mOf f := by
      by_contra h
      exact hz ((zeroQ_iff_le hf).2 ((mOf_eq_zero_iff hf).1 (by omega)))
    obtain ⟨hfl1, hfl2⟩ := hok.flag f hf hi hm
    obtain ⟨hfi1, hfi2⟩ := hok.flag_inv f hf hi hm
    rcases hfl : (A.flag f).1 with _ | pl
    · -- `ℓ = 1`: R2, then R4 or R3
      simp only [Option.elim_none]
      have h1 := hfl2 hfl
      have hi1 := hfi2 hfl
      have hm1 : 1 ≤ mOf (A.flag f).2 := h1.m_eq ▸ hm
      obtain ⟨h2, hi2⟩ := hok.prep _ h1.pre hi1 h1.irred hm1
      have hpc : ∀ out, Post (A.prep (A.flag f).2) R out → Post f R out := fun out h =>
        (post_congr (h2.grp_eq.trans h1.grp_eq) (h2.tr_eq.trans h1.tr_eq) out).1 h
      have he := eOf_prep hlam h1 h2
      have hm' : mOf (A.prep (A.flag f).2) = mOf f := h2.m_eq.trans h1.m_eq
      unfold afterFlag
      split_ifs with hb
      · have hl : LocCtx R A cst (A.prep (A.flag f).2) :=
          ⟨h2.pre, h2.prepared, hb, hm' ▸ hm⟩
        obtain ⟨hspec, hφi⟩ := hok.loc _ h2.pre hi2 h2.prepared hb (hm' ▸ hm)
        refine (stepOKI_local hsz hl hspec (fun w φ hφ => ?_) hi2 hφi).mono hpc le_rfl
        obtain ⟨-, hmφ, hbφ, hvφ, -⟩ := hspec.fibre w φ hφ
        simp only [potF, Option.elim_none]
        refine loc_fibre hp (le_trans ?_ he) (hm' ▸ hmφ)
        unfold eOf
        have := Nat.mul_le_mul_left lam hvφ
        omega
      · have hb3 : 3 * R.r ≤ bnum (A.prep (A.flag f).2) := by have := hok.b0; omega
        obtain ⟨hs1, hs2, hs3⟩ := hok.split _ h2.pre hi2 hb3 (hm' ▸ hm)
        have hsi := hok.split_inv _ h2.pre hi2 hb3 (hm' ▸ hm)
        have hc : SplitCtx A R (A.prep (A.flag f).2) 1 :=
          ⟨h2.pre, hm' ▸ hm, le_rfl, hs1, fun h => absurd h one_ne_zero, fun _ => ⟨hs2, hs3, hb3⟩⟩
        have hsi' : SplitInv R A Inv 1 (A.prep (A.flag f).2) := by
          intro j hj
          simpa [planOf, qOf, fOf, qA, fA] using hsi j (by simpa [planOf] using hj)
        refine (stepOKI_beginSplit hsz hr hc ((split_R3 hc hr).trans ?_) hi2 hsi').mono hpc le_rfl
        rw [hm']; exact wt_mono hp he le_rfl
    · -- `ℓ ≥ 2`: R1
      simp only [Option.elim_some]
      have hc := splitCtx_flag hf hm hfl (hfl1 pl hfl)
      have hpl : planOf A 0 f = pl := by simp [planOf, hfl]
      have hsi : SplitInv R A Inv 0 f := by
        intro j hj
        rw [hpl] at hj
        have := hfi1 pl hfl j hj
        simpa [qOf, fOf, qA, fA, hpl] using this
      refine stepOKI_beginSplit hsz hr hc ?_ hi hsi
      have := split_R1 (lam := lam) hc
      rw [(hc.w0 rfl).2.1, one_mul]
      exact this

variable (R A cst Inv) in
/-- The continuations receiving an answer, with the invariant. -/
def RPreFI (fr : Frame) (a : TransOut) : Prop := RPreF R A cst fr a ∧ InvF R A Inv fr

/-- **A continuation** satisfying the invariant satisfies the rules (`rewrite:step-split`, `rewrite:step-flag`). -/
theorem stepOKI_resume {a : ℕ} (hok : AlgsOKI R A cst Inv a) (hsz : SizeHyp R cap)
    {k : ℕ × ℕ × Option (List ℕ) × TransOut} {ans : TransOut}
    (hR : RPreFI R A cst Inv (f, some k) ans) :
    StepOKI R A cst Inv lam cap (QF R (f, some k)) (potF R A lam (f, some k))
      (resumeK A f k ans) := by
  have hr := hok.r_pos
  obtain ⟨hR, hi, hsk⟩ := hR
  obtain ⟨tag, j, ph, acc⟩ := k
  unfold resumeK
  by_cases htag : tag = 2
  · simp only [htag, ↓reduceIte]
    simp only [RPreF, htag, ↓reduceIte] at hR
    obtain ⟨hl, w, φ, hloc, hφ⟩ := hR
    have hspec := (hok.loc f hl.pre hi hl.prepared hl.b_le hl.m_pos).1
    obtain ⟨-, -, -, -, -, hmul⟩ := hspec.fibre w φ hloc
    have hw : locW A f = w := by simp [locW, hloc]
    rw [hw, show cmOf f = R.m from hl.pre.m_eq]
    have hpost := hmul ans hφ
    exact stepOKI_ret hsz hpost (smallAns_of_post hpost)
  · simp only [htag, ↓reduceIte]
    simp only [RPreF, htag, ↓reduceIte] at hR
    have hsi : SplitInv R A Inv tag f := hsk _ rfl htag
    obtain ⟨hc, hj, hacc, hph0, hph1⟩ := hR
    have hpot : potF R A lam (f, some (tag, j, ph, acc)) =
        (if ph.isSome then 0 else Wf R A lam tag f + 2) +
          ((planOf A tag f).1.length - j - 1) * (Wq R A lam tag f + Wf R A lam tag f + 4) := by
      simp [potF, htag]
    rw [hpot]
    change StepOKI R A cst Inv lam cap (Post f R) _ _
    rcases ph with _ | aj
    · simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold quotRet
      rcases ans with _ | ans
      · exact stepOKI_nextC hsz hr hc hj (accInv_skip hc hj hacc (hph0 rfl)) (by omega) hi hsi
      · exact stepOKI_fibStep hsz hr hc hj hacc (hph0 rfl) (by omega) hi hsi
    · simp only [Option.elim_some, Option.isSome_some, ↓reduceIte, zero_add]
      unfold fibRet
      obtain ⟨gs, hq, hb⟩ := hph1 aj rfl
      exact stepOKI_nextC hsz hr hc hj (accInv_fib hc hj hacc hok.sg hok.m_le hq hb) le_rfl hi hsi

/-- **Correctness of `rewrite:common-algorithm` relative to an invariant** (`rewrite:common-algorithm`,
`transport:tree`, with the local step required only on the calls satisfying `Inv`, as in the
proof of `transport:degree-two-evaluation`): on a valid call satisfying `Inv` whose
weight is below the fuel, `Alg.solve` returns the complete transporter. -/
theorem solve_correct_inv {a : ℕ} (hok : AlgsOKI R A cst Inv a) (hsz : SizeHyp R cap)
    (hlam : a ≤ lam) (hf : Pre f R) (hi : Inv f) {fuel : ℕ}
    (hfuel : wt R (eOf lam f) (mOf f) + 1 ≤ fuel) :
    Post f R (solve A cap fuel f) := by
  have hrules : Rules (fun _ => startF A) (fun _ => resumeF A) okFr okAns cap
      (fun fr => PreF R fr ∧ InvF R A Inv fr) (RPreFI R A cst Inv) (QF R) (potF R A lam) :=
    { start_ret := fun fr hfr hret => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨⟨hkd, hf0⟩, hi0, -⟩ := hfr
        dsimp only at hkd
        subst hkd
        exact (stepOKI_start hok hsz hlam hf0 hi0).1.1 hret
      start_call := fun fr c k hfr hcall => by
        obtain ⟨f0, kd⟩ := fr
        obtain ⟨⟨hkd, hf0⟩, hi0, -⟩ := hfr
        dsimp only at hkd
        subst hkd
        have h := stepOKI_start (cap := cap) hok hsz hlam hf0 hi0
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.1.2 c k hcall
        obtain ⟨hic, hik⟩ := h.2 c k hcall
        exact ⟨h1, h2, ⟨h3, hic⟩, fun a ha => ⟨h4 a ha, hik⟩, h5, h6⟩
      resume_ret := fun fr a' hfr hret => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.1.elim
        · exact (stepOKI_resume (lam := lam) hok hsz hfr).1.1 hret
      resume_call := fun fr a' c k' hfr hcall => by
        obtain ⟨f0, _ | kk⟩ := fr
        · exact hfr.1.elim
        · have h := stepOKI_resume (lam := lam) (cap := cap) hok hsz hfr
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.1.2 c k' hcall
          obtain ⟨hic, hik⟩ := h.2 c k' hcall
          exact ⟨h1, h2, ⟨h3, hic⟩, fun a ha => ⟨h4 a ha, hik⟩, h5, h6⟩ }
  exact run_correct hrules (r := (f, none)) ⟨⟨rfl, hf⟩, hi, fun k hk => by cases hk⟩
    (okFr_of_le (hsz.call f hf)) hfuel

end GroupIso.Deg2.W4Eval
