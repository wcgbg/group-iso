import GroupIso.ThreeTensor.TTI2.Deep.Count
import GroupIso.ThreeTensor.TTI2.Deep.BM

/-!
# From segments to the whole run

`tensor:algorithm-running-time` (the proof of `tensor:algorithm-running-time`). Given the bounds of
`tensor:recursive-call-bounds` for every segment (part (ii) from `DeepOK`, parts (i) and (iii)
from `segWork`):

* **prunings** (`prune_seg`): a pruning of the computation below a segment start has at most
  `P^{n+1}` calls, where `P` bounds the prunings of single segments and `n` bounds the number of
  resets on a path; a reset multiplies the product of the reference dimensions by at most
  `127/128` (`tensor:algorithm-running-time` and `(tensor:smaller-call)`), and a call made at Step G3 has
  nonzero dimensions;
* **paths** (`path_seg`): the product of the candidate-list sizes along a path from a segment
  start with reference dimensions `a_i` is at most `p^{C Σ_i a_i}`: the bounds
  `p^{C Σ (a_i - a_i')}`
  of the segments passed telescope (`tensor:algorithm-running-time`).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot} {κ β C Cb : ℕ} {A : Algs}

/-- **A segment start** of the run (`tensor:recursive-call-bounds`): a call of the run, initialized, meeting the
bounds `SegWork` (parts (i), (iii)) and `SegLists` (part (ii)) of `tensor:recursive-call-bounds`. -/
structure SegStart (R : TRoot) (A : Algs) (Cb : ℕ) (g₀ : CallSt) : Prop where
  reach : Reach R A.loc A.fib g₀
  init : Initialized g₀
  work : SegWork R A 1000 6 g₀
  lists : SegLists R A Cb g₀

theorem refDim_bookWith (J I : QTMTInst) (d : ℕ) {i : ℕ} (hi : i < 3) :
    refDim (J, bookWith I d) i = I.d i := by
  interval_cases i <;> rfl

theorem initialized_bookWith (J I : QTMTInst) (d : ℕ) : Initialized (J, bookWith I d) := rfl

theorem refDim_congr {f g : CallSt} (h : f.2 = g.2) (i : ℕ) : refDim f i = refDim g i := by
  simp [refDim, h]

theorem initialized_congr {f g : CallSt} (h : f.2 = g.2) (hg : Initialized g) :
    Initialized f := by
  unfold Initialized at *; rw [h]; exact hg

/-- `(tensor:smaller-call)` multiplies the product of the dimensions by at most `127/128`. -/
theorem prod_smaller {a d : Fin 3 → ℕ} (h : SmallerCall a d) :
    128 * (d 0 * d 1 * d 2) ≤ 127 * (a 0 * a 1 * a 2) := by
  obtain ⟨hle, j, -, hlt⟩ := h
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  fin_cases j
  · calc 128 * (d 0 * d 1 * d 2) = 128 * d 0 * d 1 * d 2 := by ring
      _ ≤ 127 * a 0 * a 1 * a 2 := Nat.mul_le_mul (Nat.mul_le_mul hlt h1) h2
      _ = 127 * (a 0 * a 1 * a 2) := by ring
  · calc 128 * (d 0 * d 1 * d 2) = d 0 * (128 * d 1) * d 2 := by ring
      _ ≤ a 0 * (127 * a 1) * a 2 := Nat.mul_le_mul (Nat.mul_le_mul h0 hlt) h2
      _ = 127 * (a 0 * a 1 * a 2) := by ring
  · calc 128 * (d 0 * d 1 * d 2) = d 0 * d 1 * (128 * d 2) := by ring
      _ ≤ a 0 * a 1 * (127 * a 2) := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) hlt
      _ = 127 * (a 0 * a 1 * a 2) := by ring

/-- `(tensor:smaller-call)` strictly decreases the sum of the dimensions. -/
theorem sum_smaller {a d : Fin 3 → ℕ} (h : SmallerCall a d) :
    d 0 + d 1 + d 2 < a 0 + a 1 + a 2 := by
  obtain ⟨hle, j, hj, hlt⟩ := h
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  fin_cases j <;> simp at hj hlt <;> omega

/-! ### Paths inside a segment -/

theorem segPath_book {g₀ g : CallSt} {π : ℕ} (h : SegPath R A.loc A.fib g₀ g π) : g.2 = g₀.2 := by
  cases h with
  | start => rfl
  | quot _ _ _ hb => exact hb
  | fibre _ _ _ _ hb => exact hb

theorem segPath_reach {g₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib g₀)
    (h : SegPath R A.loc A.fib g₀ g π) : Reach R A.loc A.fib g := by
  induction h with
  | start => exact hr
  | quot _ hpl hj _ ih => exact Reach.quot ih hpl hj
  | fibre _ hpl hj hpost _ ih => exact Reach.fibre ih hpl hj hpost

/-! ### Prunings of a segment -/

/-- A bounded pruning of a segment, with every call made at Step G3 bounded by `Mn`, bounds the
pruning of the whole computation below a segment call. -/
theorem prune_of_segPrune {b : Book} {Mn : ℕ} (hMn : 1 ≤ Mn)
    (hq : ∀ g pl j, Reach R A.loc A.fib g → g.2 = b → (A.loc g).1 = some pl → j < pl.1.length →
      (plQ g pl j).2 ≠ b → PruneBd R A.loc A.fib (plQ g pl j) Mn)
    (hf : ∀ g pl j a gs, Reach R A.loc A.fib g → g.2 = b → (A.loc g).1 = some pl →
      j < pl.1.length → PostT R (plQ g pl j) (some (a, gs)) → (A.fib (g, j, (a, gs))).2 ≠ b →
      PruneBd R A.loc A.fib (A.fib (g, j, (a, gs))) Mn)
    {g : CallSt} {S : ℕ} (hS : SegPrune R A.loc A.fib b g S) (hrg : Reach R A.loc A.fib g)
    (hout : g.2 ≠ b → PruneBd R A.loc A.fib g Mn) : PruneBd R A.loc A.fib g (S * Mn) := by
  induction hS with
  | out hne h1 => exact pruneBd_mono (hout hne) (Nat.le_mul_of_pos_left _ h1)
  | leaf hl h1 => exact .leaf hl (Nat.one_le_iff_ne_zero.2 (by positivity))
  | @node g M pl Mq Mf hb hpl _ _ hle ihq ihf =>
    refine .node pl (Mq * Mn) (Mf * Mn) hpl (fun j hj => ?_) (fun j hj a gs hpost => ?_) ?_
    · exact ihq j hj (Reach.quot hrg hpl hj) (hq g pl j hrg hb hpl hj)
    · exact ihf j hj a gs hpost (Reach.fibre hrg hpl hj hpost) (hf g pl j a gs hrg hb hpl hj hpost)
    · calc Mq * Mn + Mf * Mn + 1 ≤ (Mq + Mf + 1) * Mn := by nlinarith
        _ ≤ M * Mn := Nat.mul_le_mul_right _ hle

theorem segPrune_pos {b : Book} {g : CallSt} {S : ℕ} (h : SegPrune R A.loc A.fib b g S) :
    1 ≤ S := by
  cases h with
  | out _ h => exact h
  | leaf _ h => exact h
  | node _ _ _ _ _ _ _ hle => omega

section Run

variable (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4) (h2s : G2SolveSpec κ β C A.g2s)
  (hd : DeepOK R κ β C A Cb)
include h1 h4 h2s hd

/-- The comparison called by the first step of an initial call starts a segment. -/
theorem segStart_init {f : CallSt} (hf : TInv R f)
    (hr : Reach R A.loc A.fib f) (hi : ¬ Initialized f) : SegStart R A Cb (initChild f) := by
  have hib : initB f = false := by
    by_contra h; exact hi (initB_iff.1 (by simpa using h))
  have hpl : (A.loc f).1 = some ([idL f.1.m], [initChild f]) := by
    simp [Algs.loc, hib, initLoc, oneLoc, initChild]
  have hr' : Reach R A.loc A.fib (initChild f) := Reach.quot hr hpl (j := 0) (by simp)
  exact ⟨hr', initialized_bookWith _ _ _,
    segWork h1 h4 h2s hd hr' (initialized_bookWith _ _ _) fun i hi => refDim_bookWith _ _ _ hi,
    hd.lists_init f hf hr hi⟩

/-- The comparison called at Step G3 starts a segment. -/
theorem segStart_reset {f : CallSt} (hf : TInv R f)
    (hr : Reach R A.loc A.fib f) (hi : Initialized f) (hloc : A.loc f = resetLoc f) :
    SegStart R A Cb (resetChild f) := by
  have hpl : (A.loc f).1 = some ([idL f.1.m], [resetChild f]) := by
    rw [hloc]; simp [resetLoc, oneLoc, resetChild]
  have hr' : Reach R A.loc A.fib (resetChild f) := Reach.quot hr hpl (j := 0) (by simp)
  exact ⟨hr', initialized_bookWith _ _ _,
    segWork h1 h4 h2s hd hr' (initialized_bookWith _ _ _) fun i hi => refDim_bookWith _ _ _ hi,
    hd.lists_reset f hf hr hi hloc⟩

/-- The calls of a segment have the prime of its start. -/
theorem segPath_prime {g₀ g : CallSt} {π : ℕ} (hs : SegStart R A Cb g₀)
    (h : SegPath R A.loc A.fib g₀ g π) : pOf g = pOf g₀ := by
  induction h with
  | start => rfl
  | @quot g pl j π hp hpl hj hb ih =>
    have hrg := segPath_reach hs.reach hp
    have hgi := initialized_congr (segPath_book hp) hs.init
    exact ((child_cases h1 h4 hd.keep (reach_tinv h1 h4 h2s hd hrg) hrg hgi hpl).1 j hj).1.trans
      ih
  | @fibre g pl j π a gs hp hpl hj hpost hb ih =>
    have hrg := segPath_reach hs.reach hp
    have hgi := initialized_congr (segPath_book hp) hs.init
    exact ((child_cases h1 h4 hd.keep (reach_tinv h1 h4 h2s hd hrg) hrg hgi hpl).2 j hj a gs
      hpost).1.trans ih

/-- The calls of a segment that make a call at Step G3. -/
def ResetIn (R : TRoot) (A : Algs) (g₀ g : CallSt) : Prop :=
  Reach R A.loc A.fib g ∧ g.2 = g₀.2 ∧ SmallerNow g ∧ ¬ ZeroN g ∧ A.loc g = resetLoc g

/-- One segment: a pruning of the computation below a segment start has at most `P · Mn` calls,
if the calls made at Step G3 in the segment have prunings of at most `Mn` calls. -/
theorem prune_start {g₀ : CallSt} {Mn : ℕ} (hs : SegStart R A Cb g₀) (hMn : 1 ≤ Mn)
    (hres : ∀ g, ResetIn R A g₀ g → PruneBd R A.loc A.fib (resetChild g) Mn) :
    PruneBd R A.loc A.fib g₀ (1000 * (Nat.log 2 R.L + 1) ^ 6 * Mn) := by
  refine prune_of_segPrune hMn (fun g pl j hrg hb hpl hj hne => ?_)
    (fun g pl j a gs hrg hb hpl hj hpost hne => ?_) hs.work hs.reach (fun h => absurd rfl h)
  · have hgi := initialized_congr hb hs.init
    have hg := reach_tinv h1 h4 h2s hd hrg
    rcases ((child_cases h1 h4 hd.keep hg hrg hgi hpl).1 j hj).2 with hq | ⟨hsm, hnz, hloc, hc⟩
    · exact absurd (hq.trans hb) hne
    · rw [hc]; exact hres g ⟨hrg, hb, hsm, hnz, hloc⟩
  · have hgi := initialized_congr hb hs.init
    have hg := reach_tinv h1 h4 h2s hd hrg
    rcases ((child_cases h1 h4 hd.keep hg hrg hgi hpl).2 j hj a gs hpost).2 with hq | hl
    · exact absurd (hq.trans hb) hne
    · exact .leaf hl hMn

/-- A reset in a segment: the reset call starts a segment whose product of reference dimensions
is at least `1` and at most `127/128` of that of the segment. -/
theorem resetIn_prod {g₀ g : CallSt} (hs : SegStart R A Cb g₀) (h : ResetIn R A g₀ g) :
    SegStart R A Cb (resetChild g) ∧ 1 ≤ refProd (resetChild g) ∧
      128 * refProd (resetChild g) ≤ 127 * refProd g₀ := by
  obtain ⟨hrg, hb, hsm, hnz, hloc⟩ := h
  have hgi := initialized_congr hb hs.init
  have hg := reach_tinv h1 h4 h2s hd hrg
  have hp : refProd (resetChild g) = g.1.d 0 * g.1.d 1 * g.1.d 2 := by
    simp only [refProd, resetChild, refDim_bookWith _ _ _ (show 0 < 3 by norm_num),
      refDim_bookWith _ _ _ (show 1 < 3 by norm_num),
      refDim_bookWith _ _ _ (show 2 < 3 by norm_num)]
  refine ⟨segStart_reset h1 h4 h2s hd hg hrg hgi hloc, ?_, ?_⟩
  · rw [hp]
    have e0 := dims_pos hg hnz 0 (by norm_num)
    have e1 := dims_pos hg hnz 1 (by norm_num)
    have e2 := dims_pos hg hnz 2 (by norm_num)
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
  · rw [hp]
    have := prod_smaller hsm
    simpa [refProd, refDim_congr hb] using this

/-- **Prunings over all segments** (`tensor:algorithm-running-time`): below a segment start with
`∏_i a_i · 127^n ≤ 128^n`, a pruning has at most `P^{n+1}` calls, `P = c (log₂ L + 1)^k`. -/
theorem prune_seg (n : ℕ) : ∀ g₀, SegStart R A Cb g₀ → refProd g₀ * 127 ^ n ≤ 128 ^ n →
    PruneBd R A.loc A.fib g₀ ((1000 * (Nat.log 2 R.L + 1) ^ 6) ^ (n + 1)) := by
  induction n with
  | zero =>
    intro g₀ hs hn
    have h := prune_start h1 h4 h2s hd hs le_rfl (Mn := 1) fun g hg => by
      obtain ⟨-, hpos, hlt⟩ := resetIn_prod h1 h4 h2s hd hs hg
      simp at hn
      omega
    simpa using h
  | succ n ih =>
    intro g₀ hs hn
    have hP : 1 ≤ 1000 * (Nat.log 2 R.L + 1) ^ 6 := segPrune_pos hs.work
    have h := prune_start h1 h4 h2s hd hs (Mn := (1000 * (Nat.log 2 R.L + 1) ^ 6) ^ (n + 1))
      (Nat.one_le_pow _ _ hP) fun g hg => by
      obtain ⟨hs', -, hlt⟩ := resetIn_prod h1 h4 h2s hd hs hg
      refine ih _ hs' ?_
      have h128 : 128 * (refProd (resetChild g) * 127 ^ n) ≤ 128 * 128 ^ n := by
        calc 128 * (refProd (resetChild g) * 127 ^ n)
            = (128 * refProd (resetChild g)) * 127 ^ n := by ring
          _ ≤ (127 * refProd g₀) * 127 ^ n := Nat.mul_le_mul_right _ hlt
          _ = refProd g₀ * 127 ^ (n + 1) := by ring
          _ ≤ 128 ^ (n + 1) := hn
          _ = 128 * 128 ^ n := by ring
      omega
    rwa [← pow_succ'] at h

/-! ### Paths -/

/-- One segment: the products along paths from a segment start, if those from the calls made at
Step G3 in the segment telescope. -/
theorem path_start {g₀ : CallSt} (hs : SegStart R A Cb g₀)
    (hres : ∀ g, ResetIn R A g₀ g → pOf g = pOf g₀ → ∀ h π, Path R A.loc A.fib (resetChild g) h π →
      π * tlen A.loc h ≤ pOf g₀ ^ (Cb * (g.1.d 0 + g.1.d 1 + g.1.d 2))) :
    ∀ h π, Path R A.loc A.fib g₀ h π → π * tlen A.loc h ≤ pOf g₀ ^ (Cb * refSum g₀) := by
  suffices H : ∀ g π₀, SegPath R A.loc A.fib g₀ g π₀ → ∀ h π, Path R A.loc A.fib g h π →
      π₀ * π * tlen A.loc h ≤ pOf g₀ ^ (Cb * refSum g₀) by
    intro h π hp
    simpa using H g₀ 1 .start h π hp
  intro g π₀ hsp h π hp
  induction hp generalizing π₀ with
  | refl g => simpa using (hs.lists g π₀ hsp).1
  | @quot g h pl j π hpl hj hp ih =>
    have hrg := segPath_reach hs.reach hsp
    have hb := segPath_book hsp
    have hgi := initialized_congr hb hs.init
    have hg := reach_tinv h1 h4 h2s hd hrg
    rcases ((child_cases h1 h4 hd.keep hg hrg hgi hpl).1 j hj).2 with hq | ⟨hsm, hnz, hloc, hc⟩
    · have := ih (π₀ * pl.1.length) (.quot hsp hpl hj (hq.trans hb))
      calc π₀ * (pl.1.length * π) * tlen A.loc h = π₀ * pl.1.length * π * tlen A.loc h := by ring
        _ ≤ _ := this
    · have hpl' : pl = ([idL g.1.m], [resetChild g]) := by
        rw [hloc] at hpl; simp [resetLoc, oneLoc] at hpl; exact hpl.symm
      subst hpl'
      rw [hc] at hp
      have h1' := (hs.lists g π₀ hsp).2 hloc
      have h2' := hres g ⟨hrg, hb, hsm, hnz, hloc⟩ (segPath_prime h1 h4 h2s hd hs hsp) h π hp
      obtain ⟨hle, -⟩ := hsm
      have e0 := hle 0
      have e1 := hle 1
      have e2 := hle 2
      simp only [refDim_congr hb] at e0 e1 e2
      have hsum : (refDim g₀ 0 - g.1.d 0 + (refDim g₀ 1 - g.1.d 1) + (refDim g₀ 2 - g.1.d 2)) +
          (g.1.d 0 + g.1.d 1 + g.1.d 2) = refSum g₀ := by
        simp only [refSum]; simp at e0 e1 e2; omega
      calc π₀ * ([idL g.1.m].length * π) * tlen A.loc h = π₀ * (π * tlen A.loc h) := by simp; ring
        _ ≤ pOf g₀ ^ (Cb * (refDim g₀ 0 - g.1.d 0 + (refDim g₀ 1 - g.1.d 1) +
              (refDim g₀ 2 - g.1.d 2))) * pOf g₀ ^ (Cb * (g.1.d 0 + g.1.d 1 + g.1.d 2)) :=
            Nat.mul_le_mul h1' h2'
        _ = pOf g₀ ^ (Cb * refSum g₀) := by rw [← pow_add, ← mul_add, hsum]
  | @fibre g h pl j π a gs hpl hj hpost hp ih =>
    have hrg := segPath_reach hs.reach hsp
    have hb := segPath_book hsp
    have hgi := initialized_congr hb hs.init
    have hg := reach_tinv h1 h4 h2s hd hrg
    rcases ((child_cases h1 h4 hd.keep hg hrg hgi hpl).2 j hj a gs hpost).2 with hq | hl
    · have := ih (π₀ * pl.1.length) (.fibre hsp hpl hj hpost (hq.trans hb))
      calc π₀ * (pl.1.length * π) * tlen A.loc h = π₀ * pl.1.length * π * tlen A.loc h := by ring
        _ ≤ _ := this
    · obtain ⟨rfl, rfl⟩ := path_of_leaf hl hp
      have h1' := (hs.lists g π₀ hsp).1
      rw [tlen_some hpl] at h1'
      rw [tlen_none hl]
      calc π₀ * (pl.1.length * 1) * 1 = π₀ * pl.1.length := by ring
        _ ≤ π₀ * max 1 pl.1.length := Nat.mul_le_mul_left _ (le_max_right _ _)
        _ ≤ _ := h1'

/-- **Paths over all segments** (`tensor:algorithm-running-time`): from a segment start with reference
dimensions `a_i`, the product of the candidate-list sizes along a path is at most
`p^{Cb Σ_i a_i}`. -/
theorem path_seg (s : ℕ) : ∀ g₀, SegStart R A Cb g₀ → refSum g₀ = s →
    ∀ h π, Path R A.loc A.fib g₀ h π → π * tlen A.loc h ≤ pOf g₀ ^ (Cb * refSum g₀) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro g₀ hs hsum
    refine path_start h1 h4 h2s hd hs fun g hg hpg h π hp => ?_
    obtain ⟨hrg, hb, hsm, hnz, hloc⟩ := hg
    have hgi := initialized_congr hb hs.init
    have hgt := reach_tinv h1 h4 h2s hd hrg
    have hs' := segStart_reset h1 h4 h2s hd hgt hrg hgi hloc
    have hrs : refSum (resetChild g) = g.1.d 0 + g.1.d 1 + g.1.d 2 := by
      simp only [refSum, resetChild, refDim_bookWith _ _ _ (show 0 < 3 by norm_num),
        refDim_bookWith _ _ _ (show 1 < 3 by norm_num),
        refDim_bookWith _ _ _ (show 2 < 3 by norm_num)]
    have hlt : refSum (resetChild g) < s := by
      rw [hrs, ← hsum]
      have := sum_smaller hsm
      simpa [refSum, refDim_congr hb] using this
    have := ih _ hlt _ hs' rfl h π hp
    have hprime : pOf (resetChild g) = pOf g₀ := hpg
    rwa [hprime, hrs] at this

end Run

end GroupIso.ThreeTensor.W3Deep
