import GroupIso.ThreeTensor.TTI2.Deep.G5.OrbitBound
import GroupIso.ThreeTensor.TTI2.Deep.G4.Main
import GroupIso.ThreeTensor.TTI2.Deep.G1.Main
import GroupIso.ThreeTensor.TTI2.Deep.Img
import GroupIso.ThreeTensor.TTI2.LocCorrect

/-!
# Part (ii) of `tensor:recursive-call-bounds`: the subspace orbits of Steps G4 and G5

`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), first paragraph of its proof (`tensor:g7-image-budget`): "A
subspace orbit is paid for by the dimension loss in Lemma `tensor:balanced-subspace`, or by
`O(Σ_i a_i)` if the branch completes locally. Its flagged comparisons reach completion or a reset
before another image choice. It suffices to sum the charges for contractions preceding this
possible last orbit."

This file proves that reduction for the dispatcher whose Step G5 is the proved `W6Deep.g5A C`
(`C ≥ 17`) and whose remaining steps (G6, G7, T0–T4) are some `g6`, `fib6`:

* `w6`, `SegPathW`, `OrbitStep`, `SegLists6`: along a path in a segment, only the candidate lists
  of `g6` are counted (`w6`); `SegLists6 R A C Cb f₀` asks that their product up to any call `g`
  of the segment be at most `p^{Cb Σ_i a_i}` (`tensor:g7-image-budget`), and at most
  `p^{Cb (Σ_i (a_i - dim A_i(g)) + min_i a_i)}` when the local step of `g` is a reset at Step G3
  (`tensor:g7-image-budget`) or a subspace orbit of Step G4 or G5 (`OrbitStep`). This is what the proof of
  `tensor:g7-image-budget` gives for the contraction charges before the last orbit: they telescope
  into the dimension loss `Σ_i (a_i - dim A_i(g))`, up to at most six exceptional charges of
  `6 c₀`, `c₀ = min_i a_i` (`tensor:g7-image-budget`). (Until wave 8 the strong bound was asked at
  every call of the segment; the paper gives it only at a reset, `tensor:g7-image-budget`, and at a
  call with a balanced-subspace orbit it is the sum of the charges preceding that last orbit.)
* `segLists_of_six`: then the full part (ii) holds (`W3Deep.SegLists`, with the constant
  `129 Cb + 3`): a subspace orbit of Step G4 has at most `2^s ≤ p^{dim A_k}` members
  (`G4Shape`), one of Step G5 at most `p^{dim A_k}` (`orbL5_le_pow`); the children of either meet
  `(tensor:smaller-call)` with `dim A_k' ≤ 2 dim A_k / 3`, and below a call meeting it the
  segment only splits along invariant subspaces (Step G1) until a reset at Step G3, so no further
  list occurs and the dimension loss at the reset is at least `dim A_k / 3` and at least
  `c₀ / 128`.
-/

namespace GroupIso.W7Deep

open GroupIso.Deg2.Alg (CallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot CallOK)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (SegPath tlen G5Stage G5Keep SegLists refSum initChild
  resetChild)

variable {R : TRoot}

/-! ### The lists of Steps G6, G7 and T0–T4 along a segment -/

open Classical in
/-- **The weight of a call for the lists of Steps G6, G7 and T0–T4**: the number of cosets of
its plan if it reaches Steps G5–G7 and T0–T4 (`G5Stage`) and Step G5 does not apply, `1`
otherwise. -/
noncomputable def w6 (A : Algs) (C : ℕ) (g : CallSt) : ℕ :=
  if G5Stage A g ∧ GroupIso.W6Deep.g5A C g = none then tlen A.loc g else 1

/-- **A path inside a segment with weights**: as `W3Deep.SegPath`, with the product of the
weights `wt` of the calls passed. -/
inductive SegPathW (R : TRoot) (loc : CallSt → TLoc) (fib : FibIn → CallSt) (wt : CallSt → ℕ)
    (f₀ : CallSt) : CallSt → ℕ → Prop
  | start : SegPathW R loc fib wt f₀ f₀ 1
  | quot {g : CallSt} {pl : TPlan} {j π : ℕ} : SegPathW R loc fib wt f₀ g π →
      (loc g).1 = some pl → j < pl.1.length → (plQ g pl j).2 = f₀.2 →
      SegPathW R loc fib wt f₀ (plQ g pl j) (π * wt g)
  | fibre {g : CallSt} {pl : TPlan} {j π : ℕ} {a : List ℕ} {gs : List (List ℕ)} :
      SegPathW R loc fib wt f₀ g π → (loc g).1 = some pl → j < pl.1.length →
      PostT R (plQ g pl j) (some (a, gs)) → (fib (g, j, (a, gs))).2 = f₀.2 →
      SegPathW R loc fib wt f₀ (fib (g, j, (a, gs))) (π * wt g)

/-- The dimension loss `Σ_i (a_i - dim A_i(g))` of the call `g` in the segment of `f₀`. -/
def lossSum (f₀ g : CallSt) : ℕ :=
  (refDim f₀ 0 - g.1.d 0) + (refDim f₀ 1 - g.1.d 1) + (refDim f₀ 2 - g.1.d 2)

/-- The least reference dimension `c₀ = min_i a_i` (`tensor:g7-image-budget`). -/
def minRef (f₀ : CallSt) : ℕ := min (refDim f₀ 0) (min (refDim f₀ 1) (refDim f₀ 2))

/-- **The local step of the call `g` is at Step G4 or G5** in the dispatcher `A` whose Step G5 is
`W6Deep.g5A C`: the call is initialized, `N ≠ 0`, Steps G1 and G2 pass, the reset test of Step G3
fails, and Step G4 or Step G5 applies. On the calls of a run, these are the calls whose plan is a
subspace orbit of Step G4 or G5 (`tensor:group-reductions`). -/
def OrbitStep (A : Algs) (C : ℕ) (g : CallSt) : Prop :=
  Initialized g ∧ ¬ ZeroN g ∧ A.g1 g = none ∧ A.g2p g = none ∧ ¬ SmallerNow g ∧
    (A.g4 g ≠ none ∨ GroupIso.W6Deep.g5A C g ≠ none)

/-- **Part (ii) of `tensor:recursive-call-bounds` for the lists of Steps G6, G7 and T0–T4**
(`tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`) in the segment starting at `f₀`, with the
constant `Cb`: along a path in the segment from `f₀` to `g`, the product of the candidate-list
sizes of Steps G6, G7 and T0–T4 is at most `p^{Cb Σ_i a_i}` (the bound of `tensor:g7-image-budget` at a
local completion or an intermediate computation), and at most
`p^{Cb (Σ_i (a_i - dim A_i(g)) + min_i a_i)}` when the local step of `g` is a reset at Step G3
(the bound of `tensor:g7-image-budget`, since then `Σ_i (a_i - dim A_i(g)) ≥ min_i a_i / 128`) or a subspace
orbit of Step G4 or G5 (`OrbitStep`: the charges for the contractions preceding this possible last
orbit, `tensor:g7-image-budget`, telescope into the dimension loss up to at most six exceptional
charges of `6 c₀`, `c₀ = min_i a_i`, `tensor:g7-image-budget`). -/
def SegLists6 (R : TRoot) (A : Algs) (C Cb : ℕ) (f₀ : CallSt) : Prop :=
  ∀ g π, SegPathW R A.loc A.fib (w6 A C) f₀ g π →
    π ≤ pOf f₀ ^ (Cb * refSum f₀) ∧
      ((A.loc g = resetLoc g ∨ OrbitStep A C g) →
        π ≤ pOf f₀ ^ (Cb * (lossSum f₀ g + minRef f₀)))

/-! ### Elementary facts -/

theorem segPath_book' {A : Algs} {f₀ g : CallSt} {π : ℕ} (h : SegPath R A.loc A.fib f₀ g π) :
    g.2 = f₀.2 := by
  cases h with
  | start => rfl
  | quot _ _ _ hb => exact hb
  | fibre _ _ _ _ hb => exact hb

theorem segPath_reach' {A : Algs} {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀)
    (h : SegPath R A.loc A.fib f₀ g π) : Reach R A.loc A.fib g := by
  induction h with
  | start => exact hr
  | quot _ hpl hj _ ih => exact Reach.quot ih hpl hj
  | fibre _ hpl hj hpost _ ih => exact Reach.fibre ih hpl hj hpost

theorem refDim_eq_of_book {g f₀ : CallSt} (h : g.2 = f₀.2) (i : ℕ) : refDim g i = refDim f₀ i := by
  simp [refDim, h]

theorem smallerNow_of_le' {g g' : CallSt} (h : SmallerNow g) (hb : g'.2 = g.2)
    (hle : ∀ i < 3, g'.1.d i ≤ g.1.d i) : SmallerNow g' := by
  obtain ⟨hall, j, hj, hlt⟩ := h
  have hr : ∀ i, refDim g' i = refDim g i := refDim_eq_of_book hb
  refine ⟨fun i => ?_, j, by simpa [hr] using hj, ?_⟩
  · simp only [hr]; exact (hle i i.2).trans (hall i)
  · simp only [hr]; exact (Nat.mul_le_mul_left 128 (hle j j.2)).trans hlt

theorem not_smallerNow_of_eq' {g : CallSt} (h : ∀ i < 3, refDim g i = g.1.d i) :
    ¬ SmallerNow g := by
  rintro ⟨-, j, hj, hlt⟩
  have := h j j.2
  simp only [this] at hj hlt
  omega

theorem layer_le' {g q : CallSt} {k : ℕ} (hq : QLayer g q k) : ∀ i < 3, q.1.d i ≤ g.1.d i := by
  intro i hi
  by_cases hik : i = k
  · subst hik; exact le_of_lt hq.lt
  · exact le_of_eq (hq.other i hi hik)

/-- A layer of at most two thirds of an argument meets `(tensor:smaller-call)`. -/
theorem smallerNow_of_third' {g q : CallSt} {k : ℕ} (hg : TInv R g) (hi : Initialized g)
    (hq : QLayer g q k) (h3 : 3 * q.1.d k ≤ 2 * g.1.d k) (hpos : 1 ≤ g.1.d k) :
    SmallerNow q := by
  have hb := bookOK_of_init hg hi
  have hk := hq.k_lt
  have hr : ∀ i, refDim q i = refDim g i := refDim_eq_of_book hq.book
  have hgk := hb.dim_le k hk
  refine ⟨fun i => ?_, ⟨k, hk⟩, by simp only [hr]; omega, ?_⟩
  · simp only [hr]; exact (layer_le' hq i i.2).trans (hb.dim_le i i.2)
  · simp only [hr]; omega

/-- In a segment, a call meeting the reset test has lost at least `min_i a_i / 128`. -/
theorem minRef_le_of_smaller {f₀ g : CallSt} (hb : g.2 = f₀.2) (h : SmallerNow g) :
    minRef f₀ ≤ 128 * lossSum f₀ g := by
  obtain ⟨-, j, hj, hlt⟩ := h
  have hr : ∀ i, refDim g i = refDim f₀ i := refDim_eq_of_book hb
  simp only [hr] at hj hlt
  unfold minRef lossSum
  fin_cases j <;> simp at hj hlt <;> omega

theorem lossSum_le (f₀ g : CallSt) : lossSum f₀ g ≤ refSum f₀ := by
  unfold lossSum refSum; omega

theorem minRef_le (f₀ : CallSt) : minRef f₀ ≤ refSum f₀ := by
  unfold minRef refSum; omega

/-! ### The calls of a run -/

section Run

variable {A : Algs}

/-- The calls of a run satisfy the invariant, when the local step is correct on them. -/
theorem reach_tinv' (hloc : ∀ f, TInv R f → Reach R A.loc A.fib f →
      LocCorrect R (TInv R) A.fib f (A.loc f))
    {f : CallSt} (hr : Reach R A.loc A.fib f) : TInv R f := by
  induction hr with
  | root hroot => exact tinv_root hroot
  | @quot f pl j hrf hpl hj ih => exact ((hloc f ih hrf).2 pl hpl).quot j hj |>.1
  | @fibre f pl j a gs hrf hpl hj hpost ih =>
    exact ((hloc f ih hrf).2 pl hpl).fib j hj a gs hpost |>.1

/-- On a call reaching Steps G5–G7 and T0–T4, the dispatcher runs `g5`. -/
theorem loc_of_stage (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4) {g : CallSt}
    (hg : TInv R g) (hst : G5Stage A g) :
    A.loc g = A.g5 g ∧ ∀ x : FibIn, x.1 = g → A.fib x = A.fib5 x := by
  obtain ⟨hi, hnz, hirr, hg2, hns, hprim⟩ := hst
  have hib : initB g = true := initB_iff.2 hi
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact hnz ((zeroB_iff hg).1 h)
  have hg1 : A.g1 g = none := ((h1.2.2 R g hg hi hnz).1).2 hirr
  have hs : smallerB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact hns (smallerB_iff.1 h)
  have hg4 : A.g4 g = none := ((h4.2.2 R g hg hi hnz hirr).1).2 hprim
  refine ⟨?_, fun x hx => ?_⟩
  · simp [Algs.loc, hib, hz, Algs.afterZero, hg1, Algs.afterG1, hg2, Algs.afterG2, hs, hg4]
  · subst hx
    simp [Algs.fib, hib, hz, Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs, hg4]

/-- **The plan of an initialized call not reaching Steps G5–G7 and T0–T4**: a split of Step G1,
a reset at Step G3, or a split of Step G4 (with at most `2^s` cosets; Steps G1 and G2 pass and
Step G4 applies). -/
theorem cases_nonstage (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4) {g : CallSt}
    (hg : TInv R g) (hi : Initialized g) (hst : ¬ G5Stage A g) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) :
    (pl.1.length = 1 ∧ ∃ k, (QLayer g (plQ g pl 0) k ∧ CarriesOrig R g (plQ g pl 0)) ∧
      ∀ a gs, PostT R (plQ g pl 0) (some (a, gs)) →
        FLayer g (plQ g pl 0) (A.fib (g, 0, (a, gs))) k ∧ CarriesOrig R g (A.fib (g, 0, (a, gs))))
    ∨ (SmallerNow g ∧ pl = ([idL g.1.m], [resetChild g]) ∧
      ∀ j a gs, A.fib (g, j, (a, gs)) = trivFib (g, j, (a, gs)))
    ∨ (¬ SmallerNow g ∧ ¬ ZeroN g ∧ A.g1 g = none ∧ A.g2p g = none ∧ A.g4 g ≠ none ∧
      ∃ k s, 2 ≤ s ∧ s ≤ g.1.d k ∧ pl.1.length ≤ 2 ^ s ∧
      ∀ j < pl.1.length, (QLayer g (plQ g pl j) k ∧ 3 * (plQ g pl j).1.d k ≤ 2 * g.1.d k ∧
        CarriesOrig R g (plQ g pl j)) ∧
      ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
        FLayer g (plQ g pl j) (A.fib (g, j, (a, gs))) k ∧
          3 * (A.fib (g, j, (a, gs))).1.d k ≤ 2 * g.1.d k ∧ CarriesOrig R g (A.fib (g, j, (a, gs))))
    := by
  have hib : initB g = true := initB_iff.2 hi
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, h1s⟩ := h1f R g hg hi hnz
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hg1 : A.g1 g with _ | o
  · rw [hg1] at hpl
    simp only [Option.elim_none] at hpl
    have hirr := h1n.1 hg1
    unfold Algs.afterG1 at hpl
    rcases hg2 : A.g2p g with _ | J
    · rw [hg2] at hpl
      simp only [Option.elim_none] at hpl
      unfold Algs.afterG2 at hpl
      by_cases hs : smallerB g = true
      · simp only [hs, ↓reduceIte] at hpl
        refine Or.inr (Or.inl ⟨smallerB_iff.1 hs, ?_, fun j a gs => ?_⟩)
        · simp [resetLoc, oneLoc] at hpl; exact hpl.symm
        · rw [hfib _ rfl]
          simp [Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · exact absurd ⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩ hst
        · rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨k, s, hs2, hsk, hlen, hsh⟩ := (h4s o hg4).2 pl hpl
          have e : ∀ j a gs, A.fib (g, j, (a, gs)) = A.fib4 (g, j, (a, gs)) := fun j a gs => by
            rw [hfib _ rfl]
            simp [Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs, hg4]
          refine Or.inr (Or.inr ⟨hns, hnz, rfl, rfl, by simp, k, s, hs2, hsk, hlen,
            fun j hj => ⟨(hsh j hj).1,
            fun a gs hpost => ?_⟩⟩)
          rw [e]
          exact (hsh j hj).2 a gs hpost
    · rw [hg2] at hpl
      simp at hpl
  · rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hlen, -, -, k, hq, hsh⟩ := (h1s o hg1).2 pl hpl
    refine Or.inl ⟨hlen, k, hq, fun a gs hpost => ?_⟩
    have e : A.fib (g, 0, (a, gs)) = A.fib1 (g, 0, (a, gs)) := by
      rw [hfib _ rfl]
      simp [Algs.fibZero, hg1]
    rw [e]
    exact hsh a gs hpost

end Run

/-! ### The plans of Step G5 -/

/-- The quotient calls of a plan of Step G5 on the argument `k` change only the argument `k`. -/
theorem plan5_d {f : CallSt} {k j i : ℕ} (hj : j < (GroupIso.W6Deep.plan5 f k).1.length)
    (hi : i < 3) (hik : i ≠ k) : (plQ f (GroupIso.W6Deep.plan5 f k) j).1.d i = f.1.d i := by
  have hj' : j < (GroupIso.W6Deep.repsL5 f k).length := by
    simpa [GroupIso.W6Deep.plan5] using hj
  have e : plQ f (GroupIso.W6Deep.plan5 f k) j = GroupIso.W5Deep.qCallG
      (GroupIso.W5Deep.rCall f ((GroupIso.W6Deep.repsL5 f k).getD j []) (GroupIso.W6Deep.gK5 f.1 k))
      k (GroupIso.W6Deep.subL5 f.1 k) := by
    simp only [plQ, GroupIso.W6Deep.plan5]
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      ← List.getD_eq_getElem _ [] hj']
  rw [e, GroupIso.W5Deep.qCallG_d hi]
  simp [GroupIso.W4Deep.cdim, hik, GroupIso.W5Deep.rCall, GroupIso.Deg2.Alg2.fibInst,
    QTMTInst.d]

/-- **The plans of Step G5 in the cost argument** (`tensor:balanced-subspace`, `tensor:G4-proof`): on a call reaching Step G5 to which Step G5 applies, for `C ≥ 17`, the plan has at
most `p^{dim A_k}` cosets, and its children are layers of the argument `k` of dimension at most
`2 dim A_k / 3` carrying the original spaces. -/
theorem g5_plan_facts {A : Algs} {C : ℕ} (hC : 17 ≤ C) {g : CallSt} (hg : TInv R g)
    (hst : G5Stage A g) {o : TLoc} (h5 : GroupIso.W6Deep.g5A C g = some o) {pl : TPlan}
    (hpl : o.1 = some pl) :
    ∃ k < 3, pl.1.length ≤ pOf g ^ g.1.d k ∧ 0 < g.1.d k ∧ ∀ j < pl.1.length,
      (QLayer g (plQ g pl j) k ∧ 3 * (plQ g pl j).1.d k ≤ 2 * g.1.d k ∧
        CarriesOrig R g (plQ g pl j)) ∧
      ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
        FLayer g (plQ g pl j) (GroupIso.W6Deep.fib5A C (g, j, (a, gs))) k ∧
          3 * (GroupIso.W6Deep.fib5A C (g, j, (a, gs))).1.d k ≤ 2 * g.1.d k ∧
          CarriesOrig R g (GroupIso.W6Deep.fib5A C (g, j, (a, gs))) := by
  obtain ⟨hi, hnz, hirr, -, -, hprim⟩ := hst
  cases hk5 : GroupIso.W6Deep.findK5 C g with
  | none => simp [GroupIso.W6Deep.g5A, hk5] at h5
  | some k5 =>
  have ho : o = (some (GroupIso.W6Deep.plan5 g k5), none) := by
    simp only [GroupIso.W6Deep.g5A, hk5, Option.elim_some, Option.some.injEq] at h5
    exact h5.symm
  have hplE : pl = GroupIso.W6Deep.plan5 g k5 := by
    rw [ho] at hpl; simpa using hpl.symm
  obtain ⟨hk, htest⟩ := GroupIso.W6Deep.findK5_spec hk5
  have hG := (test5_iff_paper hg hnz hk (hirr k5 hk) (hprim k5 hk) hi hC).1 htest
  have hlen : pl.1.length ≤ pOf g ^ g.1.d k5 := by
    rw [hplE]
    simpa [GroupIso.W6Deep.plan5, GroupIso.W6Deep.repsL5] using
      orbL5_le_pow hg hnz hk (hirr k5 hk) (hprim k5 hk) hi hC hG
  obtain ⟨-, hlay⟩ := GroupIso.W6Deep.g5_correct C R g hg hi o h5
  obtain ⟨k', hk', hd', hch⟩ := hlay pl hpl
  by_cases h0 : pl.1.length = 0
  · exact ⟨k5, hk, hlen, GroupIso.W4Deep.dims_pos' hg hnz k5 hk, fun j hj => by omega⟩
  have hkk : k' = k5 := by
    by_contra hne
    have hq := ((hch 0 (by omega)).1).1
    have := plan5_d (f := g) (k := k5) (j := 0) (i := k') (by rw [← hplE]; omega) hk' hne
    rw [← hplE] at this
    have := hq.lt
    omega
  subst hkk
  exact ⟨k', hk', hlen, hd', hch⟩

/-- **Step G5 does not apply exactly when the paper's condition fails** (`tensor:G5`): on
a call reaching Steps G5–G7 and T0–T4, for `C ≥ 17`, if `W6Deep.g5A C` passes, no argument meets
the paper's condition of Step G5. -/
theorem not_paper_of_none {A : Algs} {C : ℕ} (hC : 17 ≤ C) {f : CallSt} (hf : TInv R f)
    (hst : G5Stage A f) (h5 : GroupIso.W6Deep.g5A C f = none) : ∀ k < 3, ¬ G5Paper C f k := by
  obtain ⟨hi, hnz, hirr, -, -, hprim⟩ := hst
  have hk5 : GroupIso.W6Deep.findK5 C f = none := by
    cases h : GroupIso.W6Deep.findK5 C f with
    | none => rfl
    | some k => simp [GroupIso.W6Deep.g5A, h] at h5
  have htest : ∀ k < 3, GroupIso.W6Deep.test5 C f k = false := by
    intro k hk
    unfold GroupIso.W6Deep.findK5 at hk5
    split_ifs at hk5 with h0 h1 h2
    interval_cases k
    · simpa using h0
    · simpa using h1
    · simpa using h2
  intro k hk hG
  have := (test5_iff_paper hf hnz hk (hirr k hk) (hprim k hk) hi hC).2 hG
  rw [htest k hk] at this
  exact Bool.false_ne_true this

/-! ### The children of a call in a segment -/

section Glue

variable {A : Algs} {C : ℕ} {g6 : CallSt → TLoc} {fib6 : FibIn → CallSt}
  (hC : 17 ≤ C) (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
  (h5some : ∀ f, G5Stage A f → ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)))
  (h5none : ∀ f, G5Stage A f → GroupIso.W6Deep.g5A C f = none → A.g5 f = g6 f ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib6 (f, j, (a, gs)))
  (hkeep6 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → G5Keep R g6 fib6 f)

theorem segPathW_book {wt : CallSt → ℕ} {f₀ g : CallSt} {π : ℕ}
    (h : SegPathW R A.loc A.fib wt f₀ g π) : g.2 = f₀.2 := by
  cases h with
  | start => rfl
  | quot _ _ _ hb => exact hb
  | fibre _ _ _ _ hb => exact hb

include hC h1 h4 h5some h5none hkeep6 in
/-- **The children of a call of a run, by the step that made the plan**: for the coset `j` of
the plan of `g`, and `c` its quotient call or a fibre call after a complete answer of it, either
the plan is one of Steps G6, G7, T0–T4 (weight its length), or a split of Step G1 (one coset,
weight `1`, `c` no larger), or a split of Step G4 or G5 (weight `1`, `OrbitStep`, at most
`p^{dim A_k}` cosets, `c` a layer of at most two thirds of `A_k`), or a reset at Step G3 (then `c` leaves the
segment). -/
theorem child_facts {g : CallSt} (hg : TInv R g) (hrg : Reach R A.loc A.fib g)
    (hi : Initialized g) {pl : TPlan} (hpl : (A.loc g).1 = some pl) {j : ℕ}
    (hj : j < pl.1.length) {c : CallSt}
    (hc : c = plQ g pl j ∨ ∃ a gs, PostT R (plQ g pl j) (some (a, gs)) ∧
      c = A.fib (g, j, (a, gs))) :
    (¬ SmallerNow g ∧ w6 A C g = pl.1.length ∧ pOf c = pOf g ∧ c.2 = g.2)
    ∨ (pl.1.length = 1 ∧ w6 A C g = 1 ∧ (∀ i < 3, c.1.d i ≤ g.1.d i) ∧ pOf c = pOf g)
    ∨ (¬ SmallerNow g ∧ w6 A C g = 1 ∧ OrbitStep A C g ∧
      ∃ k < 3, pl.1.length ≤ pOf g ^ g.1.d k ∧ 1 ≤ g.1.d k ∧
      QLayer g c k ∧ 3 * c.1.d k ≤ 2 * g.1.d k ∧ pOf c = pOf g)
    ∨ (SmallerNow g ∧ pl.1.length = 1 ∧ c.2 ≠ g.2) := by
  classical
  have hpg : 2 ≤ pOf g := hg.ok.1.1.two_le
  by_cases hst : G5Stage A g
  · obtain ⟨hlg, hfg⟩ := loc_of_stage h1 h4 hg hst
    have hns : ¬ SmallerNow g := hst.2.2.2.2.1
    cases h5 : GroupIso.W6Deep.g5A C g with
    | none =>
      obtain ⟨hg6, hf6⟩ := h5none g hst h5
      have hw : w6 A C g = pl.1.length := by
        have hl : 0 < pl.1.length := by omega
        simp only [w6, hst, h5, and_self, ↓reduceIte, tlen, hpl, Option.elim_some]
        omega
      have hpl6 : (g6 g).1 = some pl := by rw [← hg6, ← hlg]; exact hpl
      obtain ⟨hq, hf⟩ := hkeep6 g hg hrg hst h5 pl hpl6
      refine Or.inl ⟨hns, hw, ?_⟩
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · exact ⟨(hq j hj).2, (hq j hj).1⟩
      · rw [hfg _ rfl, hf6]
        exact ⟨(hf j hj a gs hpost).2, (hf j hj a gs hpost).1⟩
    | some o =>
      obtain ⟨hgo, hfo⟩ := h5some g hst o h5
      have hplo : o.1 = some pl := by rw [← hgo, ← hlg]; exact hpl
      obtain ⟨k, hk, hlen, hdk, hch⟩ := g5_plan_facts hC hg hst h5 hplo
      have hw : w6 A C g = 1 := by simp [w6, h5]
      have hob : OrbitStep A C g := ⟨hst.1, hst.2.1, ((h1.2.2 R g hg hst.1 hst.2.1).1).2 hst.2.2.1,
        hst.2.2.2.1, hns, Or.inr (by rw [h5]; simp)⟩
      refine Or.inr (Or.inr (Or.inl ⟨hns, hw, hob, k, hk, hlen, hdk, ?_⟩))
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · obtain ⟨hqL, hq3, hqC⟩ := (hch j hj).1
        exact ⟨hqL, hq3, by simp [pOf, hqC.field]⟩
      · obtain ⟨hφL, hφ3, hφC⟩ := (hch j hj).2 a gs hpost
        rw [hfg _ rfl, hfo]
        exact ⟨hφL.1, hφ3, by simp [pOf, hφC.field]⟩
  · have hw : w6 A C g = 1 := by simp [w6, hst]
    rcases cases_nonstage h1 h4 hg hi hst hpl with
      ⟨hlen, k, ⟨hqL, hqC⟩, hsh⟩ | ⟨hs, rfl, hfib⟩ |
        ⟨hns, hnz, hg1, hg2, hg4, k, s, hs2, hsk, hlen, hsh⟩
    · refine Or.inr (Or.inl ⟨hlen, hw, ?_⟩)
      have hj0 : j = 0 := by omega
      subst hj0
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · exact ⟨layer_le' hqL, by simp [pOf, hqC.field]⟩
      · obtain ⟨hφL, hφC⟩ := hsh a gs hpost
        exact ⟨layer_le' hφL.1, by simp [pOf, hφC.field]⟩
    · refine Or.inr (Or.inr (Or.inr ⟨hs, rfl, ?_⟩))
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · intro he
        apply not_smallerNow_of_eq' (g := g) _ hs
        intro i hi3
        have := congrArg (fun b : Book => b.1.getD i 0) he
        simp only [plQ, List.getD_cons_zero, resetChild, bookWith, dimsL] at this
        interval_cases i <;> simp [refDim] at this ⊢ <;> omega
      · rw [hfib]
        intro he
        obtain ⟨-, j', hj', -⟩ := hs
        simp only [trivFib] at he
        fin_cases j' <;> simp [refDim, ← he, trivBook] at hj'
    · have hpos : 1 ≤ g.1.d k := by omega
      have hk : k < 3 := ((hsh j hj).1.1).k_lt
      have hlen' : pl.1.length ≤ pOf g ^ g.1.d k :=
        calc pl.1.length ≤ 2 ^ s := hlen
          _ ≤ 2 ^ g.1.d k := Nat.pow_le_pow_right (by norm_num) hsk
          _ ≤ pOf g ^ g.1.d k := Nat.pow_le_pow_left hpg _
      refine Or.inr (Or.inr (Or.inl ⟨hns, hw, ⟨hi, hnz, hg1, hg2, hns, Or.inl hg4⟩, k, hk, hlen',
        hpos, ?_⟩))
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · obtain ⟨hqL, hq3, hqC⟩ := (hsh j hj).1
        exact ⟨hqL, hq3, by simp [pOf, hqC.field]⟩
      · obtain ⟨hφL, hφ3, hφC⟩ := (hsh j hj).2 a gs hpost
        exact ⟨hφL.1, hφ3, by simp [pOf, hφC.field]⟩

/-- **The state of a path in a segment**: the prime is that of the start, and either the path
has passed no subspace orbit (its product is that of the lists of Steps G6, G7, T0–T4), or it has
passed exactly one, at a call `h` reached without one (an `OrbitStep`), with `ℓ ≤ p^{dim A_k(h)}` cosets, and the
current call is a layer of at most two thirds of `A_k(h)` and meets the reset test. -/
def PathState (R : TRoot) (A : Algs) (C : ℕ) (f₀ g : CallSt) (π : ℕ) : Prop :=
  pOf g = pOf f₀ ∧ (SegPathW R A.loc A.fib (w6 A C) f₀ g π ∨
    ∃ h π6 ℓ k, SegPathW R A.loc A.fib (w6 A C) f₀ h π6 ∧ OrbitStep A C h ∧ π = π6 * ℓ ∧
      ℓ ≤ pOf f₀ ^ h.1.d k ∧
      k < 3 ∧ 3 * g.1.d k ≤ 2 * h.1.d k ∧ (∀ i < 3, g.1.d i ≤ h.1.d i) ∧
      (∀ i < 3, h.1.d i ≤ refDim f₀ i) ∧ SmallerNow g)

variable (hloc : ∀ f, TInv R f → Reach R A.loc A.fib f → LocCorrect R (TInv R) A.fib f (A.loc f))

include hC h1 h4 h5some h5none hkeep6 hloc in
theorem pathState_step {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀)
    (hi0 : Initialized f₀) (hp : SegPath R A.loc A.fib f₀ g π) (ih : PathState R A C f₀ g π)
    {pl : TPlan} (hpl : (A.loc g).1 = some pl) {j : ℕ} (hj : j < pl.1.length) {c : CallSt}
    (hc : c = plQ g pl j ∨ ∃ a gs, PostT R (plQ g pl j) (some (a, gs)) ∧
      c = A.fib (g, j, (a, gs)))
    (hcb : c.2 = f₀.2) (hW : ∀ {π'}, SegPathW R A.loc A.fib (w6 A C) f₀ g π' →
      SegPathW R A.loc A.fib (w6 A C) f₀ c (π' * w6 A C g)) :
    PathState R A C f₀ c (π * pl.1.length) := by
  have hrg := segPath_reach' hr hp
  have hg := reach_tinv' hloc hrg
  have hgb := segPath_book' hp
  have hig : Initialized g := by unfold Initialized at *; rw [hgb]; exact hi0
  obtain ⟨hpo, hst⟩ := ih
  rcases child_facts hC h1 h4 h5some h5none hkeep6 hg hrg hig hpl hj hc with
    ⟨hns, hw, hpc, -⟩ | ⟨hlen, hw, hle, hpc⟩ | ⟨hns, hw, hob, k, hk, hlen, hpos, hqL, h3, hpc⟩ |
      ⟨hs, -, hne⟩
  · rcases hst with hW' | ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsm⟩
    · refine ⟨hpc.trans hpo, Or.inl ?_⟩
      have := hW hW'
      rwa [hw] at this
    · exact absurd hsm hns
  · refine ⟨hpc.trans hpo, ?_⟩
    rw [hlen, mul_one]
    rcases hst with hW' | ⟨h, π6, ℓ, k, hWh, hob, heq, hℓ, hk, h3, hgh, hhref, hsm⟩
    · left
      have := hW hW'
      rwa [hw, mul_one] at this
    · right
      refine ⟨h, π6, ℓ, k, hWh, hob, heq, hℓ, hk, by have := hle k hk; omega,
        fun i hi => (hle i hi).trans (hgh i hi), hhref, smallerNow_of_le' hsm ?_ hle⟩
      rw [hcb, hgb]
  · rcases hst with hW' | ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsm⟩
    · refine ⟨hpc.trans hpo, Or.inr ⟨g, π, pl.1.length, k, hW', hob, rfl, by rwa [hpo] at hlen, hk,
        h3,
        layer_le' hqL, fun i hi => ?_, smallerNow_of_third' hg hig hqL h3 hpos⟩⟩
      rw [← refDim_eq_of_book hgb i]
      exact (bookOK_of_init hg hig).dim_le i hi
    · exact absurd hsm hns
  · exact absurd (by rw [hcb, hgb]) hne

include hC h1 h4 h5some h5none hkeep6 hloc in
/-- Every path in a segment from a call of the run is in a `PathState`. -/
theorem pathState_of {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀)
    (hi0 : Initialized f₀) (hp : SegPath R A.loc A.fib f₀ g π) : PathState R A C f₀ g π := by
  induction hp with
  | start => exact ⟨rfl, Or.inl SegPathW.start⟩
  | @quot g pl j π hp hpl hj hb ih =>
    exact pathState_step hC h1 h4 h5some h5none hkeep6 hloc hr hi0 hp ih hpl hj (Or.inl rfl) hb
      fun h => SegPathW.quot h hpl hj hb
  | @fibre g pl j π a gs hp hpl hj hpost hb ih =>
    exact pathState_step hC h1 h4 h5some h5none hkeep6 hloc hr hi0 hp ih hpl hj
      (Or.inr ⟨a, gs, hpost, rfl⟩) hb fun h => SegPathW.fibre h hpl hj hpost hb

/-- The dimension loss after a balanced split: if `g` is no larger than `h`, `h` is no larger than
the reference dimensions, and `dim A_k(g) ≤ 2 dim A_k(h) / 3`, the loss of `g` is at least that of
`h` and at least `dim A_k(h) / 3`. -/
theorem lossSum_split {f₀ g h : CallSt} {k : ℕ} (hk : k < 3) (h3 : 3 * g.1.d k ≤ 2 * h.1.d k)
    (hgh : ∀ i < 3, g.1.d i ≤ h.1.d i) (hh : ∀ i < 3, h.1.d i ≤ refDim f₀ i) :
    lossSum f₀ h ≤ lossSum f₀ g ∧ h.1.d k ≤ 3 * lossSum f₀ g := by
  have h0 := hgh 0 (by norm_num)
  have h1 := hgh 1 (by norm_num)
  have h2 := hgh 2 (by norm_num)
  have h0' := hh 0 (by norm_num)
  have h1' := hh 1 (by norm_num)
  have h2' := hh 2 (by norm_num)
  unfold lossSum
  interval_cases k <;> omega

/-- `tlen` is at most the number of cosets, when that is positive. -/
theorem tlen_le {loc : CallSt → TLoc} {g : CallSt} {pl : TPlan} (hpl : (loc g).1 = some pl)
    {M : ℕ} (h1 : 1 ≤ M) (hM : pl.1.length ≤ M) : tlen loc g ≤ M := by
  simp only [tlen, hpl, Option.elim_some]; omega

include hC h1 h4 h5some h5none hkeep6 hloc in
/-- **Part (ii) of `tensor:recursive-call-bounds` from the lists of Steps G6, G7, T0–T4**
(`tensor:g7-image-budget`): for a segment starting at a call of the run, `SegLists6` with the
constant `Cb` gives `W3Deep.SegLists` with the constant `129 Cb + 3`. -/
theorem segLists_of_six
    (hnreset : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
      GroupIso.W6Deep.g5A C f = none → g6 f ≠ resetLoc f)
    {Cb : ℕ} {f₀ : CallSt} (hr : Reach R A.loc A.fib f₀) (hi0 : Initialized f₀)
    (h6 : SegLists6 R A C Cb f₀) : SegLists R A (129 * Cb + 3) f₀ := by
  intro g π hp
  have hrg := segPath_reach' hr hp
  have hg := reach_tinv' hloc hrg
  have hgb := segPath_book' hp
  have hig : Initialized g := by unfold Initialized at *; rw [hgb]; exact hi0
  have hf0 := reach_tinv' hloc hr
  have hp1 : 1 ≤ pOf f₀ := hf0.ok.1.1.one_lt.le
  have hdim : ∀ i < 3, g.1.d i ≤ refDim f₀ i := fun i hi => by
    rw [← refDim_eq_of_book hgb i]; exact (bookOK_of_init hg hig).dim_le i hi
  have hS : ∀ i < 3, refDim f₀ i ≤ refSum f₀ := fun i hi => by
    unfold refSum; interval_cases i <;> omega
  obtain ⟨hpo, hst⟩ := pathState_of hC h1 h4 h5some h5none hkeep6 hloc hr hi0 hp
  set L := lossSum f₀ g
  set μ := minRef f₀
  set S := refSum f₀
  have hLS := lossSum_le f₀ g
  have hμS := minRef_le f₀
  -- the plans of a call meeting the reset test have one coset
  have htlen1 : SmallerNow g → tlen A.loc g = 1 := by
    intro hsm
    cases hpl : (A.loc g).1 with
    | none => simp [tlen, hpl]
    | some pl =>
      by_cases h0 : pl.1.length = 0
      · simp [tlen, hpl, h0]
      rcases child_facts hC h1 h4 h5some h5none hkeep6 hg hrg hig hpl (j := 0) (by omega)
          (Or.inl rfl) with ⟨hns, -⟩ | ⟨hlen, -⟩ | ⟨hns, -⟩ | ⟨-, hlen, -⟩
      · exact absurd hsm hns
      · simp [tlen, hpl, hlen]
      · exact absurd hsm hns
      · simp [tlen, hpl, hlen]
  -- a reset is made only when the reset test passes
  have hsmall : A.loc g = resetLoc g → SmallerNow g := by
    intro hres
    have hpl : (A.loc g).1 = some ([idL g.1.m], [resetChild g]) := by rw [hres]; rfl
    have hq0 : plQ g ([idL g.1.m], [resetChild g]) 0 = resetChild g := rfl
    have hnl : ∀ k, ¬ QLayer g (resetChild g) k := fun k hq => by
      have := hq.lt; simp [resetChild] at this
    by_cases hst5 : G5Stage A g
    · obtain ⟨hlg, -⟩ := loc_of_stage h1 h4 hg hst5
      cases h5 : GroupIso.W6Deep.g5A C g with
      | none =>
        exact absurd (by rw [← (h5none g hst5 h5).1, ← hlg, hres]) (hnreset g hg hrg hst5 h5)
      | some o =>
        have hplo : o.1 = some ([idL g.1.m], [resetChild g]) := by
          rw [← (h5some g hst5 o h5).1, ← hlg]; exact hpl
        obtain ⟨k, -, -, -, hch⟩ := g5_plan_facts hC hg hst5 h5 hplo
        exact absurd (hq0 ▸ ((hch 0 (by simp)).1).1) (hnl k)
    · rcases cases_nonstage h1 h4 hg hig hst5 hpl with
        ⟨-, k, ⟨hqL, -⟩, -⟩ | ⟨hs, -⟩ | ⟨-, -, -, -, -, k, s, -, -, -, hsh⟩
      · exact absurd (hq0 ▸ hqL) (hnl k)
      · exact hs
      · exact absurd (hq0 ▸ ((hsh 0 (by simp)).1).1) (hnl k)
  rcases hst with hW | ⟨h, π6, ℓ, k, hWh, hob, rfl, hℓ, hk, h3, hgh, hhref, hsm⟩
  · -- no subspace orbit passed
    obtain ⟨hπ', hπ⟩ := h6 g π hW
    refine ⟨?_, fun hres => ?_⟩
    · cases hpl : (A.loc g).1 with
    | none =>
      rw [tlen, hpl, Option.elim_none, mul_one]
      exact hπ'.trans (Nat.pow_le_pow_right hp1 (by nlinarith))
    | some pl =>
      by_cases h0 : pl.1.length = 0
      · rw [show tlen A.loc g = 1 by simp [tlen, hpl, h0], mul_one]
        exact hπ'.trans (Nat.pow_le_pow_right hp1 (by nlinarith))
      rcases child_facts hC h1 h4 h5some h5none hkeep6 hg hrg hig hpl (j := 0) (by omega)
          (Or.inl rfl) with ⟨-, hw, -, hcb⟩ | ⟨hlen, -⟩ | ⟨-, -, -, k, hk, hlen, -⟩ | ⟨-, hlen, -⟩
      · -- a plan of Steps G6, G7, T0–T4: extend the path to the first coset
        have hW' := SegPathW.quot hW hpl (j := 0) (by omega) (hcb.trans hgb)
        have h6' := (h6 _ _ hW').1
        rw [hw] at h6'
        have ht : tlen A.loc g = pl.1.length := by simp [tlen, hpl]; omega
        rw [ht]
        exact h6'.trans (Nat.pow_le_pow_right hp1 (by nlinarith))
      · rw [show tlen A.loc g = 1 by simp [tlen, hpl, hlen], mul_one]
        exact hπ'.trans (Nat.pow_le_pow_right hp1 (by nlinarith))
      · -- a subspace orbit of Step G4 or G5
        have hgk : g.1.d k ≤ S := (hdim k hk).trans (hS k hk)
        have ht : tlen A.loc g ≤ pOf f₀ ^ S := by
          refine tlen_le hpl (Nat.one_le_pow _ _ hp1) (hlen.trans ?_)
          rw [hpo]; exact Nat.pow_le_pow_right hp1 hgk
        calc π * tlen A.loc g ≤ pOf f₀ ^ (Cb * S) * pOf f₀ ^ S := Nat.mul_le_mul hπ' ht
          _ = pOf f₀ ^ (Cb * S + S) := by rw [pow_add]
          _ ≤ _ := Nat.pow_le_pow_right hp1 (by nlinarith)
      · rw [show tlen A.loc g = 1 by simp [tlen, hpl, hlen], mul_one]
        exact hπ'.trans (Nat.pow_le_pow_right hp1 (by nlinarith))
    · have hμL := minRef_le_of_smaller hgb (hsmall hres)
      have e : (refDim f₀ 0 - g.1.d 0) + (refDim f₀ 1 - g.1.d 1) + (refDim f₀ 2 - g.1.d 2) = L :=
        rfl
      rw [e]
      have := Nat.mul_le_mul_left Cb hμL
      exact (hπ (Or.inl hres)).trans (Nat.pow_le_pow_right hp1 (by nlinarith))
  · -- one subspace orbit passed, at `h`
    have hπ6 := (h6 h π6 hWh).2 (Or.inr hob)
    have hhk : h.1.d k ≤ S := (hhref k hk).trans (hS k hk)
    have hLh := lossSum_le f₀ h
    refine ⟨?_, fun hres => ?_⟩
    · rw [htlen1 hsm, mul_one]
      calc π6 * ℓ ≤ pOf f₀ ^ (Cb * (lossSum f₀ h + μ)) * pOf f₀ ^ h.1.d k := Nat.mul_le_mul hπ6 hℓ
        _ = pOf f₀ ^ (Cb * (lossSum f₀ h + μ) + h.1.d k) := by rw [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right hp1 (by nlinarith)
    · have hμL := minRef_le_of_smaller hgb hsm
      obtain ⟨hL1, hL2⟩ := lossSum_split hk h3 hgh hhref
      have e : (refDim f₀ 0 - g.1.d 0) + (refDim f₀ 1 - g.1.d 1) + (refDim f₀ 2 - g.1.d 2) = L :=
        rfl
      rw [e]
      have := Nat.mul_le_mul_left Cb hμL
      have := Nat.mul_le_mul_left Cb hL1
      calc π6 * ℓ ≤ pOf f₀ ^ (Cb * (lossSum f₀ h + μ)) * pOf f₀ ^ h.1.d k := Nat.mul_le_mul hπ6 hℓ
        _ = pOf f₀ ^ (Cb * (lossSum f₀ h + μ) + h.1.d k) := by rw [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right hp1 (by nlinarith)

end Glue

end GroupIso.W7Deep