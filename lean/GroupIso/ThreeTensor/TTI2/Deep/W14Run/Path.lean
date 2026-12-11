import GroupIso.ThreeTensor.TTI2.Deep.Lists6
import GroupIso.ThreeTensor.TTI2.Deep.G7.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W14Run.Nu

/-!
# The path argument of `tensor:g7-image-budget` for the lists of Steps G6, G7 and T0–T4

`tensor:g7-image-budget` (`tensor:paying-repeated-choices-marked-images`), the part of its proof after the subspace orbits
(`tensor:g7-image-budget`): the charges of the contraction choices along a path in a segment are paid by the
measure `ν` of the distinct selected natural types (`tensor:tensor-details`; `W14Run.nu`):

* a high-rank choice (an ordinary contraction with one mark, or a projected off-diagonal
  contraction with two marks) has rank `ρ ≥ c/64` and at most `p^{2c}` candidates, `c` the least
  current argument dimension, so its exponent is at most `2c` and at most `256 (ν - ν')` by
  `tensor:g7-offdiagonal-progress` (`tensor:g7-image-budget`);
* a tuple choice is a final charge of at most `6 c₀` before the next reset or completion
  (`tensor:g7-image-budget`);
* the types of the six tagged occurrences can only merge, at most five times (`tensor:g7-image-budget`);
  between mergers the decrease of `ν` is at most twice the decrease of `Σ_i dim A_i` (`tensor:g7-image-budget`),
  and the merging steps and the last step are charged `6 c₀` instead (`tensor:g7-image-budget`).

This file proves the resulting bound (`segLists6_of_nu`): for the dispatcher `A` with Step G5
`W6Deep.g5A C` and remaining steps `g6`, `fib6` (as in `TTI2/Deep/Lists6.lean`), if

* (`CountRun`) on the calls of a run reaching Steps G6, G7, T0–T4 (`G5Stage`, Step G5 does not
  apply), a plan with at least two cosets has at most `p^{6c}` of them, `c = W12G7.minDim` the least
  current argument dimension (`tensor:affine-reduction`: "each uses at most six marks in arguments of
  minimum current dimension");
* (`DimRun`) on these calls the children of the plans have argument dimensions at most those of the
  call (`tensor:G7`: "resulting comparisons whose argument dimensions do not increase"; the
  restricted comparisons `(tensor:restricted-call)` keep the argument spaces);
* (`NuRun`) for two such calls `h` and `g` with plans of at least two cosets, `g` below a child of
  `h` in the same segment (`Below`): every two occurrences of the same type at `h` have the same
  type at `g` (types only merge, `tensor:g7-image-budget`), and the choice at `h` is a high-rank choice:
  at most `p^{2 c(h)}` candidates, with exponent `2 c(h) ≤ 256 (ν(h) - ν(g))` (`tensor:g7-image-budget`, `tensor:g7-offdiagonal-progress`; a tuple choice is final, `tensor:g7-image-budget`, so
  no such `g` lies below it),

then `W7Deep.SegLists6` holds with the constant `1024` for every segment starting at an
initialized call of the run; in fact the strong bound `p^{512 (Σ_i (a_i - dim A_i(g)) + c₀)}` holds
at every call `g` of the segment.

The proof is the potential argument of `tensor:g7-image-budget`: along a path, at the last call `h`
with a plan of at least two cosets passed, the product of the lists before `h` is at most
`p^{X(h)}` with `X(h) = 512 (Σ_i a_i - Σ_i dim A_i(h)) + 6 c₀ (6 - #types(h))`; passing from `h` to
the next such call `g`, the charge of `h` is at most `6 c₀ ≤ X(g) - X(h)` when classes merge
(`#types(g) < #types(h)`), and at most `2 c(h) ≤ 256 (ν(h) - ν(g)) ≤
512 (Σ_i dim A_i(h) - Σ_i dim A_i(g)) ≤ X(g) - X(h)` otherwise (`W14Run.nu_le_of_reps_eq`). The last
charge is at most `6 c₀`.

Restated in wave 15: the field `NuRun.high` asked for a rank `ρ` with `c(h) ≤ 64 ρ` and
`ν(g) + ρ ≤ ν(h)`; it now asks only for `2 c(h) ≤ 256 (ν(h) - ν(g))` ("its exponent is at most `2c`
and at most `256(ν - ν')`", `tensor:g7-image-budget`), the form in which the charge `W14G7P.NuCharge` of
the high-rank marked family of Step G7 is stated (implied by the former). The constants of the
potential and of the bound double (`256` to `512`, and `512` to `1024`).
-/

namespace GroupIso.W14Run

open GroupIso.Deg2.Alg (CallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (SegPath tlen G5Stage G5Keep refSum resetChild)
open GroupIso.W7Deep (w6 SegPathW SegLists6 lossSum minRef OrbitStep)
open GroupIso.W12G7 (minDim)

variable {R : TRoot}

/-! ### Definitions -/

/-- `c` is a child of the coset `j` of the plan `pl` of `h`: its quotient call, or a fibre call
after a complete answer of it. -/
def IsKid (R : TRoot) (A : Algs) (h : CallSt) (pl : TPlan) (j : ℕ) (c : CallSt) : Prop :=
  c = plQ h pl j ∨ ∃ a gs, PostT R (plQ h pl j) (some (a, gs)) ∧ c = A.fib (h, j, (a, gs))

/-- **A call of the run with a list of Steps G6, G7, T0–T4**: it satisfies the invariant, is
reached, reaches Steps G6, G7, T0–T4 (`G5Stage`, Step G5 does not apply), and its plan has at least
two cosets. -/
def Multi (R : TRoot) (A : Algs) (C : ℕ) (h : CallSt) : Prop :=
  TInv R h ∧ Reach R A.loc A.fib h ∧ G5Stage A h ∧ GroupIso.W6Deep.g5A C h = none ∧
    ∃ pl, (A.loc h).1 = some pl ∧ 2 ≤ pl.1.length

/-- **`g` lies below `h` in its segment**: `g` is reached from a child of `h` with the bookkeeping
of `h` by a path in the segment of that child. -/
def Below (R : TRoot) (A : Algs) (h g : CallSt) : Prop :=
  ∃ pl j c π, (A.loc h).1 = some pl ∧ j < pl.1.length ∧ IsKid R A h pl j c ∧ c.2 = h.2 ∧
    SegPath R A.loc A.fib c g π

/-- **The charges of the lists of Steps G6, G7 and T0–T4 along a segment** (`tensor:g7-image-budget`),
for the dispatcher `A` and the threshold constant `C`: for calls `h`, `g` of the run with lists
(`Multi`), `g` below `h` in the segment,

* `merge`: occurrences of the same type at `h` have the same type at `g` (the partition of the six
  tagged occurrences into distinct types can only merge, `tensor:g7-image-budget`);
* `high`: the choice at `h` is a high-rank choice: at most `p^{2 c(h)}` cosets at `h`, and
  `2 c(h) + 256 ν(g) ≤ 256 ν(h)` ("its exponent is at most `2c` and at most `256(ν - ν')`", `tensor:g7-image-budget`, with `tensor:g7-offdiagonal-progress`, `tensor:what-matching-contraction-operators-forces`: `ν' ≤ ν - ρ` with `ρ ≥ c/64`; a
  tuple choice is a final charge, `tensor:g7-image-budget`, so there is no such `g` below it). -/
structure NuRun (R : TRoot) (A : Algs) (C : ℕ) : Prop where
  merge : ∀ h g, Multi R A C h → Multi R A C g → Below R A h g →
    ∀ a b, SameType C h a b → SameType C g a b
  high : ∀ h g, Multi R A C h → Multi R A C g → Below R A h g →
    (∀ pl, (A.loc h).1 = some pl → pl.1.length ≤ pOf h ^ (2 * minDim h)) ∧
      2 * minDim h + 256 * nu C g ≤ 256 * nu C h

/-- **The lists of Steps G6, G7, T0–T4 have at most `p^{6c}` cosets** on the calls of the run
(`tensor:affine-reduction`). -/
def CountRun (R : TRoot) (A : Algs) (C : ℕ) : Prop :=
  ∀ g, TInv R g → Reach R A.loc A.fib g → G5Stage A g → GroupIso.W6Deep.g5A C g = none →
    ∀ pl, (A.loc g).1 = some pl → 2 ≤ pl.1.length → pl.1.length ≤ pOf g ^ (6 * minDim g)

/-- **The children of Steps G6, G7, T0–T4 have argument dimensions at most those of the call**
on the calls of the run (`tensor:G7`, `tensor:the-tensor-reductions`). -/
def DimRun (R : TRoot) (A : Algs) (C : ℕ) : Prop :=
  ∀ g, TInv R g → Reach R A.loc A.fib g → G5Stage A g → GroupIso.W6Deep.g5A C g = none →
    ∀ pl, (A.loc g).1 = some pl → ∀ j < pl.1.length, ∀ c, IsKid R A g pl j c →
      ∀ i < 3, c.1.d i ≤ g.1.d i

/-- The potential `X(h) = 512 (Σ_i a_i - Σ_i dim A_i(h)) + 6 c₀ (6 - #types(h))` of a call `h` in
the segment of `f₀`. -/
noncomputable def potX (C : ℕ) (f₀ h : CallSt) : ℕ :=
  512 * (refSum f₀ - dimSum h) + 6 * minRef f₀ * (6 - (reps C h).card)

/-- **The state of a path in a segment** from `f₀` to `g` with product `π`: no list passed yet
(`π = 1`), or `h` is the last call with a list passed, `g` lies below it with no larger
dimensions, and `π ≤ p^{X(h)} · ℓ(h)`, with `ℓ(h) ≤ p^{6 c₀}` the number of cosets at `h`. -/
def PInv (R : TRoot) (A : Algs) (C : ℕ) (f₀ g : CallSt) (π : ℕ) : Prop :=
  π = 1 ∨ ∃ h, Multi R A C h ∧ h.2 = f₀.2 ∧ pOf h = pOf f₀ ∧ Below R A h g ∧
    (∀ i < 3, g.1.d i ≤ h.1.d i) ∧ tlen A.loc h ≤ pOf f₀ ^ (6 * minRef f₀) ∧
    π ≤ pOf f₀ ^ potX C f₀ h * tlen A.loc h

/-! ### Elementary facts -/

theorem segPathW_reach {A : Algs} {wt : CallSt → ℕ} {f₀ g : CallSt} {π : ℕ}
    (hr : Reach R A.loc A.fib f₀) (h : SegPathW R A.loc A.fib wt f₀ g π) :
    Reach R A.loc A.fib g := by
  induction h with
  | start => exact hr
  | quot _ hpl hj _ ih => exact Reach.quot ih hpl hj
  | fibre _ hpl hj hpost _ ih => exact Reach.fibre ih hpl hj hpost

theorem tlen_of_two {loc : CallSt → TLoc} {g : CallSt} {pl : TPlan} (hpl : (loc g).1 = some pl)
    (h2 : 2 ≤ pl.1.length) : tlen loc g = pl.1.length := by
  simp only [tlen, hpl, Option.elim_some]; omega

/-- The dimensions of an initialized call of a segment are at most the reference dimensions. -/
theorem dim_le_ref {f₀ g : CallSt} (hg : TInv R g) (hb : g.2 = f₀.2) (hi : Initialized f₀) :
    ∀ i < 3, g.1.d i ≤ refDim f₀ i := by
  have hig : Initialized g := by unfold Initialized at *; rw [hb]; exact hi
  intro i hi3
  rw [← GroupIso.W7Deep.refDim_eq_of_book hb i]
  exact (bookOK_of_init hg hig).dim_le i hi3

theorem dimSum_le_refSum {f₀ g : CallSt} (h : ∀ i < 3, g.1.d i ≤ refDim f₀ i) :
    dimSum g ≤ refSum f₀ := by
  have := h 0 (by norm_num); have := h 1 (by norm_num); have := h 2 (by norm_num)
  unfold dimSum refSum; omega

theorem minDim_le_minRef {f₀ g : CallSt} (h : ∀ i < 3, g.1.d i ≤ refDim f₀ i) :
    minDim g ≤ minRef f₀ := by
  have := h 0 (by norm_num); have := h 1 (by norm_num); have := h 2 (by norm_num)
  unfold minDim minRef; omega

theorem dimSum_mono {g h : CallSt} (hd : ∀ i < 3, g.1.d i ≤ h.1.d i) : dimSum g ≤ dimSum h := by
  have := hd 0 (by norm_num); have := hd 1 (by norm_num); have := hd 2 (by norm_num)
  unfold dimSum; omega

theorem lossSum_eq {f₀ g : CallSt} (h : ∀ i < 3, g.1.d i ≤ refDim f₀ i) :
    lossSum f₀ g = refSum f₀ - dimSum g := by
  have := h 0 (by norm_num); have := h 1 (by norm_num); have := h 2 (by norm_num)
  unfold lossSum refSum dimSum; omega

/-! ### The charge of one list -/

/-- **Passing from the last list `h` to the next list `g`** (`tensor:g7-image-budget`): with the types
only merging, the charge `ℓ(h)` of `h` fits into the increase of the potential:
`p^{X(h)} ℓ(h) ≤ p^{X(g)}`. -/
theorem charge_le {A : Algs} {C : ℕ} (hnu : NuRun R A C) {f₀ h g : CallSt}
    (hp : 1 ≤ pOf f₀) (hh : Multi R A C h) (hg : Multi R A C g) (hb : Below R A h g)
    (hdim : ∀ i < 3, g.1.d i ≤ h.1.d i) (hhref : ∀ i < 3, h.1.d i ≤ refDim f₀ i)
    (hpe : pOf h = pOf f₀) (hℓ : tlen A.loc h ≤ pOf f₀ ^ (6 * minRef f₀)) :
    pOf f₀ ^ potX C f₀ h * tlen A.loc h ≤ pOf f₀ ^ potX C f₀ g := by
  have hsub := reps_mono (hnu.merge h g hh hg hb)
  have hSh := dimSum_le_refSum hhref
  have hSg := dimSum_mono hdim
  have hcg := Finset.card_le_card hsub
  have hch := card_reps_le C h
  rcases Nat.lt_or_ge (reps C g).card (reps C h).card with hlt | hge
  · -- classes merge: the charge is at most `6 c₀`
    have hk : 6 - (reps C h).card + 1 ≤ 6 - (reps C g).card := by omega
    have hm : 6 * minRef f₀ * (6 - (reps C h).card) + 6 * minRef f₀ ≤
        6 * minRef f₀ * (6 - (reps C g).card) := by
      have := Nat.mul_le_mul_left (6 * minRef f₀) hk
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    calc pOf f₀ ^ potX C f₀ h * tlen A.loc h ≤ pOf f₀ ^ potX C f₀ h * pOf f₀ ^ (6 * minRef f₀) :=
          Nat.mul_le_mul_left _ hℓ
      _ = pOf f₀ ^ (potX C f₀ h + 6 * minRef f₀) := by rw [pow_add]
      _ ≤ pOf f₀ ^ potX C f₀ g := by
          refine Nat.pow_le_pow_right hp ?_
          unfold potX
          have : 512 * (refSum f₀ - dimSum h) ≤ 512 * (refSum f₀ - dimSum g) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
  · -- no merge: a high-rank choice paid by the decrease of `ν`
    have heq : reps C g = reps C h := Finset.eq_of_subset_of_card_le hsub hge
    have hnuh := nu_le_of_reps_eq heq hdim
    obtain ⟨hlen, hν⟩ := hnu.high h g hh hg hb
    obtain ⟨-, -, -, -, pl, hpl, h2⟩ := hh
    have ht : tlen A.loc h = pl.1.length := tlen_of_two hpl h2
    have hcard : (reps C g).card = (reps C h).card := by rw [heq]
    have hexp : 2 * minDim h ≤ 512 * (dimSum h - dimSum g) := by omega
    calc pOf f₀ ^ potX C f₀ h * tlen A.loc h ≤ pOf f₀ ^ potX C f₀ h * pOf f₀ ^ (2 * minDim h) := by
          rw [ht, ← hpe]; exact Nat.mul_le_mul_left _ (hlen pl hpl)
      _ = pOf f₀ ^ (potX C f₀ h + 2 * minDim h) := by rw [pow_add]
      _ ≤ pOf f₀ ^ potX C f₀ g := by
          refine Nat.pow_le_pow_right hp ?_
          unfold potX
          rw [hcard]
          omega

/-! ### The path argument -/

section Glue

variable {A : Algs} {C : ℕ} {g6 : CallSt → TLoc} {fib6 : FibIn → CallSt}
  (hC : 17 ≤ C) (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
  (h5some : ∀ f, G5Stage A f → ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)))
  (h5none : ∀ f, G5Stage A f → GroupIso.W6Deep.g5A C f = none → A.g5 f = g6 f ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib6 (f, j, (a, gs)))
  (hkeep6 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → G5Keep R g6 fib6 f)
  (hloc : ∀ f, TInv R f → Reach R A.loc A.fib f → LocCorrect R (TInv R) A.fib f (A.loc f))
  (hcount : CountRun R A C) (hdimr : DimRun R A C) (hnu : NuRun R A C)

/-- Extending a path state by a child with weight `1` and no larger dimensions. -/
theorem pInv_extend {f₀ g c : CallSt} {π : ℕ} (ih : PInv R A C f₀ g π) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) {j : ℕ} (hj : j < pl.1.length) (hc : IsKid R A g pl j c)
    (hcb : c.2 = f₀.2) (hdc : ∀ i < 3, c.1.d i ≤ g.1.d i) : PInv R A C f₀ c π := by
  rcases ih with rfl | ⟨h, hh, hhb, hhp, ⟨pl', j', c', π', hpl', hj', hc', hcb', hp'⟩, hgh, hℓ, hπ⟩
  · exact Or.inl rfl
  refine Or.inr ⟨h, hh, hhb, hhp, ⟨pl', j', c', π' * pl.1.length, hpl', hj', hc', hcb', ?_⟩,
    fun i hi => (hdc i hi).trans (hgh i hi), hℓ, hπ⟩
  have hb : c.2 = c'.2 := by rw [hcb, hcb', hhb]
  rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
  · exact SegPath.quot hp' hpl hj hb
  · exact SegPath.fibre hp' hpl hj hpost hb

include hC h1 h4 h5some h5none hkeep6 hloc in
/-- The calls of a path in a segment have the prime of its start. -/
theorem pOf_path {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀) (hi0 : Initialized f₀)
    (hp : SegPathW R A.loc A.fib (w6 A C) f₀ g π) : pOf g = pOf f₀ := by
  induction hp with
  | start => rfl
  | @quot g pl j π hp' hpl hj hb ih =>
    have hrg := segPathW_reach hr hp'
    have hg := GroupIso.W7Deep.reach_tinv' hloc hrg
    have hgb := GroupIso.W7Deep.segPathW_book hp'
    have hig : Initialized g := by unfold Initialized at *; rw [hgb]; exact hi0
    rcases GroupIso.W7Deep.child_facts hC h1 h4 h5some h5none hkeep6 hg hrg hig hpl hj
        (c := plQ g pl j) (Or.inl rfl) with
      ⟨-, -, hpc, -⟩ | ⟨-, -, -, hpc⟩ | ⟨-, -, -, -, -, -, -, -, -, hpc⟩ | ⟨-, -, hne⟩
    · exact hpc.trans ih
    · exact hpc.trans ih
    · exact hpc.trans ih
    · exact absurd (by rw [hb, hgb]) hne
  | @fibre g pl j π a gs hp' hpl hj hpost hb ih =>
    have hrg := segPathW_reach hr hp'
    have hg := GroupIso.W7Deep.reach_tinv' hloc hrg
    have hgb := GroupIso.W7Deep.segPathW_book hp'
    have hig : Initialized g := by unfold Initialized at *; rw [hgb]; exact hi0
    rcases GroupIso.W7Deep.child_facts hC h1 h4 h5some h5none hkeep6 hg hrg hig hpl hj
        (c := A.fib (g, j, (a, gs))) (Or.inr ⟨a, gs, hpost, rfl⟩) with
      ⟨-, -, hpc, -⟩ | ⟨-, -, -, hpc⟩ | ⟨-, -, -, -, -, -, -, -, -, hpc⟩ | ⟨-, -, hne⟩
    · exact hpc.trans ih
    · exact hpc.trans ih
    · exact hpc.trans ih
    · exact absurd (by rw [hb, hgb]) hne

include hC h1 h4 h5some hdimr in
/-- **The children in the segment have no larger argument dimensions**: Steps G1, G4 and G5 split
along layers, a reset leaves the segment, and Steps G6, G7, T0–T4 by `DimRun`. -/
theorem kid_dim_le {g c : CallSt} (hg : TInv R g) (hrg : Reach R A.loc A.fib g)
    (hi : Initialized g) {pl : TPlan} (hpl : (A.loc g).1 = some pl) {j : ℕ} (hj : j < pl.1.length)
    (hc : IsKid R A g pl j c) (hcb : c.2 = g.2) : ∀ i < 3, c.1.d i ≤ g.1.d i := by
  by_cases hst : G5Stage A g
  · obtain ⟨hlg, hfg⟩ := GroupIso.W7Deep.loc_of_stage h1 h4 hg hst
    cases h5 : GroupIso.W6Deep.g5A C g with
    | none => exact hdimr g hg hrg hst h5 pl hpl j hj c hc
    | some o =>
      have hplo : o.1 = some pl := by rw [← (h5some g hst o h5).1, ← hlg]; exact hpl
      obtain ⟨k, -, -, -, hch⟩ := GroupIso.W7Deep.g5_plan_facts hC hg hst h5 hplo
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · exact GroupIso.W7Deep.layer_le' (hch j hj).1.1
      · rw [hfg _ rfl, (h5some g hst o h5).2]
        exact GroupIso.W7Deep.layer_le' ((hch j hj).2 a gs hpost).1.1
  · rcases GroupIso.W7Deep.cases_nonstage h1 h4 hg hi hst hpl with
      ⟨hlen, k, ⟨hqL, -⟩, hsh⟩ | ⟨hs, rfl, hfib⟩ | ⟨-, -, -, -, -, k, s, -, -, -, hsh⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · exact GroupIso.W7Deep.layer_le' hqL
      · exact GroupIso.W7Deep.layer_le' (hsh a gs hpost).1.1
    · exfalso
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · apply GroupIso.W7Deep.not_smallerNow_of_eq' (g := g) _ hs
        intro i hi3
        have := congrArg (fun b : Book => b.1.getD i 0) hcb
        simp only [plQ, List.getD_cons_zero, resetChild, bookWith, dimsL] at this
        interval_cases i <;> simp [refDim] at this ⊢ <;> omega
      · rw [hfib] at hcb
        obtain ⟨-, j', hj', -⟩ := hs
        simp only [trivFib] at hcb
        fin_cases j' <;> simp [refDim, ← hcb, trivBook] at hj'
    · rcases hc with rfl | ⟨a, gs, hpost, rfl⟩
      · exact GroupIso.W7Deep.layer_le' (hsh j hj).1.1
      · exact GroupIso.W7Deep.layer_le' ((hsh j hj).2 a gs hpost).1.1

include hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu in
/-- **One step of a path in a segment** preserves the path state. -/
theorem pInv_step {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀) (hi0 : Initialized f₀)
    (hp : SegPathW R A.loc A.fib (w6 A C) f₀ g π) (ih : PInv R A C f₀ g π) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) {j : ℕ} (hj : j < pl.1.length) {c : CallSt}
    (hc : IsKid R A g pl j c) (hcb : c.2 = f₀.2) : PInv R A C f₀ c (π * w6 A C g) := by
  have hrg := segPathW_reach hr hp
  have hg := GroupIso.W7Deep.reach_tinv' hloc hrg
  have hgb := GroupIso.W7Deep.segPathW_book hp
  have hig : Initialized g := by unfold Initialized at *; rw [hgb]; exact hi0
  have hf0 := GroupIso.W7Deep.reach_tinv' hloc hr
  have hp1 : 1 ≤ pOf f₀ := hf0.ok.1.1.one_lt.le
  have hdc := kid_dim_le hC h1 h4 h5some hdimr hg hrg hig hpl hj hc (by rw [hcb, hgb])
  by_cases hM : 2 ≤ pl.1.length ∧ G5Stage A g ∧ GroupIso.W6Deep.g5A C g = none
  · -- a list of Steps G6, G7, T0–T4: `g` becomes the last list
    obtain ⟨h2, hst5, h5⟩ := hM
    have hgM : Multi R A C g := ⟨hg, hrg, hst5, h5, pl, hpl, h2⟩
    have hgref := dim_le_ref hg hgb hi0
    have hpg : pOf g = pOf f₀ := pOf_path hC h1 h4 h5some h5none hkeep6 hloc hr hi0 hp
    have htl : tlen A.loc g = pl.1.length := tlen_of_two hpl h2
    have hw : w6 A C g = tlen A.loc g := by simp only [w6, hst5, h5, and_self, ↓reduceIte]
    have hℓ : tlen A.loc g ≤ pOf f₀ ^ (6 * minRef f₀) := by
      rw [htl]
      refine (hcount g hg hrg hst5 h5 pl hpl h2).trans ?_
      rw [hpg]
      exact Nat.pow_le_pow_right hp1 (Nat.mul_le_mul_left 6 (minDim_le_minRef hgref))
    have hπ : π ≤ pOf f₀ ^ potX C f₀ g := by
      rcases ih with rfl | ⟨h, hh, hhb, hpe, hbel, hgh, hℓh, hπ⟩
      · exact Nat.one_le_pow _ _ hp1
      · exact hπ.trans (charge_le hnu hp1 hh hgM hbel hgh (dim_le_ref hh.1 hhb hi0) hpe hℓh)
    refine Or.inr ⟨g, hgM, hgb, hpg, ⟨pl, j, c, 1, hpl, hj, hc, by rw [hcb, hgb],
      SegPath.start⟩, hdc, hℓ, ?_⟩
    rw [hw]
    exact Nat.mul_le_mul_right _ hπ
  · -- weight one
    have hw : w6 A C g = 1 := by
      by_cases hs : G5Stage A g ∧ GroupIso.W6Deep.g5A C g = none
      · have hl : pl.1.length < 2 := by
          by_contra hl; exact hM ⟨by omega, hs⟩
        simp only [w6, hs, and_self, ↓reduceIte, tlen, hpl, Option.elim_some]
        omega
      · classical
        unfold w6
        rw [ite_eq_right_iff]
        exact fun h => absurd h hs
    rw [hw, mul_one]
    exact pInv_extend ih hpl hj hc hcb hdc

include hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu in
/-- Every path in a segment from an initialized call of the run is in a path state. -/
theorem pInv_of {f₀ g : CallSt} {π : ℕ} (hr : Reach R A.loc A.fib f₀) (hi0 : Initialized f₀)
    (hp : SegPathW R A.loc A.fib (w6 A C) f₀ g π) : PInv R A C f₀ g π := by
  induction hp with
  | start => exact Or.inl rfl
  | @quot g pl j π hp' hpl hj hb ih =>
    exact pInv_step hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu hr hi0 hp' ih hpl hj
      (Or.inl rfl) hb
  | @fibre g pl j π a gs hp' hpl hj hpost hb ih =>
    exact pInv_step hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu hr hi0 hp' ih hpl hj
      (Or.inr ⟨a, gs, hpost, rfl⟩) hb

end Glue

/-- **The bound of a path state** (`tensor:g7-image-budget`): the product of the lists passed is at
most `p^{512 (Σ_i (a_i - dim A_i(g)) + c₀)}`: the telescoped losses `512 (Σ_i a_i - Σ_i dim A_i(h))`,
at most six exceptional charges `6 c₀` in the potential, and the last charge `6 c₀`. -/
theorem pInv_bound {A : Algs} {C : ℕ} {f₀ g : CallSt} {π : ℕ} (hp1 : 1 ≤ pOf f₀)
    (hgref : ∀ i < 3, g.1.d i ≤ refDim f₀ i) (ih : PInv R A C f₀ g π) :
    π ≤ pOf f₀ ^ (512 * (lossSum f₀ g + minRef f₀)) := by
  rcases ih with rfl | ⟨h, -, -, -, -, hgh, hℓ, hπ⟩
  · exact Nat.one_le_pow _ _ hp1
  have hL := lossSum_eq hgref
  have hS := dimSum_mono hgh
  have hc : 6 * minRef f₀ * (6 - (reps C h).card) ≤ 6 * minRef f₀ * 6 :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hX : potX C f₀ h + 6 * minRef f₀ ≤ 512 * (lossSum f₀ g + minRef f₀) := by
    unfold potX
    have : 512 * (refSum f₀ - dimSum h) ≤ 512 * lossSum f₀ g :=
      Nat.mul_le_mul_left _ (by rw [hL]; omega)
    omega
  calc π ≤ pOf f₀ ^ potX C f₀ h * pOf f₀ ^ (6 * minRef f₀) :=
        hπ.trans (Nat.mul_le_mul_left _ hℓ)
    _ = pOf f₀ ^ (potX C f₀ h + 6 * minRef f₀) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hp1 hX

section Main

variable {A : Algs} {C : ℕ} {g6 : CallSt → TLoc} {fib6 : FibIn → CallSt}
  (hC : 17 ≤ C) (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4)
  (h5some : ∀ f, G5Stage A f → ∀ o, GroupIso.W6Deep.g5A C f = some o → A.g5 f = o ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = GroupIso.W6Deep.fib5A C (f, j, (a, gs)))
  (h5none : ∀ f, G5Stage A f → GroupIso.W6Deep.g5A C f = none → A.g5 f = g6 f ∧
    ∀ j a gs, A.fib5 (f, j, (a, gs)) = fib6 (f, j, (a, gs)))
  (hkeep6 : ∀ f, TInv R f → Reach R A.loc A.fib f → G5Stage A f →
    GroupIso.W6Deep.g5A C f = none → G5Keep R g6 fib6 f)
  (hloc : ∀ f, TInv R f → Reach R A.loc A.fib f → LocCorrect R (TInv R) A.fib f (A.loc f))
  (hcount : CountRun R A C) (hdimr : DimRun R A C) (hnu : NuRun R A C)

include hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu in
/-- **Part (ii) of `tensor:recursive-call-bounds` for the lists of Steps G6, G7 and T0–T4 from
their charges** (`tensor:g7-image-budget`, `tensor:paying-repeated-choices-marked-images`): for the dispatcher with Step G5
`W6Deep.g5A C`, if the lists of Steps G6, G7, T0–T4 have at most `p^{6c}` cosets (`CountRun`),
their children have no larger argument dimensions (`DimRun`), and the charges along a segment
satisfy `NuRun` (types only merge; a list followed by another list in its segment is a high-rank
choice paid by the decrease of `ν`), then every segment starting at an initialized call of the run
satisfies `W7Deep.SegLists6` with the constant `1024`. -/
theorem segLists6_of_nu {f₀ : CallSt} (hr : Reach R A.loc A.fib f₀) (hi0 : Initialized f₀) :
    SegLists6 R A C 1024 f₀ := by
  intro g π hp
  have hrg := segPathW_reach hr hp
  have hg := GroupIso.W7Deep.reach_tinv' hloc hrg
  have hgb := GroupIso.W7Deep.segPathW_book hp
  have hp1 : 1 ≤ pOf f₀ := (GroupIso.W7Deep.reach_tinv' hloc hr).ok.1.1.one_lt.le
  have hb := pInv_bound hp1 (dim_le_ref hg hgb hi0)
    (pInv_of hC h1 h4 h5some h5none hkeep6 hloc hcount hdimr hnu hr hi0 hp)
  have hL := GroupIso.W7Deep.lossSum_le f₀ g
  have hm := GroupIso.W7Deep.minRef_le f₀
  refine ⟨hb.trans (Nat.pow_le_pow_right hp1 (by omega)), fun _ =>
    hb.trans (Nat.pow_le_pow_right hp1 (by omega))⟩

end Main


end GroupIso.W14Run
