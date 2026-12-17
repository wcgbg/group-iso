import GroupIso.Deg2.Alg2.Labels
import GroupIso.Deg2.Alg.PolyTime

/-!
# Step R3 of the recursive transporter: splitting the selected summands

`rewrite:common-algorithm` (step R3 of `rewrite:common-algorithm`), with `transport:balanced`, `transport:reset` and the permutation-group operations of
`struct:permutation-operations`. Step R3 is assembled from two sub-steps:

* `sel_stab` (algorithmic sub-step, R3(b)): a position `i` with maximal `b_i`, a set
  `A ⊆ I_i` with `|A| = ⌊b_i/2⌋`, generators of the set stabilizer `H_A` and a left transversal
  of `H_A` in `H` (at most `2^{b_i}` cosets);
* `sel_children` (algorithmic sub-step, R3(c)–(d)): for each coset representative `r_j`, the
  quotient call on `Q_A = pr_A(N)/pr_A(P)` with group `H_A` and target `q_A(α_{r_j⁻¹}(y))`, and
  after its answer `a_j K_j` the fibre call on `ker q_A`, both in the selected-coordinate
  presentations of `transport:reset`.

The parameters of the children (`b' ≤ b - ⌊b_i/2⌋`) give `3r b' ≤ (3r - 1) b` by
`balanced_child` (`transport:balanced`).

* `split_ok`: the specification of step R3 from those of the two sub-steps. The sub-steps, and
  `step_split'` (the statement of `GroupIso.Deg2.Alg.step_split`), are proved in
  `Deg2/Alg3/Steps.lean`, from `Deg2/Alg3/Stab.lean` and `Deg2/Alg3/Child.lean`.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-! ### The sub-steps -/

/-- The output of `sel_stab`: the position `i`, the labels `A`, generators of `H_A` and the
coset representatives. -/
abbrev StabData : Type := ℕ × List (ℕ × ℕ) × List (List ℕ) × List (List ℕ)

/-- The encoding of `StabData`. -/
noncomputable abbrev encStab : StabData ↪ List Bool :=
  encPair encUnary (encPair (encList (encPair encUnary encUnary)) (encPair encPermLs encPermLs))

/-- The selection `(i, A, gA)` passed to the children. -/
abbrev SelData : Type := ℕ × List (ℕ × ℕ) × List (List ℕ)

/-- The encoding of `SelData`. -/
noncomputable abbrev encSel : SelData ↪ List Bool :=
  encPair encUnary (encPair (encList (encPair encUnary encUnary)) encPermLs)

variable (R : RootPar)

/-- **The specification of `sel_stab`** (`rewrite:step-evaluate`): `i < r` with `b_i` maximal,
`A ⊆ I_i` without repetitions and `|A| = ⌊b_i/2⌋`, at most `L²` generators of a subgroup of the
set stabilizer `H_A` (`StabIn`), and coset representatives in `H`, at most `2^{b_i}` of them, that
cover `H` modulo the generated subgroup. -/
structure StabOut (f : CallSt) (o : StabData) : Prop where
  i_lt : o.1 < R.r
  i_max : ∀ j < R.r, bAt f j ≤ bAt f o.1
  A_sub : ∀ l ∈ o.2.1, l ∈ lblSet f o.1
  A_nodup : o.2.1.Nodup
  A_len : o.2.1.length = bAt f o.1 / 2
  gA_perm : PermsOK R.m o.2.2.1
  gA_mem : ∀ l ∈ o.2.2.1, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m
  gA_len : o.2.2.1.length ≤ R.L * R.L
  stab : StabIn f R o.1 o.2.1 o.2.2.1
  reps_ne : o.2.2.2 ≠ []
  reps_mem : ∀ l ∈ o.2.2.2, ∃ σ, PermRep R.m l σ ∧ σ ∈ grp f R.m
  cover : ∀ g ∈ grp f R.m, ∃ j < o.2.2.2.length, ∃ σ, PermRep R.m (o.2.2.2.getD j []) σ ∧
    σ⁻¹ * g ∈ genGroup R.m o.2.2.1
  reps_len : o.2.2.2.length ≤ 2 ^ bAt f o.1

/-- **The specification of the children of a selection** `(i, A, gA)` (`rewrite:common-algorithm`):

* for every listed `r_j ∈ H` (as `rl`), the quotient call `qs (f, (i, A, gA), rl)` is valid, has
  group `⟨gA⟩`, contains every `h ∈ ⟨gA⟩` with `r_j h ∈ Trans(f)` in its transporter, has
  dimension `m_q ≤ m` independent of `r_j`, `b' + (b_i - |A|) ≤ b` and `v' ≤ v`;
* after any complete answer `a ⟨gs⟩` of that quotient call, the fibre call
  `fs (f, (i, A, gA), rl, (a, gs))` is valid, has group `⟨gs⟩` and transporter
  `{k ∈ ⟨gs⟩ : r_j a k ∈ Trans(f)}`, dimension `m - m_q`, `b' + |A| ≤ b` and `v' ≤ v`. -/
structure ChildOK (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) (gA : List (List ℕ))
    (qs : CallSt × SelData × List ℕ → CallSt)
    (fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt) : Prop where
  quot : ∀ rl r', PermRep R.m rl r' → r' ∈ grp f R.m →
    Pre (qs (f, (i, A, gA), rl)) R ∧ grp (qs (f, (i, A, gA), rl)) R.m = genGroup R.m gA ∧
      (∀ h ∈ genGroup R.m gA, r' * h ∈ tr f R.m → h ∈ tr (qs (f, (i, A, gA), rl)) R.m) ∧
      mOf (qs (f, (i, A, gA), rl)) ≤ mOf f ∧
      bnum (qs (f, (i, A, gA), rl)) + (bAt f i - A.length) ≤ bnum f ∧
      vOf (qs (f, (i, A, gA), rl)) ≤ vOf f
  mq : ∀ rl r' rl₂ r₂, PermRep R.m rl r' → r' ∈ grp f R.m → PermRep R.m rl₂ r₂ →
    r₂ ∈ grp f R.m → mOf (qs (f, (i, A, gA), rl)) = mOf (qs (f, (i, A, gA), rl₂))
  fib : ∀ rl r', PermRep R.m rl r' → r' ∈ grp f R.m → ∀ a gs,
    Post (qs (f, (i, A, gA), rl)) R (some (a, gs)) →
      Pre (fs (f, (i, A, gA), rl, (a, gs))) R ∧
      grp (fs (f, (i, A, gA), rl, (a, gs))) R.m = genGroup R.m gs ∧
      (∀ a', PermRep R.m a a' → tr (fs (f, (i, A, gA), rl, (a, gs))) R.m =
        {k | k ∈ genGroup R.m gs ∧ r' * a' * k ∈ tr f R.m}) ∧
      mOf (fs (f, (i, A, gA), rl, (a, gs))) + mOf (qs (f, (i, A, gA), rl)) = mOf f ∧
      bnum (fs (f, (i, A, gA), rl, (a, gs))) + A.length ≤ bnum f ∧
      vOf (fs (f, (i, A, gA), rl, (a, gs))) ≤ vOf f

/-! ### The assembled step -/

/-- The plan of R3: the coset representatives (the templates are unused). -/
def splitOf (stab : CallSt → StabData) (f : CallSt) : Plan := ((stab f).2.2.2, f, f)

/-- The selection of R3. -/
def selOf (stab : CallSt → StabData) (f : CallSt) : SelData :=
  ((stab f).1, (stab f).2.1, (stab f).2.2.1)

/-- The quotient call of R3 for the coset `j`. -/
def q3Of (stab : CallSt → StabData) (qs : CallSt × SelData × List ℕ → CallSt) : QAlg :=
  fun x => qs (x.1, selOf stab x.1, x.2.1.1.getD x.2.2 [])

/-- The fibre call of R3 for the coset `j`. -/
def f3Of (stab : CallSt → StabData)
    (fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt) : FAlg :=
  fun x => fs (x.1, selOf stab x.1, x.2.1.1.getD x.2.2.1 [], x.2.2.2)

section PolyTime

variable {stab : CallSt → StabData} (hst : ComputableInPolyTime stab encCallSt encStab)
include hst

theorem selOf_polyTime : ComputableInPolyTime (selOf stab) encCallSt encSel := by
  unfold selOf; polytime

theorem splitOf_polyTime : ComputableInPolyTime (splitOf stab) encCallSt encPlan := by
  unfold splitOf; polytime

theorem q3Of_polyTime {qs : CallSt × SelData × List ℕ → CallSt}
    (hq : ComputableInPolyTime qs (encPair encCallSt (encPair encSel encPermL)) encCallSt) :
    ComputableInPolyTime (q3Of stab qs) encQIn encCallSt := by
  have hs := selOf_polyTime hst
  have h1 : ComputableInPolyTime (fun x : CallSt × Plan × ℕ =>
      (x.1, selOf stab x.1, x.2.1.1.getD x.2.2 [])) encQIn
      (encPair encCallSt (encPair encSel encPermL)) := by
    clear hq hst; polytime
  exact hq.comp h1

theorem f3Of_polyTime {fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt}
    (hf : ComputableInPolyTime fs (encPair encCallSt (encPair encSel (encPair encPermL
        (encPair encPermL encPermLs)))) encCallSt) :
    ComputableInPolyTime (f3Of stab fs) encFIn encCallSt := by
  have hs := selOf_polyTime hst
  have h1 : ComputableInPolyTime (fun x : CallSt × Plan × ℕ × (List ℕ × List (List ℕ)) =>
      (x.1, selOf stab x.1, x.2.1.1.getD x.2.2.1 [], x.2.2.2)) encFIn
      (encPair encCallSt (encPair encSel (encPair encPermL (encPair encPermL encPermLs)))) := by
    clear hf hst; polytime
  exact hf.comp h1

end PolyTime

variable {R}

/-- The specification of R3 from those of the sub-steps. -/
theorem split_ok {stab : CallSt → StabData} {qs : CallSt × SelData × List ℕ → CallSt}
    {fs : CallSt × SelData × List ℕ × (List ℕ × List (List ℕ)) → CallSt}
    {f : CallSt} (hf : Pre f R) (hb : 3 * R.r ≤ bnum f) (hst : StabOut R f (stab f))
    (hch : ChildOK R f (stab f).1 (stab f).2.1 (stab f).2.2.1 qs fs) :
    SplitOK R f (splitOf stab f) (q3Of stab qs) (f3Of stab fs) ∧
      SplitW R f (splitOf stab f) (q3Of stab qs) (f3Of stab fs) (3 * R.r - 1) (3 * R.r) ∧
      (splitOf stab f).1.length ≤ 2 ^ bnum f := by
  set reps := (stab f).2.2.2 with hreps
  have hpl : (splitOf stab f).1 = reps := rfl
  -- the representatives
  have hrep : ∀ j < reps.length, ∃ r', PermRep R.m (reps.getD j []) r' ∧ r' ∈ grp f R.m :=
    fun j hj => hst.reps_mem _ (getD_mem_of_lt hj [])
  have hq : ∀ j, q3Of stab qs (f, splitOf stab f, j) =
      qs (f, ((stab f).1, (stab f).2.1, (stab f).2.2.1), reps.getD j []) := fun j => rfl
  have hfa : ∀ j ans, f3Of stab fs (f, splitOf stab f, j, ans) =
      fs (f, ((stab f).1, (stab f).2.1, (stab f).2.2.1), reps.getD j [], ans) := fun j ans => rfl
  have hne : 0 < reps.length := List.length_pos_iff.2 hst.reps_ne
  obtain ⟨r₀, hr₀, hr₀m⟩ := hrep 0 hne
  obtain ⟨hq₀pre, hq₀grp, -, hq₀m, -, -⟩ := hch.quot _ r₀ hr₀ hr₀m
  have hgA : genGroup R.m (stab f).2.2.1 ≤ grp f R.m := genGroup_le hst.gA_mem
  -- arithmetic of `transport:balanced`
  have hbal : ∀ c, c + (stab f).2.1.length ≤ bnum f → 3 * R.r * c ≤ (3 * R.r - 1) * bnum f :=
    fun c hc => balanced_child hb (bnum_le_mul hf hst.i_max) (by rw [← hst.A_len]; exact hc)
  have hA2 : 2 * (stab f).2.1.length ≤ bAt f (stab f).1 := by
    rw [hst.A_len]; exact Nat.mul_div_le _ _
  refine ⟨⟨hst.reps_ne, ?_, fun j hj => hrep j hj, fun g hg => ?_, fun j hj => ?_,
    fun j hj a gs hpost => ?_⟩, ⟨fun j hj => ?_, ?_, fun j hj a gs hpost => ?_,
      fun j hj => ?_, fun j hj a gs hpost => ?_⟩, ?_⟩
  · rw [hq, hq₀grp]; exact hgA
  · obtain ⟨j, hj, σ, hσ, hσg⟩ := hst.cover g hg
    exact ⟨j, hj, σ, hσ, by rw [hq, hq₀grp]; exact hσg⟩
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    obtain ⟨hpre, hgrp, htr, -⟩ := hch.quot _ r' hr' hr'm
    refine ⟨by rw [hq]; exact hpre, by rw [hq, hq, hgrp, hq₀grp], fun r hr h hh hrh => ?_⟩
    rw [hq] at hh ⊢
    rw [hq₀grp] at hh
    rw [hr.unique hr'] at hrh
    exact htr h hh hrh
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    rw [hq] at hpost
    obtain ⟨hpre, hgrp, htr, -⟩ := hch.fib _ r' hr' hr'm a gs hpost
    refine ⟨by rw [hfa]; exact hpre, by rw [hfa]; exact hgrp, fun r a' hr ha' => ?_⟩
    rw [hfa, htr a' ha', hr.unique hr']
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    rw [hq, hq]
    exact hch.mq _ r' _ r₀ hr' hr'm hr₀ hr₀m
  · rw [hq]; exact hq₀m
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    rw [hq] at hpost
    obtain ⟨-, -, -, hm, -⟩ := hch.fib _ r' hr' hr'm a gs hpost
    rw [hfa, hq, ← hch.mq _ r' _ r₀ hr' hr'm hr₀ hr₀m]
    exact hm
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    obtain ⟨-, -, -, -, hbq, hvq⟩ := hch.quot _ r' hr' hr'm
    rw [hq]
    refine ⟨hbal _ ?_, hvq⟩
    have : (stab f).2.1.length ≤ bAt f (stab f).1 - (stab f).2.1.length := by omega
    omega
  · obtain ⟨r', hr', hr'm⟩ := hrep j hj
    rw [hq] at hpost
    obtain ⟨-, -, -, -, hbf, hvf⟩ := hch.fib _ r' hr' hr'm a gs hpost
    rw [hfa]
    exact ⟨hbal _ hbf, hvf⟩
  · rw [hpl]
    exact hst.reps_len.trans (Nat.pow_le_pow_right (by norm_num) (bAt_le_bnum hf hst.i_lt))

end GroupIso.Deg2.Alg2
