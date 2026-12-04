import GroupIso.ThreeTensor.TTI2.Deep.T.PolyPlan
import GroupIso.ThreeTensor.TTI2.Deep.T.Zero
import GroupIso.ThreeTensor.TTI2.Deep.T.Index

/-!
# The tensor reductions: the local step from a computation of candidate cosets

The tensor reductions of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`) and the proof of
`tensor:tensor-reduction` (`tensor:tensor-reduction-proof`), with the outcomes of Steps T0–T4 computed by a
given algorithm `core`.

The tensor reductions start on an ordinary comparison (`Ordinary`, `tensor:G7`). If a
tensor is zero, they answer at once (`zeroT`, `tensor:tensor-reductions`). Otherwise Steps T0–T4 end in
one of the outcomes listed in the proof of `tensor:tensor-reduction` (`tensor:tensor-reduction-proof`):
rejection, a complete answer from degree-2 comparisons (case (i), Step T3(b)), or a family of
candidate cosets `u_j K` of one proper subgroup `K < H` covering the transporter (case (ii), Steps
T1, T2, T3(a), T4), in each of which the whole tensor equation is retained by
`(tensor:restricted-call)` and solved recursively from Step G1 with the same reference
dimensions (`tensor:tensor-reduction-proof`). `core f : TCore` lists such an outcome: `(some a, -, -)` for a
complete answer `a` (emptiness is `a = none`), `(none, us, gs)` for the cosets `u ⟨gs⟩`,
`u ∈ us`.

* `CoreOK R f o`: the outcome `o` is correct: a complete answer is the transporter (`PostT`); a
  family of cosets satisfies `CoverOK` (representatives and generators in `H`, at most `L²`
  generators, the cosets cover the transporter) and `|K| ≤ |H|/2` on the original spaces
  (`tensor:tensor-reduction`; `two_mul_imgCard_le` derives it from a proper image).
* `tStep core`, `fibT`: the local step and its fibre builder.
* `tStep_correct`, `tStep_keep`, `tStep_shape`: on an initialized ordinary comparison satisfying
  the invariant whose outcome is correct when both tensors are nonzero, the local output is
  correct (`LocCorrect`), its children keep the bookkeeping and the prime (`W3Deep.G5Keep`), and
  they make the progress of `W3Deep.G5Shape`.
* `tStep_polyTime`: `tStep core` is polynomial-time when `core` is.
-/

namespace GroupIso.W11DeepT

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc encTLoc FibIn encFibIn TPlan plQ plR)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard G5Keep)

/-- **The outcome of Steps T0–T4**: a complete answer (`some a`), or a family of candidate cosets
`u ⟨gs⟩`, `u ∈ us`. -/
abbrev TCore : Type := Option TransOut × List (List ℕ) × List (List ℕ)

/-- The encoding of outcomes. -/
noncomputable abbrev encTCore : TCore ↪ List Bool :=
  encPair (encOption QTMTInst.encOut) (encPair encPermLs encPermLs)

/-- **A correct outcome of Steps T0–T4** for the call `f` (`tensor:tensor-reduction-proof`). -/
structure CoreOK (R : TRoot) (f : CallSt) (o : TCore) : Prop where
  ans : ∀ a, o.1 = some a → PostT R f a
  cover : o.1 = none → CoverOK R f o.2.1 o.2.2
  half : o.1 = none → 2 * imgCard R f (genGroup R.m o.2.2) ≤ origCard R f

/-- The local output of an outcome of Steps T0–T4. -/
noncomputable def locOf (f : CallSt) (o : TCore) : TLoc :=
  o.1.elim (locT f o.2.1 o.2.2) fun a => (none, a)

/-- **The tensor reductions** (`tensor:tensor-reductions`): the answer for a zero tensor, otherwise the
local output of the outcome of Steps T0–T4 computed by `core`. -/
noncomputable def tStep (core : CallSt → TCore) (f : CallSt) : TLoc :=
  (zeroT f).elim (locOf f (core f)) fun a => (none, a)

variable {R : TRoot} {f : CallSt} {core : CallSt → TCore}

/-- The local output of a correct outcome is correct, its children keep the bookkeeping and the
prime, and they make progress. -/
theorem locOf_spec (hf : TInv R f) (hi : Initialized f) {o : TCore} (ho : CoreOK R f o)
    {g : CallSt → TLoc} (hg : g f = locOf f o) :
    LocCorrect R (TInv R) fibT f (locOf f o) ∧ G5Keep R g fibT f ∧
    ∀ pl, (g f).1 = some pl →
      (∀ j < pl.1.length, SmallerNow (plQ f pl j) ∨
        ((∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧ CarriesOrig R f (plQ f pl j) ∧
          2 * imgCard R f (grp (plQ f pl j) R.m) ≤ origCard R f)) ∧
      ∀ j < pl.1.length, ∀ a gs', PostT R (plQ f pl j) (some (a, gs')) →
        SmallerNow (fibT (f, j, (a, gs'))) ∨ ZeroN (fibT (f, j, (a, gs'))) := by
  rcases e : o.1 with _ | a
  · have hl : locOf f o = locT f o.2.1 o.2.2 := by simp [locOf, e]
    rw [hl] at hg ⊢
    exact ⟨locT_correct hf hi (ho.cover e), locT_keep hg,
      locT_shape hf (ho.cover e) (ho.half e) hg⟩
  · have hl : locOf f o = (none, a) := by simp [locOf, e]
    rw [hl] at hg ⊢
    refine ⟨⟨fun _ => ho.ans a e, fun pl h => by simp at h⟩, fun pl h => ?_, fun pl h => ?_⟩
    · rw [hg] at h; simp at h
    · rw [hg] at h; simp at h

/-- **The tensor reductions are correct** (`tensor:tensor-reductions`, `tensor:tensor-reduction-proof`): on an initialized
ordinary comparison satisfying the invariant, if the outcome of `core` is correct whenever both
tensors are nonzero, the local output of `tStep core` is correct, its children keep the
bookkeeping and the prime, and every quotient call keeps the argument dimensions, carries the
original spaces and has a group of at most half the order, and every fibre call has `N = 0`. The
last conclusion is `W3Deep.G5Shape R (tStep core) fibT f`, unfolded. -/
theorem tStep_spec (hf : TInv R f) (hi : Initialized f) (hord : Ordinary f)
    (hcore : decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0 → decVec (decFp (pOf f)) f.1.D f.1.y ≠ 0 →
      CoreOK R f (core f)) :
    LocCorrect R (TInv R) fibT f (tStep core f) ∧ G5Keep R (tStep core) fibT f ∧
    ∀ pl, (tStep core f).1 = some pl →
      (∀ j < pl.1.length, SmallerNow (plQ f pl j) ∨
        ((∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧ CarriesOrig R f (plQ f pl j) ∧
          2 * imgCard R f (grp (plQ f pl j) R.m) ≤ origCard R f)) ∧
      ∀ j < pl.1.length, ∀ a gs', PostT R (plQ f pl j) (some (a, gs')) →
        SmallerNow (fibT (f, j, (a, gs'))) ∨ ZeroN (fibT (f, j, (a, gs'))) := by
  rcases e : zeroT f with _ | a
  · have hl : tStep core f = locOf f (core f) := by simp [tStep, e]
    obtain ⟨hx, hy⟩ := zeroT_none hf e
    obtain ⟨h1, h2, h3⟩ := locOf_spec hf hi (hcore hx hy) hl
    exact ⟨by rw [hl]; exact h1, h2, h3⟩
  · have hl : tStep core f = (none, a) := by simp [tStep, e]
    rw [hl]
    refine ⟨⟨fun _ => zeroT_spec hf hord e, fun pl h => by simp at h⟩, fun pl h => ?_,
      fun pl h => by simp at h⟩
    rw [hl] at h; simp at h

/-! ### Polynomial time -/

theorem locOf_polyTime : ComputableInPolyTime (fun z : CallSt × TCore => locOf z.1 z.2)
    (encPair encCallSt encTCore) encTLoc := by
  have hv : ComputableInPolyTime (fun z : CallSt × TCore => z.2.1) (encPair encCallSt encTCore)
      (encOption QTMTInst.encOut) := (fst _ _).comp (snd _ _)
  have hn : ComputableInPolyTime (fun z : CallSt × TCore => locT z.1 z.2.2.1 z.2.2.2)
      (encPair encCallSt encTCore) encTLoc :=
    locT_polyTime.comp (g := fun z : CallSt × TCore => (z.1, z.2.2.1, z.2.2.2))
      ((fst _ _).prod (((fst _ _).comp ((snd _ _).comp (snd _ _))).prod
        ((snd _ _).comp ((snd _ _).comp (snd _ _)))))
  have hs : ComputableInPolyTime (fun p : (CallSt × TCore) × TransOut => ((none, p.2) : TLoc))
      (encPair (encPair encCallSt encTCore) QTMTInst.encOut) encTLoc :=
    (const _).prod (snd _ _)
  exact optionElimWithInput (value := fun z : CallSt × TCore => z.2.1)
    (body := fun _ a => ((none, a) : TLoc)) hv hn hs

theorem vzB_polyTime : ComputableInPolyTime (fun z : ℕ × FVec => vzB z.1 z.2)
    (encPair encUnary QTMTInst.encFVec) encBool := by
  unfold vzB
  polytime

theorem zeroT_polyTime : ComputableInPolyTime zeroT encCallSt (encOption QTMTInst.encOut) := by
  have hp : ComputableInPolyTime (fun f : CallSt => f.1.field.p) encCallSt encUnary :=
    (fst _ _).comp cfieldOf_polyTime
  have hx : ComputableInPolyTime (fun f : CallSt => f.1.x) encCallSt QTMTInst.encFVec := by
    have h := GroupIso.Deg2.Alg.tuple_polyTime
    exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.1)
      _ _ by polytime).comp (fst _ _)
  have hy : ComputableInPolyTime (fun f : CallSt => f.1.y) encCallSt QTMTInst.encFVec := by
    have h := GroupIso.Deg2.Alg.tuple_polyTime
    exact (show ComputableInPolyTime
      (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.2.2.2.2.2.2.2.2.1) _ _ by polytime).comp
      (fst _ _)
  have hm : ComputableInPolyTime (fun f : CallSt => f.1.m) encCallSt encUnary := GroupIso.Deg2.Alg.cmOf_polyTime
  have hg : ComputableInPolyTime (fun f : CallSt => f.1.gens) encCallSt encPermLs := by
    have h := GroupIso.Deg2.Alg.tuple_polyTime
    exact (show ComputableInPolyTime (fun J : QTMTInst => (QTMTInst.equivTuple J).2.2.1)
      _ _ by polytime).comp (fst _ _)
  have bx := vzB_polyTime.comp (hp.prod hx)
  have by' := vzB_polyTime.comp (hp.prod hy)
  have hid := GroupIso.Deg2.Alg.idL_polyTime.comp hm
  unfold zeroT
  clear hx hy
  polytime

/-- **The tensor reductions are polynomial-time** when the computation of the outcome of Steps
T0–T4 is. -/
theorem tStep_polyTime (hcore : ComputableInPolyTime core encCallSt encTCore) :
    ComputableInPolyTime (tStep core) encCallSt encTLoc := by
  have hl := locOf_polyTime.comp (g := fun f : CallSt => (f, core f))
    (ComputableInPolyTime.id'.prod hcore)
  have hs : ComputableInPolyTime (fun p : CallSt × TransOut => ((none, p.2) : TLoc))
      (encPair encCallSt QTMTInst.encOut) encTLoc :=
    (const _).prod (snd _ _)
  exact optionElimWithInput (value := zeroT) (body := fun _ a => ((none, a) : TLoc))
    zeroT_polyTime hl hs

end GroupIso.W11DeepT
