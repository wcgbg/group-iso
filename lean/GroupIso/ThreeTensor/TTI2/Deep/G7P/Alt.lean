import GroupIso.ThreeTensor.TTI2.Deep.G7.Main
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerT
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.Orig

/-!
# Step G7: the remaining alternatives in the form of the tensor reductions

`tensor:affine-reduction` (statement of `tensor:affine-reduction`, proof of `tensor:affine-reduction`) and the exits
(a), (b), (c) of Step G7 (`tensor:G7`). Every outcome of the case analysis of the lemma is
one of the following (`tensor:affine-reduction`):

* an ordinary comparison under the same group and with the same argument spaces (the output format of direct exit (c));
* emptiness or a complete degree-2 answer (exit (a));
* a family of candidate cosets `u K` of one proper subgroup `K < H`, in each of which the original
  comparison is continued by `(tensor:restricted-call)` (exit (b)). Parameter separation produces a single such coset (`tensor:affine-parameter-separation`).

So an outcome is an element of `Option CallSt × W11DeepT.TCore`: `(some g', -)` for exit (c), and
`(none, t)` for the outcome `t` of exits (a), (b) in the format of the tensor reductions
(`W11DeepT.TCore`: a complete answer, or the cosets `u ⟨gs⟩`, `u ∈ us`). This file turns such an
algorithm `alt` into the algorithm `coreOfAlt alt` of the remaining alternatives of Step G7 (the
format of `W12G7.g7With`), with the trivial fibres `W11DeepT.fibT`, and proves:

* `coreOfAlt_polyTime`: `coreOfAlt alt` is polynomial-time when `alt` is;
* `coreOK7_of_alt`: if the outcome of `alt` is correct (`AltOK`: an equivalent ordinary comparison,
  or an outcome meeting `W11DeepT.CoreOK`) and a family has at most `p^{6c}` cosets, then
  `coreOfAlt alt` returns a correct outcome of the remaining alternatives (`W12G7.CoreOK7`);
* `origKids_of_alt`: its children carry the original spaces and keep the bookkeeping, and its
  fibres have `N = 0` (`W12Glue.OrigKids`; `tensor:affine-reduction`: "keeps the original argument
  spaces and reference dimensions");
* `kerOut_of_alt`: its children preserve the invariant `W13Glue.KerI` (`W13Glue.KerOut`; `tensor:affine-reduction`: "All comparisons under proper subgroups use the original `ρ, c, N, x, y` restricted
  and pulled back as in `(tensor:restricted-call)`").
-/

namespace GroupIso.W14G7P

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore encTCore CoreOK CoverOK locOf locT planT qT fibT)
open GroupIso.W12G7 (OrdOK CoreOK7 CountOut minDim encCore)

/-! ### The algorithm of the remaining alternatives from an outcome in the format of Steps T0–T4 -/

/-- **An outcome of the remaining alternatives of Step G7**: `(some g', -)` is an equivalent
ordinary comparison (exit (c)); `(none, t)` is an outcome `t` of exits (a), (b) in the format of
the tensor reductions (a complete answer, or candidate cosets of one subgroup). -/
abbrev AltOut : Type := Option CallSt × TCore

/-- The encoding of `AltOut`. -/
noncomputable abbrev encAlt : AltOut ↪ List Bool := encPair (encOption encCallSt) encTCore

/-- **The remaining alternatives of Step G7 from `alt`**: the ordinary comparison of exit (c), or
the local output of the outcome of exits (a), (b) (`W11DeepT.locOf`: the answer, or the plan of
the restricted comparisons `(tensor:restricted-call)` in the candidate cosets). -/
noncomputable def coreOfAlt (alt : CallSt → AltOut) (g : CallSt) : Option CallSt × TLoc :=
  ((alt g).1, locOf g (alt g).2)

/-- **`coreOfAlt alt` is polynomial-time** when `alt` is. -/
theorem coreOfAlt_polyTime {alt : CallSt → AltOut}
    (halt : ComputableInPolyTime alt encCallSt encAlt) :
    ComputableInPolyTime (coreOfAlt alt) encCallSt encCore := by
  have h1 : ComputableInPolyTime (fun g => (alt g).1) encCallSt (encOption encCallSt) :=
    (fst _ _).comp halt
  have h2 : ComputableInPolyTime (fun g => (alt g).2) encCallSt encTCore := (snd _ _).comp halt
  have hl := GroupIso.W11DeepT.locOf_polyTime.comp
    (g := fun g : CallSt => (g, (alt g).2)) (id'.prod h2)
  exact h1.prod hl

/-! ### Correct outcomes -/

/-- **A correct outcome of the remaining alternatives in the format of Steps T0–T4** at the call
`g` (`tensor:affine-reduction`): an equivalent ordinary comparison under
the same group (`W12G7.OrdOK`, exit (c)), or an outcome meeting `W11DeepT.CoreOK` (a complete
answer that is the transporter, or candidate cosets `u ⟨gs⟩` covering the transporter, with
`|⟨gs⟩| ≤ |H|/2` on the original spaces: exits (a) and (b)). -/
structure AltOK (R : TRoot) (g : CallSt) (o : AltOut) : Prop where
  ord : ∀ g', o.1 = some g' → OrdOK R g g'
  core : o.1 = none → CoreOK R g o.2

variable {R : TRoot} {alt : CallSt → AltOut} {g : CallSt}

/-- The plans of `locOf g t`: the plan of the cosets of a family. -/
theorem locOf_plan {t : TCore} {pl : TPlan} (h : (locOf g t).1 = some pl) :
    t.1 = none ∧ t.2.1.length ≠ 0 ∧ pl = planT g t.2.1 t.2.2 := by
  obtain ⟨a, us, gs⟩ := t
  cases a with
  | some a => simp [locOf] at h
  | none =>
    simp only [locOf, Option.elim_none] at h
    by_cases h0 : us.length = 0
    · rw [GroupIso.W11DeepT.locT_nil h0] at h; simp at h
    · rw [GroupIso.W11DeepT.locT_cons h0, Option.some.injEq] at h
      exact ⟨rfl, h0, h.symm⟩

/-- **The algorithm `coreOfAlt alt` returns a correct outcome** (`W12G7.CoreOK7`), with the trivial
fibres, if the outcome of `alt` is correct and its plans have at most `p^{6c}` candidate
cosets. -/
theorem coreOK7_of_alt (hg : TInv R g) (hi : Initialized g) (ho : AltOK R g (alt g))
    (hc : (alt g).1 = none → CountOut g (locOf g (alt g).2)) :
    CoreOK7 R fibT g (coreOfAlt alt g) := by
  refine ⟨fun g' h => ho.ord g' h, fun hn => ?_, fun hn => hc hn⟩
  obtain ⟨h1, h2, h3⟩ := GroupIso.W11DeepT.locOf_spec (g := fun _ => locOf g (alt g).2) hg hi
    (ho.core hn) rfl
  exact ⟨h1, h2, h3⟩

/-- **The children of `coreOfAlt alt` carry the original spaces** (`tensor:affine-reduction`): the
restricted comparisons of a family carry the original spaces and keep the bookkeeping, and the
trivial fibres have `N = 0`. -/
theorem origKids_of_alt (hg : TInv R g) (ho : AltOK R g (alt g)) (hn : (alt g).1 = none) :
    GroupIso.W12Glue.OrigKids R (fun g => (coreOfAlt alt g).2) fibT g := by
  intro pl hpl
  obtain ⟨-, h0, rfl⟩ := locOf_plan hpl
  have hc : CoverOK R g (alt g).2.2.1 (alt g).2.2.2 := (ho.core hn).cover (locOf_plan hpl).1
  refine ⟨fun j hj => ?_, fun j _ a gs _ => Or.inl (GroupIso.W11DeepT.zeroN_fibT _)⟩
  have hj' : j < (alt g).2.2.1.length := by simpa [planT] using hj
  rw [(GroupIso.W11DeepT.planT_getD hj').1]
  exact ⟨GroupIso.W11DeepT.carries_qT hg hc (GroupIso.W11DeepT.getD_mem hj'),
    GroupIso.W11DeepT.qT_book _⟩

/-- **The children of `coreOfAlt alt` preserve the invariant `W13Glue.KerI`** (`tensor:affine-reduction`): the restricted comparisons of a family, and the trivial fibres. -/
theorem kerOut_of_alt (hg : TInv R g) (ho : AltOK R g (alt g)) (hn : (alt g).1 = none)
    (hk : GroupIso.W13Glue.KerI g) :
    GroupIso.W13Glue.KerOut R fibT g (coreOfAlt alt g).2 := by
  intro pl hpl
  obtain ⟨-, h0, rfl⟩ := locOf_plan hpl
  have hc : CoverOK R g (alt g).2.2.1 (alt g).2.2.2 := (ho.core hn).cover (locOf_plan hpl).1
  refine ⟨fun j hj => ?_, fun j _ a gs _ => GroupIso.W13Glue.kerI_fibT _⟩
  have hj' : j < (alt g).2.2.1.length := by simpa [planT] using hj
  rw [(GroupIso.W11DeepT.planT_getD hj').1]
  exact GroupIso.W13Glue.kerI_qT hg hc (GroupIso.W11DeepT.getD_mem hj') hk

end GroupIso.W14G7P
