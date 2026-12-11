import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Main
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupExit

/-!
# The patterns with at least two pairs: the emptiness exit of the projected tuple tests

The first exit of the tuple tests in the self-dual and mixed general-linear patterns of
`tensor:affine-reduction` ("For the self-dual and mixed general-linear
patterns, use the projected operators constructed above ... test every tuple of at most three
marks for each tensor. The existence of a tuple without a sufficiently large field quotient is
invariant under the group action and pairing translations. If precisely one tensor has such a
tuple, return emptiness"), on the comparison `W9Deep.tCall C f` of a call `f` on which Step G7
runs.

* `empty_inv`: a property of tensors invariant under the action of `H` and under `J(Z)`, held by
  exactly one of the source and the target, gives an empty transporter;
* `FailM`: some orientation `i` with `B_i ≠ 0` has a failing triple of admissible marks
  (`W18Paired.TFailP`, the projected algebras of `TTI2/Deep/W18Paired/TupMath.lean`);
  `failM_act`, `failM_add`: it is invariant (`W18Paired.tFailP_act`, `W18Paired.tFailP_addJ`,
  with `J(Z)` split into the insertions at the three arguments);
* `tupM_iff`: the listed test `W18Paired.tupM` decides `FailM`;
* `tupMEmpty_ok`: if the tests of the source and the target differ, emptiness meets
  `W16Pair.ExtOK`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Pair (ExtOut ExtOK pairB)
open GroupIso.W17Bal (Ten slcN slcN_L D_eq slcN_add Setting emptyExt emptyExt_of_post needT)

/-- **An invariant property held by exactly one tensor gives emptiness.** -/
theorem empty_inv {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
    (P : (Fin g.1.D → ZMod g.1.field.p) → Prop)
    (hact : ∀ h u, P (g.1.L ρ h *ᵥ u) ↔ P u)
    (hJ : ∀ u j, j ∈ jSpan C g → (P (u + j) ↔ P u))
    (hcJ : ∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ' ch →
      ∀ h, ch h ∈ jSpan C g)
    (hxy : ¬ (P (decVec (decFp g.1.field.p) g.1.D g.1.x) ↔
      P (decVec (decFp g.1.field.p) g.1.D g.1.y))) :
    PostT R g none := by
  have hm : g.1.m = R.m := hg.ok.2
  refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨h, -, he⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
  apply hxy
  rw [← he, hJ _ _ (hcJ ρ hρ ch hch h), hact]

section Call

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact g.1.field.p.Prime]

/-- **Some orientation with `B_i ≠ 0` has a failing triple of admissible marks.** -/
def FailM (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p))
    (C : ℕ) (t : Fin g.1.D → ZMod g.1.field.p) : Prop :=
  ∃ i < 3, pairB C g.1 i = true ∧ TFailP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
    (jSl C g i (othJ i)) (nZ C g i) (needT C g.1 i) (slcN g.1.d i t)

variable {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hg : TInv R g) (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
  (hirr : ∀ k < 3, IrredArg g k)
  (hS : ∀ i < 3, pairB C g.1 i = true → Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
include hg hC hρ hirr hS

/-- **A failing triple is invariant under the action.** -/
theorem failM_act (h : g.1.H) (u : Fin g.1.D → ZMod g.1.field.p) :
    FailM ρ C (g.1.L ρ h *ᵥ u) ↔ FailM ρ C u := by
  refine exists_congr fun i => and_congr_right fun hi => and_congr_right fun hp => ?_
  have hJl : ∀ h, ∀ T ∈ jSl C g i (othL i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othL i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othL_lt' i) h hT
  have hJj : ∀ h, ∀ T ∈ jSl C g i (othJ i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othJ i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othJ_lt' i) h hT
  rw [slcN_L hg.shape hi ρ h u]
  exact tFailP_act hJl hJj (hS i hi hp) h _

/-- **A failing triple is invariant under `J(Z)`.** -/
theorem failM_add (u j : Fin g.1.D → ZMod g.1.field.p) (hj : j ∈ jSpan C g) :
    FailM ρ C (u + j) ↔ FailM ρ C u := by
  obtain ⟨J, hJ, rfl⟩ := jSpan_split hj
  refine exists_congr fun i => and_congr_right fun hi => and_congr_right fun hp => ?_
  have e : slcN g.1.d i (u + (J 0 + J 1 + J 2)) =
      slcN g.1.d i u + (slcN g.1.d i (J i) + slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [sum3_split hi J, slcN_add, slcN_add]
  have h₁ := inJ_of_jZ hg hC hρ hirr hi (hJ i hi)
  have h₂ : Oth (jSl C g i (othL i)) (jSl C g i (othJ i))
      (slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [slcN_add]
    have hj' := GroupIso.W16Jz.othJ_lt' i
    have hl := GroupIso.W16Jz.othL_lt' i
    exact (othSub _ _).add_mem
      (oth_of_jZ hi hj' (by interval_cases i <;> simp [othJ]) (hJ _ hj'))
      (oth_of_jZ hi hl (by interval_cases i <;> simp [othL]) (hJ _ hl))
  rw [e]
  exact tFailP_addJ (hS i hi hp) ⟨_, _, h₁, h₂, rfl⟩

/-- **The listed test decides `FailM`.** -/
theorem tupM_iff (t : FVec) :
    tupM C g.1 t = true ↔ FailM ρ C (decVec (decFp g.1.field.p) g.1.D t) := by
  have key : ∀ i < 3, ((pairB C g.1 i && tupP C g.1 i t) = true ↔
      (pairB C g.1 i = true ∧ TFailP (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i)) (nZ C g i) (needT C g.1 i)
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)))) := by
    intro i hi
    rw [Bool.and_eq_true]
    exact and_congr_right fun hp => tupP_iff hg hi hC hρ hirr (hS i hi hp) t
  rw [tupM, Bool.or_eq_true, Bool.or_eq_true, key 0 (by norm_num), key 1 (by norm_num),
    key 2 (by norm_num)]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  · rintro ⟨i, hi, h⟩
    interval_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end Call

/-- **Exactly one tensor has a failing triple**: emptiness (`tensor:affine-reduction`). -/
theorem tupMEmpty_ok {R : TRoot} {C : ℕ} {f : CallSt} (hC : lcC1 ≤ C) (hf : G7Hyp R C f)
    (hne : tupM C (tCall C f).1 (tCall C f).1.x ≠ tupM C (tCall C f).1 (tCall C f).1.y) :
    ExtOK R C f emptyExt := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup_all hC hf
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  refine emptyExt_of_post (empty_inv hg hρ (FailM ρ C) (failM_act hg hC hρ hirr hS)
    (failM_add hg hC hρ hirr hS) (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h) ?_)
  rw [← tupM_iff hg hC hρ hirr hS, ← tupM_iff hg hC hρ hirr hS]
  revert hne
  cases tupM C (tCall C f).1 (tCall C f).1.x <;>
    cases tupM C (tCall C f).1 (tCall C f).1.y <;> simp

end GroupIso.W18Paired
